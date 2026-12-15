#@category TCC_RISCV

import re
import csv
import json
from java.lang import Exception as JavaException
from ghidra.app.decompiler import DecompInterface
from ghidra.program.model.pcode import PcodeOp, HighParam
from ghidra.program.model.data import Structure, Array, TypeDef, Union
from ghidra.app.util.bin.format.dwarf import DWARFRegisterMappingsManager

EXPORTAR_CSV = True
MAX_RECURSAO = 3
MAX_STRING = 1024
MAX_FUNCOES_STUB = 8
HABILITAR_WRAPPERS = True
HABILITAR_FORMAT_STRING = True

SINKS = {
    'memcpy': (0, 2, 'exata'),
    'memmove': (0, 2, 'exata'),
    'memset': (0, 2, 'exata'),
    'strncpy': (0, 2, 'exata'),
    'read': (1, 2, 'maxima'),
    'recv': (1, 2, 'maxima'),
    'recvfrom': (1, 2, 'maxima'),
    'fgets': (0, 1, 'maxima'),
    'snprintf': (0, 1, 'maxima'),
    'gets': (0, None, 'ilimitada'),
    'strcpy': (0, None, 'strcpy'),
    'stpcpy': (0, None, 'strcpy'),
    'strcat': (0, None, 'ilimitada'),
    'strncat': (0, None, 'ilimitada'),
    'sprintf': (0, None, 'ilimitada'),
    'vsprintf': (0, None, 'ilimitada'),
    'scanf': (None, None, 'scanf'),
    'fscanf': (None, None, 'scanf'),
    'sscanf': (None, None, 'scanf'),
}

listing = currentProgram.getListing()
manager = currentProgram.getFunctionManager()
memoria = currentProgram.getMemory()
resultados = []
metadados_resultados = []
resumos_wrappers = {}

execucao = dict.fromkeys((
    'funcoes_listadas', 'funcoes_visitadas', 'funcoes_externas', 'funcoes_stubs',
    'funcoes_decompiladas', 'funcoes_falha_decomp', 'funcoes_processadas',
    'wrappers_tentativas', 'wrappers_falha_decomp', 'wrappers_reconhecidos',
    'calls_diretas', 'calls_com_resultado', 'calls_sem_resultado',
    'calls_interrompidas', 'calls_indiretas', 'erros_execucao'), 0)
try:
    mapa_cfa = DWARFRegisterMappingsManager.getMappingForLang(currentProgram.getLanguage())
    CFA_VALIDO = (('RISCV:LE:64:' in str(currentProgram.getLanguage().getLanguageID()))
                  and (not hasattr(mapa_cfa, 'hasStaticCFA') or mapa_cfa.hasStaticCFA())
                  and int(mapa_cfa.getCallFrameCFA()) == 0)
except Exception:
    CFA_VALIDO = False

FORMAT_SINKS = {
    'printf': 0, 'fprintf': 1, 'dprintf': 1,
    'sprintf': 1, 'snprintf': 2,
    'vprintf': 0, 'vfprintf': 1,
    'vsprintf': 1, 'vsnprintf': 2,
}

def nome_normalizado(nome):
    s = str(nome).split('@@')[0].split('@')[0]
    for prefixo in ('__isoc99_', '__isoc23_', '__isoc2x_', '__GI_', '__libc_', 'sym.imp.'):
        if s.startswith(prefixo):
            s = s[len(prefixo):]
    return s

def parece_stub_plt(instrucoes):
    if not instrucoes or len(instrucoes) > MAX_FUNCOES_STUB:
        return False
    m = [str(i.getMnemonicString()).lower() for i in instrucoes]
    # Padrao RISC-V PLT visto nos ELFs de teste: auipc + ld + jalr.
    return ('auipc' in m and any(x in m for x in ('ld', 'c.ld'))
            and 'jalr' in m)

def resolver_sink(func, profundidade=0, visitados=None):
    if func is None or profundidade > MAX_RECURSAO:
        return None
    if visitados is None:
        visitados = set()
    endereco = str(func.getEntryPoint())
    if endereco in visitados:
        return None
    visitados.add(endereco)

    nome = nome_normalizado(func.getName())
    if nome in SINKS:
        return nome
    if func.isThunk():
        destino = func.getThunkedFunction(True)
        return resolver_sink(destino, profundidade + 1, visitados)
    if func.isExternal():
        return None

    instrucoes = list(listing.getInstructions(func.getBody(), True))
    if not parece_stub_plt(instrucoes):
        return None
    alvos = []
    for ins in instrucoes:
        for ref in ins.getReferencesFrom():
            if ref.getReferenceType().isCall():
                alvos.append(getFunctionAt(ref.getToAddress()))
    if len(alvos) != 1:
        return None
    return resolver_sink(alvos[0], profundidade + 1, visitados)

def sinal(v):
    valor = int(v.getOffset())
    bits = int(v.getSize()) * 8
    if bits < 1:
        return valor
    mascara = (1 << bits) - 1
    valor &= mascara
    if valor >= (1 << (bits - 1)):
        valor -= (1 << bits)
    return valor

def tipo_base(tipo):
    while isinstance(tipo, TypeDef):
        tipo = tipo.getBaseDataType()
    return tipo

def argumento(op, posicao_c):
    pos = posicao_c + 1
    if pos >= op.getNumInputs():
        return None
    return op.getInput(pos)

def constante(v, profundidade=0):
    if v is None or profundidade > 8:
        return None
    if v.isConstant():
        return sinal(v)
    definicao = v.getDef()
    if definicao is None:
        return None
    if definicao.getOpcode() in (PcodeOp.COPY, PcodeOp.CAST):
        return constante(definicao.getInput(0), profundidade + 1)
    return None

MAX_VALORES_CFG = 16
MAX_PROFUNDIDADE_CFG = 32
MAX_VISITAS_CFG = 256

def valores_cfg(v):
    visitas = [0]
    def rec(n, profundidade):
        visitas[0] += 1
        if (n is None or profundidade > MAX_PROFUNDIDADE_CFG or
                visitas[0] > MAX_VISITAS_CFG):
            return None
        bits = 8 * int(n.getSize())
        if bits not in (8, 16, 32, 64):
            return None
        mascara = (1 << bits) - 1
        if n.isConstant():
            return set([int(n.getOffset()) & mascara])
        d = n.getDef()
        if d is None:
            return None
        opc = d.getOpcode()
        if opc == PcodeOp.MULTIEQUAL:
            pai = d.getParent()
            if pai is None or d.getNumInputs() < 2 or pai.getInSize() != d.getNumInputs():
                return None
            todos = set()
            for i in range(d.getNumInputs()):
                entrada = d.getInput(i)
                if int(entrada.getSize()) != int(n.getSize()):
                    return None
                vals = rec(entrada, profundidade+1)
                if vals is None:
                    return None
                todos.update(vals)
                if len(todos) > MAX_VALORES_CFG:
                    return None
            return todos
        if opc in (PcodeOp.COPY, PcodeOp.CAST, PcodeOp.INT_ZEXT, PcodeOp.INT_SEXT):
            entrada = d.getInput(0)
            ebits = int(entrada.getSize()) * 8
            if opc in (PcodeOp.COPY, PcodeOp.CAST) and ebits != bits:
                return None
            if opc in (PcodeOp.INT_ZEXT, PcodeOp.INT_SEXT) and ebits > bits:
                return None
            vals = rec(entrada, profundidade+1)
            if vals is None:
                return None
            if opc == PcodeOp.INT_SEXT:
                vals = set(x-(1 << ebits) if x & (1 << (ebits-1)) else x for x in vals)
            return set(x & mascara for x in vals)
        if opc in (PcodeOp.INT_ADD, PcodeOp.INT_SUB, PcodeOp.INT_MULT):
            a, b = d.getInput(0), d.getInput(1)
            if int(a.getSize())*8 != bits or int(b.getSize())*8 != bits:
                return None
            av, bv = rec(a, profundidade+1), rec(b, profundidade+1)
            if av is None or bv is None or (len(av)>1 and len(bv)>1):
                return None
            out = set()
            for x in av:
                for y in bv:
                    z = x+y if opc == PcodeOp.INT_ADD else (x-y if opc == PcodeOp.INT_SUB else x*y)
                    out.add(z & mascara)
            return out if len(out) <= MAX_VALORES_CFG else None
        return None
    try:
        vals = rec(v, 0)
        if vals is None:
            return None
        bits = 8 * int(v.getSize())
        return sorted(x-(1 << bits) if x & (1 << (bits-1)) else x for x in vals)
    except Exception:
        return None

def tamanhos_possiveis(v):
    n = constante(v)
    return [n] if n is not None else valores_cfg(v)

def offset_destino(v, profundidade=0):
    if v is None or profundidade > 12 or int(v.getSize()) != 8:
        return None
    d = v.getDef()
    if d is None:
        sp = currentProgram.getRegister('sp')
        if (sp is not None and v.isRegister() and v.isInput()
                and v.getAddress() == sp.getAddress()):
            return 0
        return None
    opc = d.getOpcode()
    if opc in (PcodeOp.COPY, PcodeOp.CAST):
        return offset_destino(d.getInput(0), profundidade + 1)
    if opc == PcodeOp.PTRSUB:
        p = constante(d.getInput(1))
        b = offset_destino(d.getInput(0), profundidade + 1)
        valor = b + p if b is not None and p is not None else None
    elif opc == PcodeOp.PTRADD:
        i, escala = constante(d.getInput(1)), constante(d.getInput(2))
        b = offset_destino(d.getInput(0), profundidade + 1)
        valor = b + i * escala if b is not None and i is not None and escala is not None and escala > 0 else None
    elif opc in (PcodeOp.INT_ADD, PcodeOp.INT_SUB):
        a, b = d.getInput(0), d.getInput(1)
        base = offset_destino(a, profundidade + 1)
        delta = constante(b)
        if opc == PcodeOp.INT_ADD and base is None:
            base, delta = offset_destino(b, profundidade + 1), constante(a)
        valor = (base + (delta if opc == PcodeOp.INT_ADD else -delta)
                 if base is not None and delta is not None else None)
    else:
        return None
    if valor is not None and -(1 << 63) <= valor < (1 << 63):
        return valor
    return None

def array_simples(tipo):
    tipo = tipo_base(tipo)
    if not isinstance(tipo, Array) or int(tipo.getLength()) <= 0:
        return False
    elem = tipo_base(tipo.getDataType())
    return not isinstance(elem, (Array, Structure, Union)) and int(elem.getLength()) > 0

def buffer_candidato(func, endereco_chamada, offset):
    if offset is None:
        return None, 'Destino de stack nao comprovado pelo High P-code'
    if not CFA_VALIDO:
        return None, 'CFA estatico diferente de 0 ou nao resolvido; reimporte o ELF com a configuracao validada'
    objetos = []
    for var in func.getLocalVariables():
        if (str(var.getSource()) != 'IMPORTED' or not var.isStackVariable()
                or not var.getVariableStorage().isStackStorage()):
            continue
        tipo = tipo_base(var.getDataType())
        base = int(var.getStackOffset())
        n = int(var.getLength())
        if n > 0 and base <= offset < base + n:
            objetos.append((var, tipo, base, n))
    if len(objetos) != 1:
        return None, 'Associacao espacial ausente/ambigua (%d objetos importados)' % len(objetos)
    var, tipo, base, n = objetos[0]
    if int(tipo.getLength()) != n or base >= 0 or base+n > 0:
        return None, 'Tamanho do tipo/armazenamento ou intervalo local nao confirmado'
    linear = True
    for ins in listing.getInstructions(func.getBody(), True):
        if ins.getAddress().compareTo(endereco_chamada) >= 0:
            break
        if ins.getFlowType().isJump() or ins.getFlowType().isConditional():
            linear = False
            break
    if linear:
        regs, salvos = localizar_registradores_salvos(func, endereco_chamada)
        if regs.get('s0') == 0:
            if any(base < off+8 and off < base+n for off in salvos.values()):
                return None, 'Objeto importado intercepta slot salvo; conferir reimportacao/CFA'
    nome = str(var.getName())
    if array_simples(tipo):
        return {'objeto': nome, 'capacidade': base+n-offset,
                'capacidade_externa': base+n-offset, 'membro': False}, (
                    'Array IMPORTED; intervalo=[%d,%d); deslocamento=%d; associacao espacial' % (base, base+n, offset-base))
    if isinstance(tipo, Structure):
        membros = []
        for c in tipo.getDefinedComponents():
            ini = base + int(c.getOffset())
            tam = int(c.getLength())
            ct = tipo_base(c.getDataType())
            if (tam > 0 and base <= ini and ini+tam <= base+n
                    and ini <= offset < ini+tam):
                membros.append((c, ini, tam, ct))
        if len(membros) != 1:
            return None, 'Destino em estrutura sem membro unico reconhecido'
        c, ini, tam, ct = membros[0]
        if not array_simples(ct) or int(ct.getLength()) != tam:
            return None, 'Membro nao e array unidimensional de tamanho fixo suportado'
        nome_c = c.getFieldName() or ('campo_0x%x' % int(c.getOffset()))
        return {'objeto': '%s.%s' % (nome, nome_c), 'capacidade': ini+tam-offset,
                'capacidade_externa': base+n-offset, 'membro': True}, (
                    'Membro IMPORTED candidato; intervalo=[%d,%d); estrutura=[%d,%d); restante estrutura=%d; proveniencia do subobjeto nao comprovada'
                    % (ini, ini+tam, base, base+n, base+n-offset))
    return None, 'Objeto importado nao e array/estrutura suportado (ponteiros nao sao buffers)'

def endereco_constante(v, profundidade=0):
    if v is None or profundidade > 8:
        return None
    if v.isConstant() or v.isAddress():
        return int(v.getOffset())
    d = v.getDef()
    if d is None:
        return None
    if d.getOpcode() in (PcodeOp.COPY, PcodeOp.CAST):
        return endereco_constante(d.getInput(0), profundidade + 1)
    if d.getOpcode() == PcodeOp.PTRSUB:
        base = d.getInput(0)
        desloc = d.getInput(1)
        if (base is not None and desloc is not None
                and base.isConstant() and int(base.getOffset()) == 0
                and desloc.isConstant()):
            return int(desloc.getOffset())
    return None

def string_literal(v):
    valor = endereco_constante(v)
    if valor is None or valor < 0:
        return None
    try:
        addr = currentProgram.getAddressFactory().getDefaultAddressSpace().getAddress(valor)
        saida = []
        for i in range(MAX_STRING):
            b = int(memoria.getByte(addr.add(i))) & 0xff
            if b == 0:
                return ''.join(saida)
            saida.append(chr(b))
    except Exception:
        return None
    return None

def formato_scanf(fmt):
    especificadores = []
    i = 0
    while i < len(fmt):
        if fmt[i] != '%':
            i += 1
            continue
        i += 1
        if i < len(fmt) and fmt[i] == '%':
            i += 1
            continue
        suprimir = False
        if i < len(fmt) and fmt[i] == '*':
            suprimir = True
            i += 1
        ini = i
        while i < len(fmt) and fmt[i].isdigit():
            i += 1
        largura = int(fmt[ini:i]) if i > ini else None
        comprimento = ''
        if fmt[i:i+2] in ('hh', 'll'):
            comprimento = fmt[i:i+2]
            i += 2
        elif i < len(fmt) and fmt[i] in 'hljztL':
            comprimento = fmt[i]
            i += 1
        if i >= len(fmt):
            return None
        conv = fmt[i]
        i += 1
        if conv == '[':
            if i < len(fmt) and fmt[i] == '^':
                i += 1
            if i < len(fmt) and fmt[i] == ']':
                i += 1
            while i < len(fmt) and fmt[i] != ']':
                i += 1
            if i >= len(fmt):
                return None
            i += 1
        if conv not in 'diuoxXfFeEgGaAcspn[':
            return None
        if not suprimir:
            especificadores.append((conv, largura, comprimento))
    return especificadores

def numero_asm(valor):
    valor = str(valor).strip().lower()
    if not re.match(r'^-?(?:0x[0-9a-f]+|[0-9]+)$', valor):
        return None
    try:
        return int(valor, 0)
    except ValueError:
        return None

def localizar_registradores_salvos(func, endereco_chamada):
    regs = {'sp': 0}
    salvos = {}
    for ins in listing.getInstructions(func.getBody(), True):
        if ins.getAddress().compareTo(endereco_chamada) >= 0:
            break
        mnem = str(ins.getMnemonicString()).lower()
        ops = [str(ins.getDefaultOperandRepresentation(i)).strip().lower()
               for i in range(ins.getNumOperands())]

        if mnem == 'c.addi16sp' and len(ops) >= 2 and ops[0] == 'sp':
            delta = numero_asm(ops[-1])
            if delta is not None and 'sp' in regs:
                regs['sp'] += delta
            else:
                regs.pop('sp', None)
        elif mnem == 'c.addi4spn' and len(ops) == 3 and ops[0] == 's0':
            delta = numero_asm(ops[2])
            if delta is not None and ops[1] in regs:
                regs['s0'] = regs[ops[1]] + delta
            else:
                regs.pop('s0', None)
        elif mnem == 'addi' and len(ops) == 3 and ops[0] in ('sp', 's0'):
            delta = numero_asm(ops[2])
            if delta is not None and ops[1] in regs:
                regs[ops[0]] = regs[ops[1]] + delta
            else:
                regs.pop(ops[0], None)
        elif mnem in ('mv', 'c.mv') and len(ops) == 2 and ops[0] in ('sp','s0'):
            if ops[1] in regs:
                regs[ops[0]] = regs[ops[1]]
            else:
                regs.pop(ops[0], None)

        if mnem in ('sd', 'c.sdsp'):
            match = re.search(
                r'\b(ra|s(?:1[01]|[0-9]))\s*,\s*(-?(?:0x[0-9a-f]+|[0-9]+))(?:=>[^()]*)?\s*\(\s*(sp|s0)\s*\)',
                str(ins).lower()
            )
            if match:
                reg = match.group(1)
                desloc = numero_asm(match.group(2))
                base = match.group(3)
                if desloc is not None and base in regs:
                    salvos[reg] = regs[base] + desloc

    return regs, salvos

MAX_CFG_PASSOS = 12000

def cfg_juntar(a, b):
    return tuple(x if x == y else None for x, y in zip(a, b))

def cfg_resolver(entrada, alvo, sucessores, transferir, cancelado=lambda: False, inicial=(0,None), juntar=cfg_juntar):
    from collections import deque
    estados = {entrada: inicial}
    fila = deque([entrada])
    passos = 0
    while fila:
        if cancelado() or passos >= MAX_CFG_PASSOS:
            return None, 'limite de passos/cancelamento', passos
        pc = fila.popleft()
        passos += 1
        posterior = transferir(pc, estados[pc])
        for prox in sucessores(pc):
            novo = juntar(estados[prox], posterior) if prox in estados else posterior
            if prox not in estados or estados[prox] != novo:
                estados[prox] = novo
                fila.append(prox)
    if alvo not in estados:
        return None, 'chamada nao alcancada pelo CFG recuperado', passos
    return estados[alvo], 'ponto fixo CFG; inclui novas chegadas; viabilidade nao verificada', passos

def cfg_signed(x, size):
    bits = 8 * size
    x = x & ((1 << bits)-1)
    return x - (1 << bits) if x & (1 << (bits-1)) else x

def cfg_operacao(op, args, size):
    if op == PcodeOp.COPY and len(args) == 1 and size == 8:
        return args[0]
    if op not in (PcodeOp.INT_ADD, PcodeOp.INT_SUB) or len(args) != 2 or size != 8:
        return None
    a, b = args
    if a is None or b is None:
        return None
    if a[0] == 'rel' and b[0] == 'const':
        return ('rel', cfg_signed(a[1]+(b[1] if op == PcodeOp.INT_ADD else -b[1]), 8))
    if a[0] == 'const' and b[0] == 'rel' and op == PcodeOp.INT_ADD:
        return ('rel', cfg_signed(a[1]+b[1], 8))
    if a[0] == b[0] == 'const':
        return ('const', cfg_signed(a[1]+(b[1] if op == PcodeOp.INT_ADD else -b[1]), 8))
    return None

def cfg_transferir_raw(ins, estado, ancoras):
    regs = list(estado)
    temps = {}
    def indices(v):
        if not v.isRegister():
            return []
        a = v.getAddress()
        ini = int(a.getOffset())
        return [i for i, r in enumerate(ancoras)
                if a.getAddressSpace() == r.getAddressSpace()
                and ini < int(r.getOffset())+8 and int(r.getOffset()) < ini+int(v.getSize())]
    def ler(v):
        if v.isConstant():
            return ('const', cfg_signed(int(v.getOffset()), int(v.getSize())))
        hits = indices(v)
        if len(hits) == 1 and v.getSize() == 8 and v.getAddress() == ancoras[hits[0]]:
            val = regs[hits[0]]
            return ('rel', val) if val is not None else None
        if v.isUnique():
            return temps.get((int(v.getOffset()), int(v.getSize())))
        return None
    ops = ins.getPcode()
    if not ops:
        return (None, None)
    for op in ops:
        opcode = op.getOpcode()
        if opcode in (PcodeOp.BRANCH, PcodeOp.CBRANCH) and op.getInput(0).isConstant():
            return (None, None)
        if opcode == PcodeOp.CALLOTHER:
            return (None, None)
        out = op.getOutput()
        if out is None:
            continue
        val = cfg_operacao(opcode, [ler(op.getInput(i)) for i in range(op.getNumInputs())], int(out.getSize()))
        if out.isUnique():
            temps[(int(out.getOffset()), int(out.getSize()))] = val
        for i in indices(out):
            regs[i] = val[1] if (val is not None and val[0] == 'rel'
                      and out.getSize() == 8 and out.getAddress() == ancoras[i]) else None
    return tuple(regs)

def cfg_diagnosticar_ancoras(func, addr, slots=False, saved_regs=None, ram_id=None):
    try:
        if 'RISCV:LE:64:' not in str(currentProgram.getLanguage().getLanguageID()):
            return None, 'arquitetura fora do escopo RV64', 0
        body = func.getBody()
        ancoras = [currentProgram.getRegister(n).getAddress() for n in ('sp', 's0')]
        def instr(pc):
            i = listing.getInstructionAt(pc)
            if i is None or not body.contains(pc):
                raise ValueError('instrucao fora do corpo: %s' % pc)
            return i
        def sucessores(pc):
            i = instr(pc)
            f = i.getFlowType()
            fall = i.getFallThrough()
            if f.isCall():
                return [fall] if fall is not None else []
            if f.isTerminal() and not f.isConditional():
                return []
            if f.isComputed():
                raise ValueError('fluxo indireto nao resolvido: %s' % pc)
            prox = list(i.getFlows() or []) if f.isJump() else []
            if f.isJump() and not prox:
                raise ValueError('salto sem destino: %s' % pc)
            if fall is not None:
                prox.append(fall)
            if not prox:
                raise ValueError('fluxo sem sucessor: %s' % pc)
            if any(not body.contains(p) for p in prox):
                raise ValueError('aresta fora do corpo: %s' % pc)
            return prox
        def transferir(pc, estado):
            if slots:
                return cfg_slots_transfer(instr(pc), estado, ancoras, saved_regs, ram_id)
            return cfg_transferir_raw(instr(pc), estado, ancoras)
        instr(addr)
        if slots:
            return cfg_resolver(func.getEntryPoint(), addr, sucessores, transferir, monitor.isCancelled, cfg_slots_initial(), cfg_slots_join)
        return cfg_resolver(func.getEntryPoint(), addr, sucessores, transferir, monitor.isCancelled)
    except Exception as e:
        return None, str(e), 0

def cfg_imprimir_ancoras(func, addr):
    estado, nota, passos = cfg_diagnosticar_ancoras(func, addr)
    if estado is None:
        print('  [CFG_ANCORA: INCONCLUSIVO] %s @ %s; %s' % (func.getName(), addr, nota))
        return
    sp, s0 = estado
    status = 'CONFIRMADA' if sp is not None and sp <= 0 and s0 == 0 else 'INCONCLUSIVO'
    print('  [CFG_ANCORA: %s] %s @ %s; sp=%s s0=%s; passos=%d; %s' %
          (status, func.getName(), addr, sp, s0, passos, nota))

CFG_SAVED_NAMES = ('ra',) + tuple('s%d' % i for i in range(12))
MAX_CFG_SLOTS = 128

def cfg_slots_join(a, b):
    return (cfg_juntar(a[0], b[0]), a[1] & b[1], a[2] & b[2],
            a[3] | b[3], a[4] or b[4])

def cfg_slots_initial():
    return ((0, None), frozenset(CFG_SAVED_NAMES), frozenset(), frozenset(), False)

def cfg_slots_transfer(ins, estado, ancoras, saved_regs, ram_id):
    anchors, orig, must, may, bad = estado
    orig, must, may = set(orig), set(must), set(may)
    regs = list(anchors)
    temps = {}
    tags = {}
    def overlap(v, r):
        if not v.isRegister():
            return False
        a = v.getAddress()
        return (a.getAddressSpace() == r.getAddressSpace() and
                int(a.getOffset()) < int(r.getOffset())+8 and
                int(r.getOffset()) < int(a.getOffset())+int(v.getSize()))
    def key(v):
        return (int(v.getOffset()), int(v.getSize()))
    def ler(v):
        if v.isConstant():
            return ('const', cfg_signed(int(v.getOffset()), int(v.getSize())))
        if v.isUnique():
            return temps.get(key(v))
        if v.isRegister() and int(v.getSize()) == 8:
            for idx, r in enumerate(ancoras):
                if v.getAddress() == r and regs[idx] is not None:
                    return ('rel', regs[idx])
        return None
    def tag(v):
        if v.isUnique():
            return tags.get(key(v))
        if v.isRegister() and int(v.getSize()) == 8:
            for nome, r in saved_regs.items():
                if v.getAddress() == r:
                    return (nome, nome in orig)
        return None
    ops = ins.getPcode()
    if not ops:
        return ((None,None), frozenset(), frozenset(must), frozenset(may), True)
    for op in ops:
        opc = op.getOpcode()
        if opc == PcodeOp.CALLOTHER or (opc in (PcodeOp.BRANCH,PcodeOp.CBRANCH) and op.getInput(0).isConstant()):
            return ((None,None), frozenset(), frozenset(must), frozenset(may), True)
        if opc == PcodeOp.STORE:
            space, ptr, src = [op.getInput(i) for i in range(3)]
            t = tag(src)
            if t is not None:
                val = ler(ptr)
                if (not space.isConstant() or (int(space.getOffset()) & 0xffffffff) != ram_id or
                        int(src.getSize()) != 8 or int(ptr.getSize()) != 8 or
                        val is None or val[0] != 'rel' or regs[0] is None):
                    bad = True
                elif regs[0] <= val[1] and val[1]+8 <= 0:
                    if t[1]:
                        slot = (t[0], val[1])
                        must.add(slot); may.add(slot)
                    else:
                        bad = True
                else:
                    bad = True
        out = op.getOutput()
        if out is None:
            continue
        args = [ler(op.getInput(i)) for i in range(op.getNumInputs())]
        val = cfg_operacao(opc, args, int(out.getSize()))
        t = tag(op.getInput(0)) if opc == PcodeOp.COPY and int(out.getSize()) == 8 else None
        if out.isUnique():
            k = key(out)
            for antigo in list(set(temps) | set(tags)):
                if antigo[0] < k[0]+k[1] and k[0] < antigo[0]+antigo[1]:
                    temps.pop(antigo, None); tags.pop(antigo, None)
            temps[k] = val; tags[k] = t
        for nome, r in saved_regs.items():
            if overlap(out, r) and not (t == (nome, True) and out.getAddress() == r and int(out.getSize()) == 8):
                orig.discard(nome)
        for idx, r in enumerate(ancoras):
            if overlap(out, r):
                regs[idx] = val[1] if (val is not None and val[0]=='rel' and
                    int(out.getSize())==8 and out.getAddress()==r) else None
        if regs[0] is None:
            bad = True
        elif any(off < regs[0] for _, off in may):
            bad = True
    if ins.getFlowType().isCall():
        orig.discard('ra')
    if len(may) > MAX_CFG_SLOTS:
        raise ValueError('limite de slots CFG')
    return (tuple(regs), frozenset(orig), frozenset(must), frozenset(may), bad)

def cfg_diagnosticar_slots(func, addr):
    try:
        saved_regs = dict((n,currentProgram.getRegister(n).getAddress()) for n in CFG_SAVED_NAMES)
        ram = currentProgram.getAddressFactory().getDefaultAddressSpace()
        if ram.getAddressableUnitSize() != 1:
            return None, 'espaco nao enderecado por bytes', 0
        ram_id = int(ram.getSpaceID()) & 0xffffffff
        return cfg_diagnosticar_ancoras(func, addr, True, saved_regs, ram_id)
    except Exception as e:
        return None, 'falha CFG slots: '+str(e), 0

def cfg_faixas_slots(slots, destino_offset, quantidade, modo, valores=None, relatorio=None):
    if destino_offset is None:
        return ('INCONCLUSIVO', '', 'Destino na stack nao recuperado')
    candidatos = list(valores) if valores is not None else [quantidade]
    if (modo not in ('exata', 'maxima') or not candidatos or
            any(q is None or q < 0 for q in candidatos)):
        return ('INCONCLUSIVO', '', 'Tamanho da escrita nao conhecido para sobreposicao')
    afetados = []
    detalhes = []
    definitivo = False
    for nome, slot in slots:
        ns = [max(0, min(destino_offset+q, slot+8)-max(destino_offset,slot))
              for q in candidatos]
        minimo = min(ns) if modo == 'exata' else 0
        maximo = max(ns)
        if not maximo:
            continue
        nivel = 'SOBREPOSICAO_IDENTIFICADA' if minimo > 0 else 'SOBREPOSICAO_POTENCIAL'
        definitivo = definitivo or minimo > 0
        afetados.append('%s:%dbyte%s' % (nome,maximo,'' if maximo==1 else 's'))
        detalhes.append('%s:%s minimo=%d maximo=%d' % (nome,nivel,minimo,maximo))
        if relatorio is not None:
            relatorio.setdefault('reg_faixas', []).append(dict(registrador=nome, slot=slot, minimo=minimo, maximo=maximo, classificacao=nivel))
    if afetados:
        nivel = 'SOBREPOSICAO_IDENTIFICADA' if definitivo else 'SOBREPOSICAO_POTENCIAL'
        return (nivel, ','.join(afetados), 'Faixas por slot (bytes): '+ ' | '.join(detalhes) +
                '; campo registros_atingidos indica maximos; interseccao espacial, nao prova corrupcao real')
    return ('SEM_SOBREPOSICAO_NESTA_REGRA', '', 'Nenhuma interseccao nos slots reconhecidos por CFG')

def analisar_registradores(func, addr, destino_offset, quantidade, modo, valores=None, relatorio=None):
    estado, nota, passos = cfg_diagnosticar_slots(func, addr)
    if estado is None:
        return ('INCONCLUSIVO', '', 'CFG slots: '+nota)
    (sp, s0), orig, must, may, bad = estado
    if bad or sp is None or sp > 0 or s0 != 0 or must != may:
        return ('INCONCLUSIVO', '', 'CFG slots: estado divergente ou save nao modelado; must=%d may=%d; sp=%s s0=%s; bad=%s' % (len(must),len(may),sp,s0,bad))
    slots = sorted(must, key=lambda x:(x[1],x[0]))
    if len(set(n for n,o in slots)) != len(slots) or any(a[1]+8>b[1] for a,b in zip(slots,slots[1:])):
        return ('INCONCLUSIVO', '', 'CFG slots: saves concorrentes para registrador ou endereco')
    if not slots:
        if destino_offset is None:
            return ('INCONCLUSIVO', '', 'Destino na stack nao recuperado; nenhum save reconhecido')
        return ('NAO_LOCALIZADOS', '', 'Nenhum save de entrada reconhecido nos caminhos modelados')
    print('  [SLOTS] %s @ %s: %s' % (func.getName(), addr, ', '.join('%s:[%d,%d)' % (n,o,o+8) for n,o in slots)))
    print('  [CFG_SLOTS: CONSISTENTES] must=may=%d; passos=%d; saves espaciais, nao conteudo; ponto fixo' % (len(slots),passos))
    return cfg_faixas_slots(slots, destino_offset, quantidade, modo, valores, relatorio)

canary_cache = {}
canary_symtab = currentProgram.getSymbolTable()
CANARY_MEM = re.compile(r'^(?:c\.)?(?:ld(?:sp)?|sd(?:sp)?)\s+([a-z][a-z0-9]*)\s*,\s*([+-]?(?:0x[0-9a-f]+|\d+))(?:=>[^()]*)?\s*\(\s*([a-z][a-z0-9]*)\s*\)', re.I)


def can_mem(ins, kind):
    m = str(ins.getMnemonicString()).lower()
    if m not in (('ld', 'c.ld', 'c.ldsp') if kind == 'load' else ('sd', 'c.sd', 'c.sdsp')):
        return None
    a = CANARY_MEM.search(str(ins).strip().lower())
    if a is None:
        return None
    try:
        return a.group(1), int(a.group(2), 0), a.group(3)
    except ValueError:
        return None

def can_nome(addr):
    sym = canary_symtab.getPrimarySymbol(addr)
    return str(sym.getName()) if sym is not None else ''

def can_simbolo(ins, nome):
    if nome in str(ins):
        return True
    for ref in ins.getReferencesFrom():
        addr = ref.getToAddress()
        if nome in can_nome(addr):
            return True
        for r in currentProgram.getReferenceManager().getReferencesFrom(addr):
            if nome in can_nome(r.getToAddress()):
                return True
    return False

def can_falha(addr, vistos=None):
    if vistos is None:
        vistos = set()
    if addr is None or str(addr) in vistos or len(vistos) >= 8:
        return False
    vistos.add(str(addr))
    nomes = ('__stack_chk_fail', '__stack_chk_fail_local')
    if nome_normalizado(can_nome(addr)) in nomes:
        return True
    f = manager.getFunctionAt(addr)
    if f is None:
        return False
    if nome_normalizado(f.getName()) in nomes:
        return True
    if f.isThunk():
        real = f.getThunkedFunction(True)
        return real is not None and can_falha(real.getEntryPoint(), vistos)
    if f.isExternal():
        return False
    seq = list(listing.getInstructions(f.getBody(), True))
    if not parece_stub_plt(seq):
        return False
    for ins in seq:
        for ref in ins.getReferencesFrom():
            if nome_normalizado(can_nome(ref.getToAddress())) in nomes:
                return True
            if ref.getReferenceType().isCall() or ref.getReferenceType().isJump():
                if can_falha(ref.getToAddress(), vistos):
                    return True
    return False

def can_chamada_falha(ins):
    return any(can_falha(r.getToAddress()) for r in ins.getReferencesFrom()
               if r.getReferenceType().isCall() or r.getReferenceType().isJump())

def can_ops(ins):
    return [str(ins.getDefaultOperandRepresentation(i)).lower().strip()
            for i in range(ins.getNumOperands())]

def can_xor(ins, a, b):
    m = str(ins.getMnemonicString()).lower()
    ops = can_ops(ins)
    if m == 'xor' and len(ops) == 3 and set(ops[1:]) == set((a, b)):
        return ops[0]
    if m == 'c.xor' and len(ops) == 2 and set(ops) == set((a, b)):
        return ops[0]
    return None

def can_prefixo_guard(seq, i, ptr):
    if i < 1:
        return False
    p = can_mem(seq[i], 'load')
    anterior = seq[i-1]
    return (p is not None and p[0] == ptr and p[2] == ptr
            and str(anterior.getMnemonicString()).lower() == 'auipc'
            and can_ops(anterior)[:1] == [ptr]
            and (can_simbolo(seq[i], '__stack_chk_guard')
                 or can_simbolo(anterior, '__stack_chk_guard')))

def localizar_canario(func):
    chave = str(func.getEntryPoint())
    if chave in canary_cache:
        return canary_cache[chave]
    seq = list(listing.getInstructions(func.getBody(), True))
    falhas = [i for i, ins in enumerate(seq) if can_chamada_falha(ins)]
    candidatos = []
    reservados = ('zero', 'x0', 'sp', 'x2', 's0', 'fp', 'x8')
    for i in range(3, len(seq)):
        store = can_mem(seq[i], 'store')
        load = can_mem(seq[i-1], 'load')
        if store is None or load is None or store[2] != 's0':
            continue
        if (store[0] != load[0] or load[1] != 0 or
                load[0] in reservados or load[2] in reservados):
            continue
        if not can_prefixo_guard(seq, i-2, load[2]):
            continue
        for j in range(i+3, len(seq)-2):
            copia = can_mem(seq[j], 'load')
            guard = can_mem(seq[j+1], 'load')
            if copia is None or guard is None or copia[1:] != store[1:]:
                continue
            if (guard[1] != 0 or guard[0] == copia[0] or
                    copia[0] == guard[2] or
                    any(r in reservados for r in (copia[0], guard[0], guard[2]))):
                continue
            if not can_prefixo_guard(seq, j-1, guard[2]):
                continue
            xor_reg = can_xor(seq[j+2], copia[0], guard[0])
            if xor_reg is None or xor_reg in reservados:
                continue
            k = j+3
            if k < len(seq) and str(seq[k].getMnemonicString()).lower() in ('li', 'c.li'):
                ops = can_ops(seq[k])
                if (len(ops) != 2 or ops[0] == xor_reg or
                        ops[0] in reservados or numero_asm(ops[1]) != 0):
                    continue
                k += 1
            if k+2 >= len(seq) or k+1 not in falhas:
                continue
            branch = seq[k]
            m = str(branch.getMnemonicString()).lower()
            ops = can_ops(branch)
            if m in ('beqz', 'c.beqz'):
                cond = len(ops) >= 1 and ops[0] == xor_reg
            elif m == 'beq':
                cond = len(ops) >= 2 and set(ops[:2]) == set((xor_reg, 'zero'))
            else:
                cond = False
            if not cond or branch.getFallThrough() != seq[k+1].getAddress():
                continue
            if seq[k+2].getAddress() not in list(branch.getFlows()):
                continue
            candidatos.append((seq[i].getAddress(), store[1], branch.getAddress(), seq[k+1].getAddress(),
                               tuple(x.getAddress() for x in seq[i-3:i+1]),
                               tuple(x.getAddress() for x in seq[j-2:k+1]),
                               seq[k+2].getAddress(), seq[j].getAddress()))
    if len(candidatos) == 1:
        r = ('PADRAO_CANARIO_IDENTIFICADO', candidatos[0], 'Guard global, slot, XOR e desvio para falha reconhecidos; padrao local')
    elif falhas:
        r = ('CANARIO_INCONCLUSIVO', None, 'Referencia a stack_chk_fail encontrada; padrao completo nao resolvido (%d candidatos)' % len(candidatos))
    else:
        r = ('PADRAO_NAO_ENCONTRADO', None, 'Sem referencia de falha resolvida; nao prova ausencia de protecao')
    canary_cache[chave] = r
    return r

def can_destino_stack(v, profundidade=0):
    return offset_destino(v, profundidade) is not None

def can_alcancaveis(grafo, inicio, bloquear=None, aresta=None):
    fila = [inicio]
    vistos = set()
    while fila:
        if monitor.isCancelled():
            raise ValueError('cancelamento CFG canario')
        pc = fila.pop()
        if pc == bloquear or pc in vistos:
            continue
        vistos.add(pc)
        for prox in grafo[pc]:
            if (pc, prox) != aresta and prox not in vistos:
                fila.append(prox)
    return vistos

def can_cfg_grafo(func, failure):
    body = func.getBody()
    entrada = func.getEntryPoint()
    grafo, instrucoes, retornos = {}, {}, set()
    fila = [entrada]
    while fila:
        if monitor.isCancelled() or len(grafo) >= MAX_CFG_PASSOS:
            raise ValueError('limite/cancelamento CFG canario')
        pc = fila.pop()
        if pc in grafo:
            continue
        ins = listing.getInstructionAt(pc)
        if ins is None or not body.contains(pc):
            raise ValueError('instrucao/aresta fora do corpo: %s' % pc)
        instrucoes[pc] = ins
        fluxo = ins.getFlowType()
        fall = ins.getFallThrough()
        if pc == failure:
            prox = []
        elif fluxo.isTerminal() and not fluxo.isConditional() and not fluxo.isCall():
            if not any(op.getOpcode() == PcodeOp.RETURN for op in ins.getPcode()):
                raise ValueError('saida terminal nao modelada: %s' % pc)
            retornos.add(pc)
            prox = []
        elif fluxo.isCall():
            if fall is None:
                raise ValueError('chamada sem retorno local nao modelada: %s' % pc)
            prox = [fall]
        else:
            if fluxo.isComputed():
                raise ValueError('fluxo indireto nao resolvido: %s' % pc)
            prox = list(ins.getFlows() or []) if fluxo.isJump() else []
            if fluxo.isJump() and not prox:
                raise ValueError('salto sem destino: %s' % pc)
            if fall is not None:
                prox.append(fall)
            if not prox:
                raise ValueError('fluxo sem sucessor: %s' % pc)
        if any(not body.contains(p) for p in prox):
            raise ValueError('aresta fora do corpo: %s' % pc)
        grafo[pc] = tuple(set(prox))
        fila.extend(p for p in prox if p not in grafo)
    return grafo, instrucoes, retornos

def can_cfg_ancoras(grafo, transferir, entrada):
    from collections import deque
    estados = {entrada: (0, None)}
    fila = deque([entrada])
    passos = 0
    while fila:
        if monitor.isCancelled() or passos >= MAX_CFG_PASSOS:
            raise ValueError('limite/cancelamento de ancoras CFG canario')
        pc = fila.popleft()
        passos += 1
        if not grafo[pc]:
            continue
        posterior = transferir(pc, estados[pc])
        for prox in grafo[pc]:
            novo = cfg_juntar(estados[prox], posterior) if prox in estados else posterior
            if prox not in estados or estados[prox] != novo:
                estados[prox] = novo
                fila.append(prox)
    return estados, passos

def can_cfg_validar(grafo, retornos, entrada, alvo, info, estados):
    store, slot, branch, failure, init_seq, check_seq, sucesso, copia = info
    essenciais = set(init_seq) | set(check_seq) | set((alvo, failure, sucesso))
    if not essenciais.issubset(grafo):
        return False, 'padrao/chamada nao alcancado pelo CFG'
    preds = dict((pc, set()) for pc in grafo)
    for pc, prox in grafo.items():
        for p in prox:
            preds[p].add(pc)
    for seq in (init_seq, check_seq):
        for a,b in zip(seq, seq[1:]):
            if set(grafo[a]) != set((b,)) or preds[b] != set((a,)) or b == entrada:
                return False, 'entrada alternativa ou fluxo nao sequencial no padrao'
    if set(grafo[branch]) != set((failure, sucesso)) or preds[failure] != set((branch,)) or grafo[failure]:
        return False, 'arestas de igualdade/falha nao confirmadas'
    if alvo in set(init_seq) | set(check_seq) | set((failure, sucesso)):
        return False, 'chamada coincide com o padrao de protecao'
    sem_store = can_alcancaveis(grafo, entrada, bloquear=store)
    if alvo in sem_store or copia in sem_store:
        return False, 'caminho sem inicializacao do canario'
    apos = can_alcancaveis(grafo, alvo)
    if not (apos & retornos):
        return False, 'nenhum retorno normal recuperado apos a chamada'
    if branch not in apos:
        return False, 'verificacao nao alcancada apos a chamada'
    sem_check = can_alcancaveis(grafo, alvo, aresta=(branch, sucesso))
    if sem_check & retornos:
        return False, 'retorno normal pode contornar verificacao'
    if store in sem_check:
        return False, 'reinicializacao do canario antes da verificacao'
    entre = can_alcancaveis(grafo, store) & (can_alcancaveis(preds, alvo) | can_alcancaveis(preds, copia))
    for pc in entre:
        sp, s0 = estados.get(pc, (None,None))
        if sp is None or s0 != 0 or not (sp <= slot and slot+8 <= 0):
            return False, 'ancora/slot fora do frame ou divergente em %s' % pc
    return True, 'inicializacao domina chamada/check; retorno normal nao contorna igualdade; slot no frame nos caminhos modelados'

def can_cfg_confirmar(func, addr, info):
    grafo, instrucoes, retornos = can_cfg_grafo(func, info[3])
    ancoras = [currentProgram.getRegister(n).getAddress() for n in ('sp','s0')]
    estados, passos = can_cfg_ancoras(grafo, lambda pc,e: cfg_transferir_raw(instrucoes[pc],e,ancoras), func.getEntryPoint())
    ok, nota = can_cfg_validar(grafo, retornos, func.getEntryPoint(), addr, info, estados)
    return ok, nota+'; passos=%d; falha assumida nao retornante; ABI presumida; viabilidade nao verificada' % passos

def can_faixas(slot, off, quantidade, modo, valores=None, relatorio=None):
    candidatos = list(valores) if valores is not None else [quantidade]
    if (off is None or modo not in ('exata','maxima') or not candidatos or
            any(q is None or q < 0 for q in candidatos)):
        return 'CANARIO_INCONCLUSIVO', '', 'destino/tamanho nao confirmado'
    ns = [max(0, min(off+q,slot+8)-max(off,slot)) for q in candidatos]
    minimo = min(ns) if modo == 'exata' else 0
    maximo = max(ns)
    status = ('CANARIO_ATINGIDO' if minimo > 0 else
              'CANARIO_POTENCIALMENTE_ATINGIDO' if maximo > 0 else 'CANARIO_NAO_ATINGIDO')
    if relatorio is not None:
        relatorio['can_min'] = minimo
        relatorio['can_max'] = maximo
    return status, str(maximo), ('minimo=%d maximo=%d; bytes indica maximo; interseccao espacial, nao prova falha em execucao' % (minimo,maximo))

def analisar_canario(func, addr, dest, off, quantidade, modo, valores=None, relatorio=None):
    status, info, nota = localizar_canario(func)
    if info is None:
        return status, '', '', nota
    store_addr, slot, branch, failure = info[:4]
    faixa = '[%d,%d)' % (slot, slot+8)
    nota += '; store=%s branch=%s fail=%s' % (store_addr, branch, failure)
    try:
        ok, diag = can_cfg_confirmar(func, addr, info)
    except Exception as e:
        ok, diag = False, str(e)
    nota += '; CFG_CANARIO: %s; %s' % ('CONFIRMADO' if ok else 'INCONCLUSIVO', diag)
    if relatorio is not None:
        relatorio['can_cfg'] = 'CONFIRMADO' if ok else 'INCONCLUSIVO'
    if not ok:
        return 'CANARIO_INCONCLUSIVO', faixa, '', nota
    estado, n, detalhe = can_faixas(slot, off if can_destino_stack(dest) else None, quantidade, modo, valores, relatorio)
    return estado, faixa, n, nota+'; '+detalhe

def salvar_resultado(func, addr, api, destino, capacidade_info,
                     quantidade, situacao, detalhe, registro_status='NAO_ANALISADO',
                     registros_atingidos='', registro_obs='',
                     canario=('NAO_ANALISADO', '', '', ''), motivos=None, valores=None,
                     modo=None, relatorio=None):
    objeto = capacidade_info['objeto'] if capacidade_info else '?'
    capacidade = capacidade_info['capacidade'] if capacidade_info else None
    motivos = list(motivos or [])
    if situacao == 'RISCO_FORMAT_STRING':
        motivos.append('FORMATO_NAO_COMPROVADAMENTE_CONSTANTE')
    motivo_texto = '|'.join(motivos)
    valores_texto = ','.join(str(x) for x in valores) if valores is not None else ''
    registro = [str(currentProgram.getName()), str(func.getName()), str(addr),
                api, str(destino), objeto, str(capacidade), str(quantidade),
                situacao, detalhe, registro_status, registros_atingidos, registro_obs] + list(canario) + [motivo_texto, valores_texto]
    meta = metadados_apresentacao(registro, capacidade_info, quantidade, valores, modo, relatorio)
    resultados.append(registro)
    metadados_resultados.append(meta)
    print('\n[#%04d] [%s] %s em %s' % (len(resultados), situacao, api, addr))
    print('  funcao=%s destino=%s objeto=%s capacidade=%s escrita=%s' %
          (func.getName(), destino, objeto, capacidade, quantidade))
    print('  %s' % detalhe)
    if motivos:
        print('  [MOTIVOS] ' + motivo_texto)
    if valores is not None and len(valores) > 1:
        print('  [SSA] tamanhos candidatos={%s}; escrita=%s e maximo do conjunto' % (valores_texto, quantidade))
    if capacidade_info and capacidade_info.get('membro'):
        print('  [LIMITES] membro_restante=%s objeto_externo_restante=%s' % (capacidade, capacidade_info['capacidade_externa']))
    print('  [REGISTROS: %s] %s' % (registro_status,
          (registros_atingidos + "; " + registro_obs) if registros_atingidos else registro_obs))
    print('  [CANARIO: %s] slot=%s bytes=%s %s' % canario)

def regra_limites(capacidade_info, quantidade, modo):
    motivos = []
    if quantidade is not None and quantidade < 0:
        return 'INCONCLUSIVO', 'Tamanho negativo/interpretacao nao suportada', motivos
    if modo == 'ilimitada':
        motivos.append('TAMANHO_SEM_LIMITE_COMPROVADO')
        if capacidade_info is None:
            motivos.append('DESTINO_OU_CAPACIDADE_NAO_COMPROVADOS')
        return 'RISCO_POTENCIAL', 'Escrita sem limite estatico recuperado pela regra', motivos
    if capacidade_info is None:
        return 'INCONCLUSIVO', 'Capacidade nao recuperada', motivos
    if quantidade is None:
        return 'INCONCLUSIVO', 'Tamanho nao determinado', motivos
    cap = capacidade_info['capacidade']
    externo = capacidade_info['capacidade_externa']
    if quantidade <= cap:
        return 'SEM_EXCESSO_NESTA_REGRA', 'Tamanho conhecido nao excede capacidade candidata', motivos
    if modo == 'maxima':
        motivos.append('LIMITE_MAXIMO_EXCESSIVO')
    if capacidade_info['membro'] and quantidade <= externo:
        motivos.append('AMBIGUIDADE_DE_SUBOBJETO')
        return 'RISCO_POTENCIAL', ('Excede membro candidato em %d bytes, mas cabe na estrutura; '
                                   'proveniencia do subobjeto nao comprovada' % (quantidade-cap)), motivos
    status = 'EXCESSO_IDENTIFICADO' if modo == 'exata' else 'RISCO_POTENCIAL'
    return status, 'Excede capacidade restante do objeto externo em %d bytes' % (quantidade-externo), motivos

def agregar_tamanhos(capacidade_info, valores, modo):
    if not valores or any(x < 0 for x in valores):
        return 'INCONCLUSIVO', 'Conjunto de tamanhos ausente ou com valor negativo nao suportado', []
    resultados_locais = [regra_limites(capacidade_info, q, modo) for q in valores]
    estados = [r[0] for r in resultados_locais]
    motivos = sorted(set(m for r in resultados_locais for m in r[2]))
    if all(e == estados[0] for e in estados):
        status = estados[0]
    elif 'INCONCLUSIVO' in estados:
        status = 'INCONCLUSIVO'
    else:
        status = 'RISCO_POTENCIAL'
    if status == 'RISCO_POTENCIAL' and len(set(estados)) > 1:
        motivos.append('EXCESSO_DEPENDENTE_DO_VALOR_SSA')
    detalhe = '; '.join('%d B: %s (%s)' % (q, r[0], r[1]) for q, r in zip(valores, resultados_locais))
    return status, detalhe+'; viabilidade de caminhos nao verificada', motivos

def classificar(func, addr, api, destino, quantidade, modo, observacao, valores=None):
    relatorio = {}
    off = offset_destino(destino)
    cfg_imprimir_ancoras(func, addr)
    multiplos = valores is not None and len(valores) > 1
    if valores is not None and any(q < 0 for q in valores):
        quantidade = None
    reg_status, reg_atingidos, reg_obs = analisar_registradores(
        func, addr, off, quantidade, modo, valores, relatorio)
    try:
        canario = analisar_canario(func, addr, destino, off, quantidade, modo, valores, relatorio)
    except Exception as e:
        canario = ('CANARIO_INCONCLUSIVO', '', '', 'Falha no modulo: ' + str(e))
        for chave in ('can_min', 'can_max', 'can_cfg'):
            relatorio.pop(chave, None)
    try:
        capacidade_info, motivo = buffer_candidato(func, addr, off)
    except Exception as e:
        capacidade_info, motivo = None, 'Falha na recuperacao DWARF: '+str(e)
    if multiplos:
        status, detalhe, motivos = agregar_tamanhos(capacidade_info, valores, modo)
    else:
        if valores is not None and any(q < 0 for q in valores):
            status, detalhe, motivos = 'INCONCLUSIVO', 'Tamanho negativo/interpretacao nao suportada', []
        else:
            status, detalhe, motivos = regra_limites(capacidade_info, quantidade, modo)
    salvar_resultado(func, addr, api, off, capacidade_info, quantidade,
                    status, detalhe + '. ' + observacao + '; ' + motivo,
                    reg_status, reg_atingidos, reg_obs, canario, motivos, valores, modo, relatorio)

def processar_scanf(func, addr, op, api):
    fmt_pos = {'scanf': 0, 'fscanf': 1, 'sscanf': 1}[api]
    fmt_node = argumento(op, fmt_pos)
    fmt = string_literal(fmt_node)
    if fmt is None:
        salvar_resultado(func, addr, api, '?', None, None,
                        'INCONCLUSIVO', 'Formato scanf nao recuperado como string constante')
        return
    especificadores = formato_scanf(fmt)
    if especificadores is None:
        salvar_resultado(func, addr, api, '?', None, None,
                        'INCONCLUSIVO', 'Formato scanf complexo/nao suportado: ' + repr(fmt))
        return
    primeiro_arg = fmt_pos + 1
    perigosos = 0
    for i, (conv, largura, comprimento) in enumerate(especificadores):
        if conv not in ('s', '[', 'c'):
            continue
        perigosos += 1
        dest = argumento(op, primeiro_arg + i)
        if dest is None:
            salvar_resultado(func, addr, api, '?', None, None,
                            'INCONCLUSIVO', 'Argumento variadico nao recuperado: ' + repr(fmt))
            continue
        if comprimento == 'l':
            salvar_resultado(func, addr, api, '?', None, None,
                            'INCONCLUSIVO', 'Conversao wide-character nao suportada')
            continue
        if conv == 'c':
            maximo = largura if largura is not None else 1
            modo = 'maxima'
        elif largura is None:
            maximo = None
            modo = 'ilimitada'
        else:
            maximo = largura + 1
            modo = 'maxima'
        classificar(func, addr, api + ' %' + conv, dest, maximo, modo,
                   'Formato=%r, largura=%s; escrita depende da entrada' % (fmt, largura))
    if perigosos == 0:
        print('[INFO] %s em %s: sem %%s, %%[ ou %%c analisaveis' % (api, addr))

def processar_op(func, op):
    if op.getOpcode() != PcodeOp.CALL:
        return
    alvo = op.getInput(0)
    api = resolver_sink(getFunctionAt(alvo.getAddress()))
    if api is None:
        return
    addr = op.getSeqnum().getTarget()
    if api in ('scanf', 'fscanf', 'sscanf'):
        processar_scanf(func, addr, op, api)
        return
    dest_pos, qtd_pos, modo = SINKS[api]
    dest = argumento(op, dest_pos)
    if dest is None:
        salvar_resultado(func, addr, api, '?', None, None,
                        'INCONCLUSIVO', 'Argumento de destino nao recuperado')
        return
    valores = tamanhos_possiveis(argumento(op, qtd_pos)) if qtd_pos is not None else None
    quantidade = max(valores) if valores else None
    observacao = 'Comprimento da escrita conforme semantica da API'
    if api in ('strcpy', 'stpcpy'):
        literal = string_literal(argumento(op, 1))
        if literal is not None:
            quantidade = len(literal) + 1
            modo = 'exata'
            observacao = 'Origem constante conhecida; inclui terminador NUL'
        else:
            modo = 'ilimitada'
            observacao = 'Tamanho da string de origem desconhecido'
    elif api == 'strncat':
        modo = 'ilimitada'
        observacao = 'Exige comprimento atual do destino; n sozinho nao basta'
    elif api == 'fgets':
        observacao = 'Limite inclui terminador; escrita efetiva pode ser menor'
    elif api in ('snprintf', 'read', 'recv', 'recvfrom'):
        observacao = 'Tamanho indica limite maximo, nao escrita garantida'
    elif api == 'gets':
        observacao = 'API sem limite de entrada; descontinuada/removida de C11'
    classificar(func, addr, api, dest, quantidade, modo, observacao, valores)

def indice_parametro(v, func_high, profundidade=0):
    if v is None or profundidade > 8:
        return None
    h = v.getHigh()
    if h is not None:
        if isinstance(h, HighParam):
            return int(h.getSlot())
        try:
            sym = h.getSymbol()
            if sym is not None and sym.isParameter():
                mapa = func_high.getLocalSymbolMap()
                for i in range(mapa.getNumParams()):
                    p = mapa.getParamSymbol(i)
                    if p is not None and p.getId() == sym.getId():
                        return i
        except Exception:
            pass
    d = v.getDef()
    if d is not None and d.getOpcode() in (PcodeOp.COPY, PcodeOp.CAST):
        return indice_parametro(d.getInput(0), func_high, profundidade + 1)
    return None

def resumo_wrapper(func, high):
    if func.isExternal() or func.isThunk():
        return None
    ins = list(listing.getInstructions(func.getBody(), True))
    if parece_stub_plt(ins):
        return None
    chamadas = []
    ops = high.getPcodeOps()
    while ops.hasNext():
        op = ops.next()
        codigo = op.getOpcode()
        if codigo in (PcodeOp.CBRANCH, PcodeOp.BRANCHIND, PcodeOp.CALLIND):
            return None
        if codigo == PcodeOp.CALL:
            chamadas.append(op)
    if len(chamadas) != 1:
        return None
    op = chamadas[0]
    api = resolver_sink(getFunctionAt(op.getInput(0).getAddress()))
    if api is None or api not in ('memcpy', 'memmove', 'memset', 'strncpy',
                                   'read', 'fgets', 'recv', 'recvfrom'):
        return None
    dest_pos, qtd_pos, modo = SINKS[api]
    if qtd_pos is None:
        return None
    dest_slot = indice_parametro(argumento(op, dest_pos), high)
    q_v = argumento(op, qtd_pos)
    q_slot = indice_parametro(q_v, high)
    q_const = constante(q_v)
    if dest_slot is None or (q_slot is None and q_const is None):
        return None
    return {'api': api, 'dest_slot': dest_slot,
            'q_slot': q_slot, 'q_const': q_const, 'modo': modo,
            'wrapper': func.getName()}

def preparar_resumos(decompiler, funcoes):
    if not HABILITAR_WRAPPERS:
        return
    for func in funcoes:
        if monitor.isCancelled():
            break
        try:
            if func.isExternal() or func.isThunk():
                continue
            instrs = list(listing.getInstructions(func.getBody(), True))
            if len(instrs) > 80 or parece_stub_plt(instrs):
                continue
            execucao['wrappers_tentativas'] += 1
            try:
                res = decompiler.decompileFunction(func, 30, monitor)
                high = res.getHighFunction() if res.decompileCompleted() else None
            except (Exception, JavaException) as e:
                execucao['wrappers_falha_decomp'] += 1
                print('[INCONCLUSIVO] Decompilacao wrapper %s: %s' % (func.getName(), e))
                continue
            if high is None:
                execucao['wrappers_falha_decomp'] += 1
                print('[INCONCLUSIVO] Falha de decompilacao wrapper: ' + func.getName())
                continue
            if monitor.isCancelled():
                break
            resumo = resumo_wrapper(func, high)
            if resumo is not None:
                resumos_wrappers[str(func.getEntryPoint())] = resumo
                execucao['wrappers_reconhecidos'] += 1
                print('[WRAPPER] %s -> %s (destino=param%d, tamanho=%s)' %
                      (func.getName(), resumo['api'], resumo['dest_slot'],
                       ('param%d' % resumo['q_slot']) if resumo['q_slot'] is not None
                       else str(resumo['q_const'])))
        except (Exception, JavaException) as e:
            registrar_erro_execucao('preparacao wrapper', func, e)

def processar_wrapper_chamada(func, op):
    if not HABILITAR_WRAPPERS or op.getOpcode() != PcodeOp.CALL:
        return
    destino_func = getFunctionAt(op.getInput(0).getAddress())
    if destino_func is None:
        return
    resumo = resumos_wrappers.get(str(destino_func.getEntryPoint()))
    if resumo is None:
        return
    dest = argumento(op, resumo['dest_slot'])
    if dest is None:
        return
    quantidade = resumo['q_const']
    valores = [quantidade] if quantidade is not None else None
    if resumo['q_slot'] is not None:
        valores = tamanhos_possiveis(argumento(op, resumo['q_slot']))
        quantidade = max(valores) if valores else None
    addr = op.getSeqnum().getTarget()
    obs = ('Propagacao de UM nivel por wrapper=%s ate %s; '
           'parametros do destino e do tamanho repassados sem transformacoes' %
           (resumo['wrapper'], resumo['api']))
    classificar(func, addr, 'via %s -> %s' % (resumo['wrapper'], resumo['api']),
               dest, quantidade, resumo['modo'], obs, valores)

def resolver_formato_func(func, profundidade=0, visitados=None):
    if func is None or profundidade > MAX_RECURSAO:
        return None
    if visitados is None:
        visitados = set()
    chave = str(func.getEntryPoint())
    if chave in visitados:
        return None
    visitados.add(chave)
    nome = nome_normalizado(func.getName())
    if nome in FORMAT_SINKS:
        return nome
    if func.isThunk():
        return resolver_formato_func(func.getThunkedFunction(True),
                                    profundidade + 1, visitados)
    if func.isExternal():
        return None
    ins = list(listing.getInstructions(func.getBody(), True))
    if not parece_stub_plt(ins):
        return None
    chamadas = []
    for i in ins:
        for ref in i.getReferencesFrom():
            if ref.getReferenceType().isCall():
                chamadas.append(getFunctionAt(ref.getToAddress()))
    if len(chamadas) != 1:
        return None
    return resolver_formato_func(chamadas[0], profundidade + 1, visitados)

def formato_constante_rodata(v):
    addr_val = endereco_constante(v)
    if addr_val is None:
        return None
    try:
        addr = currentProgram.getAddressFactory().getDefaultAddressSpace().getAddress(addr_val)
        bloco = memoria.getBlock(addr)
        if bloco is None or not bloco.isRead() or bloco.isWrite() or bloco.isExecute():
            return None
        return string_literal(v)
    except Exception:
        return None

def processar_formato(func, op):
    if not HABILITAR_FORMAT_STRING or op.getOpcode() != PcodeOp.CALL:
        return
    api = resolver_formato_func(getFunctionAt(op.getInput(0).getAddress()))
    if api is None:
        return
    addr = op.getSeqnum().getTarget()
    fmt_v = argumento(op, FORMAT_SINKS[api])
    if fmt_v is None:
        salvar_resultado(func, addr, api+' [formato]', '?', None, None,
                        'INCONCLUSIVO', 'Argumento de formato nao recuperado')
        return
    fmt = formato_constante_rodata(fmt_v)
    if fmt is not None:
        salvar_resultado(func, addr, api+' [formato]', '?', None, None,
                        'FORMATO_CONSTANTE', 'Formato reconhecido em bloco somente-leitura')
    else:
        salvar_resultado(func, addr, api+' [formato]', '?', None, None,
                        'RISCO_FORMAT_STRING',
                        'Formato nao comprovadamente constante em memoria somente-leitura; '
                        'NAO comprova controle por usuario (CWE-134 potencial)')

def perfil_suportado(formato, linguagem):
    if formato not in ('Executable and Linking Format (ELF)', 'ELF'):
        return False, 'Formato fora do perfil ELF validado'
    if linguagem != 'RISCV:LE:64:RV64GC':
        return False, 'Linguagem fora do perfil RISCV:LE:64:RV64GC validado'
    return True, ''

def registrar_erro_execucao(etapa, func, erro):
    execucao['erros_execucao'] += 1
    nome = str(func.getName()) if func is not None else '-'
    endereco = str(func.getEntryPoint()) if func is not None else '-'
    print('[ERRO] etapa=%s funcao=%s entrada=%s: %s' % (etapa, nome, endereco, erro))

def analisar_funcao(decompiler, func):
    execucao['funcoes_visitadas'] += 1
    if func.isExternal():
        execucao['funcoes_externas'] += 1
        return
    instrs = list(listing.getInstructions(func.getBody(), True))
    if 0 < len(instrs) <= MAX_FUNCOES_STUB and resolver_sink(func) is not None:
        execucao['funcoes_stubs'] += 1
        return
    try:
        res = decompiler.decompileFunction(func, 30, monitor)
        high = res.getHighFunction() if res.decompileCompleted() else None
    except (Exception, JavaException) as e:
        execucao['funcoes_falha_decomp'] += 1
        print('[INCONCLUSIVO] Falha de decompilacao: %s @ %s: %s' %
              (func.getName(), func.getEntryPoint(), e))
        return
    if high is None:
        execucao['funcoes_falha_decomp'] += 1
        print('[INCONCLUSIVO] Falha de decompilacao: %s @ %s' %
              (func.getName(), func.getEntryPoint()))
        return
    execucao['funcoes_decompiladas'] += 1
    ops = high.getPcodeOps()
    while ops.hasNext():
        if monitor.isCancelled():
            return
        op = ops.next()
        codigo = op.getOpcode()
        direta = codigo == PcodeOp.CALL
        if direta:
            execucao['calls_diretas'] += 1
        elif codigo == PcodeOp.CALLIND:
            execucao['calls_indiretas'] += 1
        antes = len(resultados)
        try:
            processar_op(func, op)
            processar_wrapper_chamada(func, op)
            processar_formato(func, op)
        except (Exception, JavaException) as e:
            if direta:
                execucao['calls_interrompidas'] += 1
            registrar_erro_execucao('P-code @ %s' % op.getSeqnum().getTarget(), func, e)
            return
        if monitor.isCancelled():
            if direta:
                execucao['calls_interrompidas'] += 1
            return
        if direta:
            chave = 'calls_com_resultado' if len(resultados) > antes else 'calls_sem_resultado'
            execucao[chave] += 1
    execucao['funcoes_processadas'] += 1

def executar_analise():
    decompiler = None
    try:
        decompiler = DecompInterface()
        if not decompiler.openProgram(currentProgram):
            registrar_erro_execucao('abertura decompilador', None, 'openProgram retornou False')
        else:
            funcoes = list(manager.getFunctions(True))
            execucao['funcoes_listadas'] = len(funcoes)
            preparar_resumos(decompiler, funcoes)
            for func in funcoes:
                if monitor.isCancelled():
                    break
                try:
                    analisar_funcao(decompiler, func)
                except (Exception, JavaException) as e:
                    registrar_erro_execucao('analise funcao', func, e)
    except (Exception, JavaException) as e:
        registrar_erro_execucao('execucao geral', None, e)
    finally:
        if decompiler is not None:
            try:
                decompiler.dispose()
            except (Exception, JavaException) as e:
                registrar_erro_execucao('dispose', None, e)
    if monitor.isCancelled():
        return 'CANCELADA'
    if (execucao['funcoes_falha_decomp'] or execucao['wrappers_falha_decomp'] or
            execucao['erros_execucao']):
        return 'PARCIAL'
    return 'CONCLUIDA'

def imprimir_cobertura(estado):
    print('\n=== COBERTURA OPERACIONAL ===')
    print('Estado da execucao: ' + estado)
    for chave in sorted(execucao):
        print('%s: %d' % (chave, execucao[chave]))
    print('funcoes_nao_visitadas_na_etapa_principal: %d' %
          (execucao['funcoes_listadas'] - execucao['funcoes_visitadas']))
    print('Chamadas contabilizadas por operacao High P-code visitada, nao por endereco unico.')
    print('CALL sem resultado inclui chamadas fora das regras e chamadas suportadas sem linha.')
    print('CALLIND nao analisadas diretamente; nao equivalem a vulnerabilidades.')
    print('Uma CALL pode gerar varias linhas (scanf, formatos, wrappers).')
    print('Falhas nos modulos ja tratadas como inconclusivas permanecem nos resultados.')
    print('CONCLUIDA nao significa cobertura total nem ausencia de vulnerabilidades.')

def metadados_apresentacao(registro, info, quantidade, valores, modo, relatorio):
    meta = dict(relatorio or {})
    meta['tipo'] = 'FORMATO' if registro[3].endswith(' [formato]') else 'BUFFER'
    meta['modo'] = modo
    meta['externa'] = info['capacidade_externa'] if info else None

    ns = list(valores) if valores is not None else [quantidade]
    if (info and modo in ('exata', 'maxima') and ns and
            all(n is not None and n >= 0 for n in ns)):
        for chave, cap in (('candidato', info['capacidade']), ('externo', info['capacidade_externa'])):
            excessos = [max(0, n-cap) for n in ns]
            meta['excesso_'+chave+'_min'] = min(excessos) if modo == 'exata' else 0
            meta['excesso_'+chave+'_max'] = max(excessos)
    return meta

def faixa_apresentacao(a, b):
    if a is None or b is None:
        return 'desconhecida'
    return '%d B' % a if a == b else '%d a %d B' % (a, b)

def local_apresentacao(i, r):
    print('  #%04d | %s @ %s | %s' % (i, r[1], r[2], r[3]))
    if not r[3].endswith(' [formato]'):
        objeto = r[5] if r[5] != '?' else 'desconhecido'
        capacidade = r[6]+' B' if r[6] != 'None' else 'desconhecida'
        print('    Objeto candidato: %s | Capacidade restante: %s | Offset: %s' % (objeto, capacidade, r[4]))

def resumo_buffer(r, m):
    if m.get('modo') == 'ilimitada':
        escrita = 'sem limite estatico recuperado'
    elif r[7] == 'None':
        escrita = 'desconhecida'
    else:
        escrita = '{%s} B' % r[18] if r[18] else r[7]+' B'
        if m.get('modo') == 'maxima':
            escrita += ' (limite maximo, nao escrita garantida)'
    print('    Escrita: %s' % escrita)
    if m.get('excesso_candidato_max') is not None:
        candidato = faixa_apresentacao(m.get('excesso_candidato_min'), m.get('excesso_candidato_max'))
        if m.get('externa') != int(r[6]):
            print('    Excesso sobre candidato: %s | Sobre objeto externo: %s' % (candidato, faixa_apresentacao(m.get('excesso_externo_min'), m.get('excesso_externo_max'))))
        else:
            print('    Excesso sobre capacidade candidata: %s' % candidato)
    if r[17]:
        print('    Motivos: %s' % r[17])
    if r[8] == 'INCONCLUSIVO':
        print('    Motivo (detalhe original): %s' % r[9])

def resumo_reg(r, m):
    for f in m.get('reg_faixas', []):
        print('    %s: %s | %s' % (f['registrador'], f['classificacao'], faixa_apresentacao(f['minimo'], f['maximo'])))
    if r[10] == 'INCONCLUSIVO' or (r[11] and not m.get('reg_faixas')):
        print('    %s' % r[12])

def resumo_can(r, m):
    if r[14]:
        print('    Slot: %s | CFG: %s | Sobreposicao: %s' % (r[14], m.get('can_cfg', 'nao confirmado'), faixa_apresentacao(m.get('can_min'), m.get('can_max'))))
    if r[13] == 'CANARIO_INCONCLUSIVO':
        print('    Motivo (detalhe original): %s' % r[16])

def imprimir_grupo(titulo, itens, coluna, ordem, detalhar, somente=None):
    print('\n--- %s (%d linhas) ---' % (titulo, len(itens)))
    grupos = {}
    for i, r, m in itens:
        grupos.setdefault(r[coluna], []).append((i, r, m))
    chaves = list(ordem) + sorted(k for k in grupos if k not in ordem)
    for chave in chaves:
        print('  %-36s %d' % (chave, len(grupos.get(chave, []))))
    for chave in chaves:
        linhas = grupos.get(chave, [])
        if not linhas or chave == 'NAO_ANALISADO' or (somente is not None and chave not in somente):
            continue
        print('\n[%s]' % chave)
        for i, r, m in linhas:
            local_apresentacao(i, r)
            detalhar(r, m)

def imprimir_resultados(estado):
    print('\n' + '='*68)
    print('RESUMO FINAL - %s' % currentProgram.getName())
    print('Estado: %s | Ocorrencias (linhas): %d' % (estado, len(resultados)))
    print('IDs identificam linhas, nao vulnerabilidades unicas nem chamadas unicas.')
    if estado != 'CONCLUIDA':
        print('[AVISO] Relatorio incompleto ou rejeitado; nao interpretar como analise integral.')
    itens = [(i+1, r, m) for i, (r, m) in enumerate(zip(resultados, metadados_resultados))]
    buffers = [x for x in itens if x[2]['tipo'] == 'BUFFER']
    formatos = [x for x in itens if x[2]['tipo'] == 'FORMATO']
    relevantes = [x for x in itens if (x[1][8] in ('EXCESSO_IDENTIFICADO','RISCO_POTENCIAL','RISCO_FORMAT_STRING') or
                    x[1][10] in ('SOBREPOSICAO_IDENTIFICADA','SOBREPOSICAO_POTENCIAL') or
                    x[1][13] in ('CANARIO_ATINGIDO','CANARIO_POTENCIALMENTE_ATINGIDO'))]
    print('\nOCORRENCIAS COM INDICIOS EM ALGUM MODULO: %d linhas' % len(relevantes))
    for i, r, m in relevantes:
        local_apresentacao(i, r)
        print('    %s: %s' % ('Formato' if m['tipo']=='FORMATO' else 'Buffer', r[8]))
        if m['tipo']=='BUFFER':
            print('    Registradores: %s | Canario: %s' % (r[10], r[13]))
            if m.get('reg_faixas'):
                print('    Slots atingidos: %s' % ', '.join('%s (%s)' % (f['registrador'], faixa_apresentacao(f['minimo'], f['maximo'])) for f in m['reg_faixas']))
            if r[13] in ('CANARIO_ATINGIDO','CANARIO_POTENCIALMENTE_ATINGIDO'):
                print('    Canario: %s' % faixa_apresentacao(m.get('can_min'), m.get('can_max')))
    imprimir_grupo('LIMITES DE BUFFER', buffers, 8,
                   ('EXCESSO_IDENTIFICADO','RISCO_POTENCIAL','SEM_EXCESSO_NESTA_REGRA','INCONCLUSIVO'), resumo_buffer)
    print('\nNos indices de registradores/canarios, listam-se sobreposicoes e inconclusoes. Demais linhas: ver detalhes iniciais ou CSV.')
    imprimir_grupo('REGISTRADORES SALVOS', itens, 10,
                   ('SOBREPOSICAO_IDENTIFICADA','SOBREPOSICAO_POTENCIAL','SEM_SOBREPOSICAO_NESTA_REGRA','NAO_LOCALIZADOS','INCONCLUSIVO','NAO_ANALISADO'), resumo_reg,
                   ('SOBREPOSICAO_IDENTIFICADA','SOBREPOSICAO_POTENCIAL','INCONCLUSIVO'))
    imprimir_grupo('STACK CANARY', itens, 13,
                   ('CANARIO_ATINGIDO','CANARIO_POTENCIALMENTE_ATINGIDO','CANARIO_NAO_ATINGIDO','PADRAO_NAO_ENCONTRADO','CANARIO_INCONCLUSIVO','NAO_ANALISADO'), resumo_can,
                   ('CANARIO_ATINGIDO','CANARIO_POTENCIALMENTE_ATINGIDO','CANARIO_INCONCLUSIVO'))
    imprimir_grupo('FORMAT STRINGS', formatos, 8,
                   ('RISCO_FORMAT_STRING','FORMATO_CONSTANTE','INCONCLUSIVO'), resumo_formato)
    print('\n[NOTAS] Interseccao espacial nao comprova corrupcao real. Caminhos nao verificados quanto a viabilidade.')
    print('Sem excesso/sobreposicao nesta regra nao significa funcao segura. Formato nao constante nao prova controle externo.')

def resumo_formato(r, m):
    print('    %s' % r[9])

CSV_LEGADO = ['programa','funcao','endereco','api','offset_stack','objeto_candidato','capacidade','quantidade',
              'classificacao','observacao','analise_registradores','registros_atingidos','observacao_registradores',
              'analise_canario','slot_canario','bytes_canario','observacao_canario','motivos_alerta','tamanhos_candidatos']
CSV_ORDEM = (0,1,2,3,8,5,4,6,7,18,17,10,11,13,14,15,9,12,16)
CSV_META = ['modo','externa','excesso_candidato_min','excesso_candidato_max','excesso_externo_min','excesso_externo_max','can_cfg','can_min','can_max']
CSV_META_NOMES = ['modo_escrita','capacidade_externa','excesso_candidato_min','excesso_candidato_max','excesso_externo_min','excesso_externo_max','cfg_canario','bytes_canario_min','bytes_canario_max']

def escrever_csv(arq, estado):
    w = csv.writer(arq)
    w.writerow(['id_ocorrencia','estado_execucao','tipo_analise'] + [CSV_LEGADO[j] for j in CSV_ORDEM] + CSV_META_NOMES + ['faixas_registradores_json'])
    for i, (r, m) in enumerate(zip(resultados, metadados_resultados)):
        w.writerow([i+1, estado, m['tipo']] + [r[j] for j in CSV_ORDEM] +
                   [m.get(k) for k in CSV_META] + [json.dumps(m.get('reg_faixas', []), sort_keys=True)])

print('=== RISC-V STACK SCANNER V12 - APRESENTACAO DOS RESULTADOS ===')
formato_programa = str(currentProgram.getExecutableFormat())
linguagem_programa = str(currentProgram.getLanguage().getLanguageID())
print('Programa: ' + currentProgram.getName())
print('Formato: ' + formato_programa)
print('Linguagem: ' + linguagem_programa)
print('Perfil de referencia dos testes: ELF / RV64GC / GCC -O0 -g / LP64D')
print('[AVISO] Compilador, flags, ABI e origem dos metadados nao certificados automaticamente.')
if CFA_VALIDO:
    print('[DWARF] CFA estatico 0 na configuracao atual; nao verifica presenca de DWARF nem importacao anterior.')
else:
    print('[DWARF] CFA nao validado; analise de capacidade desabilitada.')
ok, motivo_perfil = perfil_suportado(formato_programa, linguagem_programa)
if not ok:
    print('[ERRO] ' + motivo_perfil)
    estado_execucao = 'REJEITADA'
else:
    estado_execucao = executar_analise()
imprimir_cobertura(estado_execucao)


imprimir_resultados(estado_execucao)
if EXPORTAR_CSV and estado_execucao != 'CONCLUIDA':
    print('[AVISO] CSV nao exportado: execucao %s; resultados parciais no console.' % estado_execucao)
if EXPORTAR_CSV and estado_execucao == 'CONCLUIDA':
    saida = askFile('Salvar CSV dos resultados', 'Save')
    if saida is not None:
        with open(saida.getAbsolutePath(), 'wb') as arq:
            escrever_csv(arq, estado_execucao)
        print('CSV salvo em ' + saida.getAbsolutePath())
print('=== FIM ===')
