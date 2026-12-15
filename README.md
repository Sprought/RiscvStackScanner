# RiscvStackScanner — Análise de Segurança em Binários RISC-V

O **RiscvStackScanner** é um script desenvolvido para o Ghidra 11.3.2 que realiza análise estática de executáveis ELF RISC-V de 64 bits, buscando identificar possíveis vulnerabilidades relacionadas à pilha (*stack*).

A ferramenta investiga operações de escrita em buffers, possíveis excessos de memória e impactos sobre regiões sensíveis da pilha, como registradores salvos e Stack Canaries. A análise utiliza as representações intermediárias fornecidas pelo Ghidra, principalmente o High P-code.

## Como executar o script

### 1. Importar o executável

1. Abra o **Ghidra** e crie ou selecione um projeto.
2. Arraste o executável **ELF RISC-V64** para a janela do projeto.
3. Confirme a importação e aguarde o processamento.
4. Dê um **clique duplo** no executável importado para abri-lo no **CodeBrowser**.
5. Quando o Ghidra solicitar a análise automática (*Auto Analyze*), mantenha as configurações padrão e clique em **Analyze**.
6. Aguarde a conclusão da análise.

### 2. Adicionar o script ao Ghidra

1. No CodeBrowser, acesse **Window → Script Manager**, ou utilize o ícone verde de execução de scripts (*play*) na barra de ferramentas.
2. No Script Manager, abra o gerenciador de diretórios de scripts (*Script Directories*).
3. Adicione a pasta que contém o script.
4. Atualize a lista de scripts, caso necessário.

### 3. Executar a análise

1. Localize o script no Script Manager.
2. Selecione o script e clique em **Run** (ícone verde de execução).
3. Aguarde o processamento do executável.
4. Consulte os resultados na janela **Console** do Ghidra.

Dependendo das opções configuradas no script, os resultados também podem ser exportados em arquivos CSV para análise posterior.

## Configuração do CFA no Ghidra

Durante o desenvolvimento, foi necessário ajustar a referência estática do **Canonical Frame Address (CFA)** utilizada na importação de informações DWARF para os executáveis RISC-V avaliados.

O arquivo de configuração está localizado em:

```text
<ghidraInstallation>\Ghidra\Processors\RISCV\data\languages\riscv64.dwarf
```

### Procedimento de alteração

1. Feche o Ghidra.
2. Localize o arquivo `riscv64.dwarf` no diretório indicado.
3. Abra o arquivo em um editor de texto.
4. Localize a configuração `call_frame_cfa`.
5. Altere o valor estático de **8 para 0**.
6. Salve o arquivo e reinicie o Ghidra.
7. Importe novamente o executável ELF em uma nova análise, para que as informações DWARF sejam processadas com a configuração modificada.

Essa alteração foi utilizada para adequar a recuperação dos offsets de objetos na pilha ao ambiente experimental adotado no projeto.

**Atenção:** o ajuste foi validado para o perfil de compilação utilizado no trabalho e não deve ser considerado uma configuração universal para todos os executáveis RISC-V. Para outras análises, recomenda-se verificar sua necessidade e preservar a configuração original.

## Observações

- O script realiza **análise estática** e não executa o programa investigado.
- A presença de informações de depuração DWARF pode melhorar a recuperação dos tamanhos e das localizações de buffers.
- Os resultados indicam possíveis riscos e não constituem comprovação automática de exploração de vulnerabilidades.
- A ferramenta possui caráter acadêmico e experimental, sendo desenvolvida como parte de um Trabalho de Conclusão de Curso em Engenharia de Computação.
