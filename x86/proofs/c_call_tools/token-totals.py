from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
def number(pattern):return int(re.search(pattern,s,re.M)[1])
def cost(name):return number(r'^definition tokens '+name+r' (\d+)$')
cost1=cost("X86_CALL_AT")+cost("C_CALL_X86_AT")+cost("C_CALL_X86")
cost2=cost1+cost("C_CALL_WIN64_AT")+cost("C_CALL_WIN64")
safe=cost("X86_CALL_TRACE")+sum(cost(n) for n in ('C_CALL_X86_SAFE_AT','C_CALL_X86_SAFE','C_CALL_WIN64_SAFE_AT','C_CALL_WIN64_SAFE'))
orig,compact=map(int,re.search(r'^byte theorem tokens CURVE25519_X25519_BYTE_SUBROUTINE_CORRECT (\d+) (\d+)$',s,re.M).groups())
print('original',orig,'restated',compact,'saving',orig-compact)
print('one ABI correctness',cost1,'both ABIs correctness',cost2,'increment for both SAFE forms',safe)
print('net first SysV',cost1+compact-orig,'break-even one ABI',(cost1+orig-compact-1)//(orig-compact),'both ABIs',(cost2+orig-compact-1)//(orig-compact))
