"""From builder directory: python3 -I effort.py RECEIPT_DIRECTORY..."""
from pathlib import Path
import re
import sys

total = 0.0
print('receipt\twall (GNU time)\tuser seconds\tsystem seconds\tpeak KiB\texit')
for name in sys.argv[1:]:
    d = Path(name)
    data = (d/'time').read_text()
    def field(key):
        m=re.search(r'^\s*'+re.escape(key)+r': (.+)$',data,re.M)
        return m[1] if m else '?'
    wall=field('Elapsed (wall clock) time (h:mm:ss or m:ss)')
    user=field('User time (seconds)')
    system=field('System time (seconds)')
    peak=field('Maximum resident set size (kbytes)')
    code=field('Exit status')
    if user != '?' and system != '?':
        total += float(user)+float(system)
    print(d.name,wall,user,system,peak,code,sep='\t')
print(f'sum of CPU seconds in listed completed receipts\t{total:.2f}')
