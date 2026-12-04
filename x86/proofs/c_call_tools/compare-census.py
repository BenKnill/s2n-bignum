import csv, sys
from pathlib import Path
here, scout = map(Path, sys.argv[1:])
with (here / 'statements.tsv').open() as inf:
    own={(r[0],r[1],r[2]) for r in csv.reader(inf,delimiter='\t')}
with (scout / 'census.tsv').open() as inf:
    independent={(r['file'],r['line'],r['name']) for r in csv.DictReader(inf,delimiter='\t') if r['arch']=='x86'}
with (scout / 'nonliteral.tsv').open() as inf:
    independent.update((r[0],r[1],r[2]) for r in csv.reader(inf,delimiter='\t') if r[0].startswith('x86/'))
print('ours',len(own),'independent',len(independent),'only ours',len(own-independent),'only scout',len(independent-own))
assert own==independent
