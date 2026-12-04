#!/usr/bin/env python3
"""c_call_render_surface.py SURFACE_DIR OUT_PREFIX  (python3 -I)
Formats the HOL-produced surface files (surface.tsv, <label>.txt) side by side:
OUT_PREFIX.html and OUT_PREFIX.md. All numbers come from surface.tsv (written by HOL);
this script only lays them out and adds sums.  Written by Claude Opus 5.5 (Builder-ARM, twin-djb)."""
import sys, os, html, csv
d, out = sys.argv[1], sys.argv[2]
rows = {r['label']: r for r in csv.DictReader(open(os.path.join(d, 'surface.tsv')), delimiter='\t')}
txt = {k: open(os.path.join(d, k + '.txt')).read().rstrip() for k in rows}
def n(k, f): return int(rows[k][f])
def cs(k): return set(rows[k]['constants'].split())
lines = []
for kind, defn in (('correct', 'def_c_call_arm'), ('safe', 'def_c_call_arm_safe')):
    b, a = 'before_' + kind, 'after_' + kind
    lines.append((kind.upper(), n(b, 'tokens'), n(b, 'distinct_constants'), n(a, 'tokens'), n(a, 'distinct_constants'),
                  n(defn, 'tokens'), n(defn, 'distinct_constants'),
                  n(a, 'tokens') + n(defn, 'tokens'), len(cs(a) | cs(defn))))
hdr = ('statement', 'before tokens', 'before consts', 'after tokens', 'after consts', 'definition tokens',
       'definition consts', 'after + definition tokens', 'after + definition consts (union)')
md = ['# X25519 audit surface, before and after C_CALL_ARM', '',
      'Numbers from `surface.tsv`, written by the HOL session that proved the theorems: tokens = HOL Light lexer tokens',
      'of the printed statement (`lex (explode (string_of_term t))`); constants = distinct HOL constants in the term',
      '(numeral encoding NUMERAL/BIT0/BIT1/_0 excluded; GABS/GEQ and LET/LET_END are how HOL encodes `\\(a,n).` and `let`).',
      '', '| ' + ' | '.join(hdr) + ' |', '|' + '---|' * len(hdr)]
md += ['| ' + ' | '.join(str(x) for x in l) + ' |' for l in lines]
for kind in ('correct', 'safe'):
    md += ['', f'## {kind.upper()}: before', '```', txt['before_' + kind], '```', f'## {kind.upper()}: after', '```',
           txt['after_' + kind], '```']
md += ['', '## Definitions (charged once)', '```', txt['def_c_call_arm'], '```', '```', txt['def_c_call_arm_safe'], '```']
open(out + '.md', 'w').write('\n'.join(md) + '\n')
def col(t): return '<pre>' + html.escape(t) + '</pre>'
h = ['<!doctype html><meta charset="utf-8"><title>X25519 audit surface</title>',
     '<style>body{font-family:sans-serif;max-width:1400px;margin:auto}table{border-collapse:collapse}'
     'td,th{border:1px solid #999;padding:4px 8px;vertical-align:top}pre{font-size:12px;margin:0}</style>',
     '<h1>X25519 (AArch64) theorem: before and after C_CALL_ARM</h1>',
     '<p>Numbers from surface.tsv written by the HOL session (see the .md for definitions of the measures).</p>',
     '<table><tr>' + ''.join('<th>%s</th>' % html.escape(x) for x in hdr) + '</tr>']
h += ['<tr>' + ''.join('<td>%s</td>' % x for x in l) + '</tr>' for l in lines]
h += ['</table>']
for kind in ('correct', 'safe'):
    h += [f'<h2>{kind.upper()}</h2><table><tr><th>before (upstream statement)</th><th>after (C_CALL form)</th></tr>',
          '<tr><td>' + col(txt['before_' + kind]) + '</td><td>' + col(txt['after_' + kind]) + '</td></tr></table>']
h += ['<h2>Definitions (read once per ABI)</h2><table><tr><td>' + col(txt['def_c_call_arm']) + '</td><td>' +
      col(txt['def_c_call_arm_safe']) + '</td></tr></table>']
open(out + '.html', 'w').write('\n'.join(h) + '\n')
print(out + '.md', out + '.html')
