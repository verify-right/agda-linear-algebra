#!/usr/bin/env python3
"""Add modules to docs/THEOREM-INDEX.md under their top-level namespace section,
using the first comment line of each module header. Usage: index-add.py Mod.A Mod.B ..."""
import sys
p = 'docs/THEOREM-INDEX.md'
s = open(p).read()
for m in sys.argv[1:]:
    f = 'src/' + m.replace('.', '/') + '.agda'
    t = ''
    for l in open(f).read().split('\n')[1:25]:
        if l.startswith('--') and l[2:].strip() and not set(l) <= set('-'):
            t = l[2:].strip().replace('|', '\\|'); break
    ns = m.split('.')[0]
    sec = "### %s\n\n| Module | Summary |\n|---|---|\n" % ns
    if sec not in s:
        s += "\n" + sec + "\n"
    i = s.index(sec) + len(sec)
    s = s[:i] + "| `%s` | %s |\n" % (m, t) + s[i:]
open(p, 'w').write(s)
