#!/usr/bin/env python3
"""Machine-readable frame cumulant table (general symmetric tests, L-normalization).
kappa(L_{i1}(A1),...,L_{ik}(Ak)), L_i(A)=<u_i u_i^T - I/d, A>, u_i=sqrt(m/d)U_i,
indexed by the sample partition of the slots and by trace invariants (cyclic words
up to rotation/reversal). Values are exact rational functions of m and d."""
import sys, json, sympy as sp
sys.path.insert(0, '.')
import weingarten_frame as W
m = W.m; d = sp.Symbol('d', positive=True)
patterns = {
 2: {'{12}': (0, 0), '{1}{2}': (0, 1)},
 3: {'{123}': (0, 0, 0), '{12}{3}': (0, 0, 1), '{1}{2}{3}': (0, 1, 2)},
 4: {'{1234}': (0, 0, 0, 0), '{123}{4}': (0, 0, 0, 1), '{12}{34}': (0, 0, 1, 1),
     '{12}{3}{4}': (0, 0, 1, 2), '{1}{2}{3}{4}': (0, 1, 2, 3)},
}
names = 'ABCD'
table = {'convention': __doc__, 'slots': 'slot s carries test matrix ' + ','.join(f'{names[s]} (slot {s+1})' for s in range(4)),
         'validity': 'Exact for m>=4 (Weingarten); patterns with b distinct samples require m>=b.', 'entries': {}}
for k, pats in patterns.items():
    for pname, cols in pats.items():
        pol = W.cumulant(tuple(names[:k]), cols)
        table['entries'][f'order{k} {pname}'] = {('*'.join('Tr(' + ''.join(w) + ')' for w in kk) if kk else '1'):
                                                 str(sp.factor(v*(m/d)**k)) for kk, v in sorted(pol.items())}
json.dump(table, open('frame_tensor_table.json', 'w'), indent=1)
print(len(table['entries']), 'patterns written')
