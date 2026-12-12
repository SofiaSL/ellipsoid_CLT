"""Small independent checks for the round-2 audit; no research simulations.

Only reviewed class/function AST nodes are loaded from the supplied solver.
The input bundle is never executed. The finite-difference checks diagnose an
orthonormal-coordinate error, not certify any SDP solution or asymptotic law.
"""
import ast
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
ART = ROOT / 'zo2_radial_artifacts'


def load_reviewed_nodes(path, names, env):
    tree = ast.parse(path.read_text())
    nodes = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in names]
    assert {n.name for n in nodes} == set(names)
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(path), 'exec'), env)


env = {'np': np, 'math': math, 'SQ2': np.sqrt(2.0)}
load_reviewed_nodes(ART/'ellcore.py', ['Coords'], env)
load_reviewed_nodes(ART/'endpoint.py', ['congruence_matrix', 'smin_parts'], env)
original = env['smin_parts']
source = ast.get_source_segment((ART/'endpoint.py').read_text(), next(
    n for n in ast.parse((ART/'endpoint.py').read_text()).body
    if isinstance(n, ast.FunctionDef) and n.name == 'smin_parts'))
assert source.count('(cd.svec(Dm))') == 1
fixed_source = source.replace('(cd.svec(Dm))', 'Dm[cd.iu]')
fixed_env = env.copy()
exec(compile(fixed_source, '<reviewed-hessian-fix>', 'exec'), fixed_env)
fixed = fixed_env['smin_parts']

rng = np.random.default_rng(1729)
checks = []
for d, spectrum, rotated in [(2,[0.,1.],False),(4,[-.7,-.1,.4,1.3],True),(4,[.2,.2,.2,.2],True)]:
    cd = env['Coords'](d)
    V = np.linalg.qr(rng.normal(size=(d,d)))[0] if rotated else np.eye(d)
    X = (V*np.array(spectrum))@V.T
    E = rng.normal(size=(d,d)); E = (E+E.T)/2
    if d == 2: E = np.array([[0.,1.],[1.,0.]])/np.sqrt(2.)
    E -= np.trace(E)*np.eye(d)/d
    E /= np.linalg.norm(E)
    x,e = cd.svec(X),cd.svec(E)
    beta,h = 1.,1e-5
    val,g,H,_ = original(cd,x,beta)
    val_fixed,g_fixed,H_fixed,_ = fixed(cd,x,beta)
    gp = fixed(cd,x+h*e,beta)[1]
    gm = fixed(cd,x-h*e,beta)[1]
    fd = (gp-gm)/(2*h)
    err = float(np.linalg.norm(H_fixed@e-fd))
    assert err < 2e-8
    assert val == val_fixed and np.array_equal(g,g_fixed)
    A,A_used = -H_fixed,-H
    lower = float(np.linalg.eigvalsh(A_used-A).min())
    upper = float(np.linalg.eigvalsh(np.sqrt(2)*A-A_used).min())
    assert lower > -1e-11 and upper > -1e-11
    checks.append({'d':d,'rotated':rotated,'spectrum':spectrum,
                   'true_directional_hessian':float(e@H_fixed@e),
                   'finite_difference':float(e@fd),
                   'original_directional_hessian':float(e@H@e),
                   'fixed_gradient_derivative_error':err,
                   'metric_sandwich_lower_min_eigenvalue':lower,
                   'metric_sandwich_upper_min_eigenvalue':upper})

spread = []
for d in [16,64,256,1024]:
    p = np.full(d,(1-d**-.5)/(d-1)); p[0]=d**-.5
    spread.append({'d':d,'d_purity':float(d*(p@p)),
                   'd_operator_norm':float(d*p.max()),
                   'rare_spike_second_moment':float((d-1)**2/d)})

# The proposed resampling identity would incorrectly retain only the diagonal.
squared_sum = np.mean([(2*a*b)**2 for a,b in itertools.product([-1,1],repeat=2)])
assert squared_sum == 4

out = {'hessian_regressions':checks,'spread_counterexamples':spread,
       'resampling_counterexample':{'true_second_moment':float(squared_sum),'diagonal_sum':2},
       'scope':'Deterministic algebra/numerical differentiation only; no full SDP reruns or asymptotic proof.',
       'fixed_smin_parts_source':fixed_source}
(ROOT/'zo2_regression_results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='fixed_smin_parts_source'},indent=2))
