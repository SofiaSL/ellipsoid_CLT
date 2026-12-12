"""ZO2-WP04: analysis of Experiment B (coupled mixture thresholds), following PROTOCOL_predeclared.txt.
Usage: python3 analyze_B.py OUT.json"""
import json, sys, glob, os
import numpy as np

W = os.path.dirname(os.path.abspath(__file__))
THETAS = np.array([0.0, 1/256, 1/128, 1/64, 1/32, 1/16, 1/8, 3/16, 1/4, 3/8, 1/2, 5/8, 3/4, 7/8, 1.0])
NB = 2000


def load(d):
    f = os.path.join(W, 'runs', f'B_d{d}.jsonl')
    if not os.path.exists(f): return None
    recs = {}
    for l in open(f):
        r = json.loads(l); recs[r['rep']] = r
    n = 0
    while n in recs: n += 1          # contiguous prefix rule
    lo = np.array([[g['N_lower'] for g in recs[i]['grid']] for i in range(n)], dtype=float)
    hi = np.array([[g['N_upper'] for g in recs[i]['grid']] for i in range(n)], dtype=float)
    unr = sum(len(g['unresolved']) for i in range(n) for g in recs[i]['grid'])
    q = sum(g['queries'] for i in range(n) for g in recs[i]['grid'])
    el = np.array([recs[i]['elapsed'] for i in range(n)])
    return lo, hi, n, unr, q, el, recs[0]['mu_d']


def stats(N, mu, d, wts=None):
    """N: n x J thresholds; wts: B x n bootstrap weights (rows sum to n) or None."""
    n, J = N.shape
    D = d * (d + 1) // 2
    ms = np.arange(0, D + 2)
    if wts is None: wts = np.ones((1, n))
    wn = wts / wts.sum(1, keepdims=True)
    EN = wn @ N                                       # B x J
    b = (EN - mu) / d
    db = np.diff(b, axis=1)
    dth = np.diff(THETAS)
    Rbar = d * np.diff(EN, axis=1) / dth / (0.5 * (EN[:, 1:] + EN[:, :-1]) + 1)
    drop = b - b[:, :1]
    minv = drop.min(1)
    Lam = -minv
    # half-drop width by linear interpolation
    w = np.full(len(b), np.nan); Heff = np.full(len(b), np.nan)
    for k in range(len(b)):
        target = 0.5 * minv[k]
        if target >= 0: continue
        j = np.argmax(drop[k] <= target)
        if j == 0: continue
        x0, x1, y0, y1 = THETAS[j - 1], THETAS[j], drop[k, j - 1], drop[k, j]
        w[k] = x0 + (target - y0) * (x1 - x0) / (y1 - y0) if y1 != y0 else x1
        ENw = mu + d * (b[k, 0] + target)
        Heff[k] = d * d * target / (w[k] * (ENw + 1))
    TV = np.abs(db).sum(1)
    # CDF-based quantities
    band = np.abs(ms - mu) <= 3 * d
    I = (N[:, :, None] >= ms[None, None, :]).astype(float)   # n x J x M
    qh = np.einsum('bn,njm->bjm', wn, I)
    Dq = np.diff(qh, axis=1)                                  # B x (J-1) x M
    path_el = np.abs(Dq).sum(2)
    path_band = (np.abs(Dq) * band).sum(2)
    chord = np.abs(qh[:, -1] - qh[:, 0])
    W1 = chord.sum(1); W1_band = (chord * band).sum(1)
    incoh = path_el - np.abs(Dq.sum(2))
    return dict(EN=EN, b=b, db=db, Rbar=Rbar, Lam=Lam, w=w, Heff=Heff, TV=TV,
                path=path_el.sum(1), path_band=path_band.sum(1), path_el=path_el,
                W1=W1, W1_band=W1_band, incoh=incoh.sum(1), incoh_el=incoh)


def noise_floor(N, mu, d):
    n, J = N.shape
    D = d * (d + 1) // 2
    ms = np.arange(0, D + 2)
    I = (N[:, :, None] >= ms[None, None, :]).astype(float)
    Dd = np.diff(I, axis=1)                      # per-rep paired differences
    se = Dd.std(0, ddof=1) / np.sqrt(n)
    path_floor = np.sqrt(2 / np.pi) * se.sum()
    ch = I[:, -1] - I[:, 0]
    w1_floor = np.sqrt(2 / np.pi) * (ch.std(0, ddof=1) / np.sqrt(n)).sum()
    return path_floor, w1_floor


def ci(x):
    x = x[np.isfinite(x)]
    if len(x) == 0: return [None, None]
    return [float(np.quantile(x, 0.025)), float(np.quantile(x, 0.975))]


def analyze(d):
    L = load(d)
    if L is None: return None
    lo, hi, n, unr, q, el, mu = L
    rng = np.random.default_rng(12345)
    wts = rng.multinomial(n, np.ones(n) / n, size=NB).astype(float)
    S = stats(lo, mu, d)
    Sb = stats(lo, mu, d, wts)
    Shi = stats(hi, mu, d)
    pf, wf = noise_floor(lo, mu, d)
    out = dict(d=d, n_reps=n, mu_d=mu, unresolved_queries=unr, total_queries=q,
               mean_rep_seconds=float(el.mean()),
               interval_feasibility_envelope_max_abs_change=dict(
                   b=float(np.max(np.abs(Shi['b'] - S['b']))), W1=float(abs(Shi['W1'][0] - S['W1'][0])),
                   path=float(abs(Shi['path'][0] - S['path'][0]))))
    out['b'] = [dict(theta=float(t), b=float(S['b'][0, j]), ci95=ci(Sb['b'][:, j])) for j, t in enumerate(THETAS)]
    out['Rbar_secant'] = [dict(interval=[float(THETAS[j]), float(THETAS[j + 1])], Rbar=float(S['Rbar'][0, j]),
                               ci95=ci(Sb['Rbar'][:, j]), delta_b=float(S['db'][0, j]), delta_b_ci95=ci(Sb['db'][:, j]))
                          for j in range(len(THETAS) - 1)]
    for k in ['Lam', 'w', 'Heff', 'TV', 'path', 'path_band', 'W1', 'W1_band', 'incoh']:
        val = float(S[k][0]) / (d if k in ('path', 'path_band', 'W1', 'W1_band', 'incoh') else 1)
        bs = Sb[k] / (d if k in ('path', 'path_band', 'W1', 'W1_band', 'incoh') else 1)
        out[k] = dict(value=val, ci95=ci(bs))
    out['noise_floor_over_d'] = dict(path=pf / d, W1=wf / d)
    out['path_element_over_d'] = [float(x) / d for x in S['path_el'][0]]
    out['incoherence_element_over_d'] = [float(x) / d for x in S['incoh_el'][0]]
    out['b1_minus_b0'] = dict(value=float(S['b'][0, -1] - S['b'][0, 0]), ci95=ci(Sb['b'][:, -1] - Sb['b'][:, 0]))
    return out


if __name__ == '__main__':
    res = {}
    for d in [12, 16, 24, 32, 40]:
        a = analyze(d)
        if a: res[str(d)] = a
    # scaling fits (diagnostic): log w vs log d, Lam vs d
    ds = [int(k) for k in res]
    if len(ds) >= 3:
        lw = np.log([res[str(d)]['w']['value'] for d in ds]); ld = np.log(ds)
        res['fit_log_w_vs_log_d_slope'] = float(np.polyfit(ld, lw, 1)[0])
        lH = np.log([abs(res[str(d)]['Heff']['value']) for d in ds])
        res['fit_log_absHeff_vs_log_d_slope'] = float(np.polyfit(ld, lH, 1)[0])
    json.dump(res, open(sys.argv[1], 'w'), indent=1)
    for d in ds:
        r = res[str(d)]
        print(d, r['n_reps'], 'Lam', round(r['Lam']['value'], 3), r['Lam']['ci95'], 'w', r['w']['value'], r['w']['ci95'],
              'Heff', r['Heff']['value'], 'TV', round(r['TV']['value'], 3), r['TV']['ci95'],
              'W1/d', round(r['W1']['value'], 3), r['W1']['ci95'], 'path/d', round(r['path']['value'], 3), r['path']['ci95'],
              'floor', r['noise_floor_over_d'], 'incoh/d', round(r['incoh']['value'], 3), 'b1-b0', r['b1_minus_b0'])
        print('   b:', [round(x['b'], 3) for x in r['b']])
        print('   Rbar:', [round(x['Rbar'], 2) for x in r['Rbar_secant']])
