# WP00: sigma_min of retained-intercept hybrid row matrices R (rows (Q_i^0,1) or (G_i^0,1)),
# compared with the ROOT_C04 bound sqrt((p-m+1)/(2m)); and the one-row zero path R_i(s)=(s B^0, 1)
# (WP00-L4) plus the two-zero-rows counterexample.
import numpy as np, json, sys
rng = np.random.default_rng(3)
def basis0(d):
    # orthonormal basis of Sym_0 in svec coords, returned as function X -> coords (dimension p-1)
    iu = np.triu_indices(d); w = np.where(iu[0] == iu[1], 1.0, np.sqrt(2.0))
    p = len(iu[0]); I = np.eye(d)[iu]*w; I /= np.linalg.norm(I)
    Pt = np.eye(p) - np.outer(I, I); Bm = np.linalg.svd(Pt)[0][:, :p-1]
    return lambda X: Bm.T @ (X[iu]*w)
out = []
for d in [8, 12, 16, 20]:
    p = d*(d+1)//2; m = p//2; c0 = basis0(d)
    for frac in [0.0, 0.5, 1.0]:
        rows = []
        for i in range(m):
            if rng.random() < frac:
                g = rng.standard_normal(d); Xm = (np.outer(g, g) - np.eye(d))/np.sqrt(2)
            else:
                Z = rng.standard_normal((d, d)); Xm = (Z+Z.T)/2
            rows.append(np.append(c0(Xm), rng.choice([-1, 1])))
        R = np.array(rows)
        sv = np.linalg.svd(R, compute_uv=False)
        # one-row zero path for row 0: scale matrix part by s
        smin_path = []
        for s in np.linspace(0, 1, 11):
            R2 = R.copy(); R2[0, :-1] *= s
            smin_path.append(np.linalg.svd(R2, compute_uv=False)[-1])
        R3 = R.copy(); R3[0, :-1] = 0; R3[1, :-1] = 0
        out.append({"d": d, "m": m, "frac_quadratic": frac, "sigma_min": sv[-1],
                    "ROOT_C04_bound": np.sqrt((p-m+1)/(2*m)), "sqrt(p)-sqrt(m)": np.sqrt(p)-np.sqrt(m),
                    "min_s sigma_min one-row zero path": min(smin_path), "sigma_min at s=0": smin_path[0],
                    "sigma_min two zero rows": np.linalg.svd(R3, compute_uv=False)[-1]})
        print(json.dumps(out[-1]), flush=True)
