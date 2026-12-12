import sympy as sp, json
out={}
# ---- ZO-C01: radial Stein discrepancy
q,xi=sp.symbols('q xi',positive=True)
v=sp.sqrt(q/(1-q)); c=1+v*xi
lhs=sp.expand(q*c**2-v**2)
good=v**2*(q*(xi**2-1)+2*sp.sqrt(q*(1-q))*xi)
old=q*v**2*(xi**2-1)+2*sp.sqrt(q*(1-q))*xi
out['C01_corrected_identity_exact_at_q=2/(d-2),d=6..40']=bool(all(sp.simplify((lhs-good).subs(q,sp.Rational(2,D-2)))==0 for D in range(6,41)))
out['C01_note']='Exact in xi for each rational q=2/(d-2); symbolic simplify in q fails only because sympy cannot use 0<q<1.'
out['C01_alt_form_exact']=bool(sp.simplify(lhs-(q*v**2*(xi**2-1)+2*q*v*xi))==0)
out['C01_old_display_wrong_at_d=10']=bool(sp.simplify((lhs-old).subs(q,sp.Rational(1,4)))!=0)
# second WP03-L9 formula E[(q c^2-v^2)h(c)] = q^2/(1-q) E[(c^2+c^3)h'] checked on h=c^k with exact moments, several d
d=sp.symbols('d')
def Ec(k,D):
    r=sp.Integer(1)
    for j in range(1,k+1): r*=sp.Rational(D-2,D-2*j)
    return r
ok=True
for D in [12,16,20,30]:
    Q=sp.Rational(2,D-2); V2=Q/(1-Q)
    for k in range(1,4):
        L=Q*Ec(k+2,D)-V2*Ec(k,D); R=Q**2/(1-Q)*k*(Ec(k+1,D)+Ec(k+2,D))
        ok&=(sp.simplify(L-R)==0)
out['WP03_L9_second_formula_exact_h=c^k,k<=3']=bool(ok)
# ---- ZO-C02: d=2 counterexample, exact
k,s=sp.symbols('kappa s',real=True)
def tau_of(sv):
    # X=[[kappa(1+s), kappa(2+s)-1],[., 2-kappa(1+s)]], lambda_min = 1 - sqrt(f)
    f=(k*(1+sv)-1)**2+(k*(2+sv)-1)**2
    ks=sp.solve(sp.diff(f,k),k)[0]; return sp.simplify(1-sp.sqrt(f.subs(k,ks))), sp.simplify(ks)
t0,k0=tau_of(0); t1,k1=tau_of(1)
out['C02_tau(c)']=str(t0); out['C02_kappa(c)']=str(k0); out['C02_tau(c+1)']=str(t1)
restricted=sp.simplify((t0+k0)/(1+k0)); out['C02_old_optimizer_transform']=str(sp.nsimplify(restricted))
out['C02_restricted_strictly_smaller']=bool(sp.N(t1-restricted,30)>0)
out['C02_values_numeric']=[float(t1),float(restricted)]
# repaired formula: sup over ALL old feasible kappa with 1+kappa s>0 of (lambda_min X(kappa)+kappa s)/(1+kappa s)
lam_old=1-sp.sqrt((k-1)**2+(2*k-1)**2)
g=(lam_old+k)/(1+k)
crit=[r for r in sp.solve(sp.diff(g,k),k) if r.is_real and r>-1]
vals=[sp.simplify(g.subs(k,r)) for r in crit]
out['C02_repaired_sup_over_all_feasible']=[str(sp.nsimplify(vv)) for vv in vals]
out['C02_repaired_equals_true']=bool(any(sp.simplify(vv-t1)==0 for vv in vals))
# derivative at zero: d/ds tau(c+s1)|0 vs kappa(1-tau)
ts,ks_=tau_of(s)
der=sp.simplify(sp.diff(ts,s).subs(s,0)); out['C02_derivative_at_0']=str(der); out['C02_kappa(1-tau)']=str(sp.simplify(k0*(1-t0)))
out['C02_derivative_matches']=bool(sp.simplify(der-k0*(1-t0))==0)
# ---- ZO-C06 truncated Gaussian counterexample
z=sp.symbols('z',real=True)
p=sp.exp(-z**2/2); cc=1-z**2; a=z**3-3*z
out['C06_ODE_(cp)_prime_eq_ap']=bool(sp.simplify(sp.diff(cc*p,z)-a*p)==0)
out['C06_a_eq_cprime_minus_c_z']=bool(sp.simplify(a-(sp.diff(cc,z)-cc*z))==0)
out['C06_zero_boundary_flux']=bool((cc*p).subs(z,1)==0 and (cc*p).subs(z,-1)==0)
# weak identity E[psi'(Z)c+psi(Z)a]=0 for a test psi (polynomial), Z truncated Gaussian on (-1,1)
psi=z**3+2*z**2-z+5
w=sp.integrate((sp.diff(psi,z)*cc+psi*a)*p,(z,-1,1)); out['C06_weak_identity_test_integral']=str(sp.simplify(w))
# ---- ZO-C05 d=2 exact: P(chi2_2<1) vs 2 v0(PSD_2); PSD_2 = Lorentz cone of half-angle pi/4 in canonical coords
P0=1-sp.exp(-sp.Rational(1,2)); v0=(1-sp.cos(sp.pi/4))/2
out['C05_d2_P(chi2<1)']=str(P0); out['C05_d2_2v0']=str(sp.simplify(2*v0)); out['C05_d2_differ']=bool(abs(sp.N(P0-2*v0))>1e-3)
json.dump(out,open('exact_zo_results.json','w'),indent=1); print(json.dumps(out,indent=1))
