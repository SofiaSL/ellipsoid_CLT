"""Exact dyadic certificates for SELECTED represented rank-one instances.

The sampled float64 point coordinates are treated as exact dyadic rationals.
All final acceptance tests use Python integers, with no numerical eigenvalue or
interval-library assumption. This does not turn Monte Carlo probabilities into
theorems about the continuous Gaussian model.

Positive certificate: X0-lambda I is positive definite; ||I-MB||_F < 1/2;
lambda^2 > 8||B||_F^2||Mx0-b||_2^2. Then M has a right inverse of norm at most
2||B||_F, and an exact affine correction leaves X positive definite.

Negative certificate: Z=y0 I+sum_{i>0} y_i(A_i-A_0) is positive definite and
y0<0. Thus no PSD X can satisfy Tr X=d and the contrast equations.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key]="1"
import gzip
import json
import math
import time
from pathlib import Path
from fractions import Fraction
import numpy as np

ROOT=Path(__file__).resolve().parent


class ExactVechCoordinates:
    """Unscaled upper-triangular, column-major coordinates for exact checks.

    Deliberately independent of the numerical oracle and its solver imports.
    Off-diagonal factors of two are applied explicitly in exact_equations.
    """
    def __init__(self, d):
        self.d = d
        self.p = d * (d + 1) // 2
        self.i = np.array([i for j in range(d) for i in range(j + 1)], dtype=int)
        self.j = np.array([j for j in range(d) for i in range(j + 1)], dtype=int)


def dyadic_array(values):
    a=np.asarray(values,dtype=float)
    ratios=[float(x).as_integer_ratio() for x in a.flat]
    powers=[den.bit_length()-1 for _,den in ratios]
    exponent=max(powers,default=0)
    integers=np.array([num << (exponent-power) for (num,_),power in zip(ratios,powers)],dtype=object).reshape(a.shape)
    return integers,exponent


def sum_squares(a):
    return sum(int(x)*int(x) for x in np.asarray(a,dtype=object).flat)


def hex_array(a):
    a=np.asarray(a)
    return {"shape":list(a.shape),"hex":[float(x).hex() for x in a.flat]}


def from_hex_array(a):
    return np.array([float.fromhex(x) for x in a["hex"]]).reshape(a["shape"])


def exact_equations(g):
    m,d=g.shape
    co=ExactVechCoordinates(d)
    gi,ge=dyadic_array(g)
    denominator=1 << (2*ge)
    M=np.empty((m,co.p),dtype=object)
    M[0,:]=[denominator if i==j else 0 for i,j in zip(co.i,co.j)]
    for k,(i,j) in enumerate(zip(co.i,co.j)):
        scale=1 if i==j else 2
        base=gi[0,i]*gi[0,j]
        for row in range(1,m):M[row,k]=scale*(gi[row,i]*gi[row,j]-base)
    b=np.zeros(m,dtype=object);b[0]=d
    return M,2*ge,b,co


def positive_definite_integer(A):
    """Sylvester criterion via exact fraction-free Bareiss elimination."""
    A=np.asarray(A,dtype=object).copy()
    n=A.shape[0]
    if A.shape!=(n,n) or any(A[i,j]!=A[j,i] for i in range(n) for j in range(n)):
        return False,{"reason":"not symmetric"}
    previous=1
    determinant_bits=[]
    for k in range(n):
        pivot=int(A[k,k])
        determinant_bits.append(abs(pivot).bit_length())
        if pivot<=0:return False,{"reason":"nonpositive leading principal minor","index":k+1,"minor":str(pivot)}
        if k==n-1:break
        for i in range(k+1,n):
            for j in range(i,n):
                numerator=pivot*A[i,j]-A[i,k]*A[k,j]
                quotient,remainder=divmod(int(numerator),previous)
                if remainder:
                    raise ArithmeticError("Bareiss exact division failed")
                A[i,j]=quotient;A[j,i]=quotient
        previous=pivot
    return True,{"all_leading_principal_minors_positive":True,"leading_minor_bit_lengths":determinant_bits}


def vech_matrix(integers,co):
    A=np.zeros((co.d,co.d),dtype=object)
    A[co.i,co.j]=integers
    A[co.j,co.i]=integers
    return A


def verify_positive(g,X,B,lam):
    M,me,b,co=exact_equations(g)
    bi,be=dyadic_array(B)
    xi,xe=dyadic_array(X[co.i,co.j])
    li,le=dyadic_array([lam]);li=int(li[0])
    if li<=0:return {"verified":False,"reason":"lambda must be positive"}
    aexp=max(xe,le)
    A=vech_matrix(xi << (aexp-xe),co)
    for j in range(co.d):A[j,j]-=li << (aexp-le)
    pd,pd_info=positive_definite_integer(A)
    if not pd:return {"verified":False,"reason":"X-lambda I not positive definite","pd_info":pd_info}
    # MB has denominator 2**(me+be).
    residual_inverse=-(M@bi)
    for i in range(M.shape[0]):residual_inverse[i,i]+=1 << (me+be)
    ri2=sum_squares(residual_inverse)
    ri_exp=2*(me+be)
    inverse_ok=(4*ri2 < (1 << ri_exp))
    residual_affine=M@xi-(b << (me+xe))
    ra2=sum_squares(residual_affine)
    bn2=sum_squares(bi)
    correction_num=8*bn2*ra2
    correction_exp=2*be+2*(me+xe)
    # Compare correction_num / 2**correction_exp < li**2 / 2**(2*le).
    correction_ok=(correction_num << (2*le)) < ((li*li) << correction_exp)
    return {"verified":bool(inverse_ok and correction_ok),"type":"primal_existence",
            "point_coordinates_interpreted_as_exact_dyadics":True,
            "positive_definiteness":pd_info,"right_inverse_residual_less_than_half":bool(inverse_ok),
            "correction_less_than_lambda":bool(correction_ok),
            "right_inverse_residual_squared_exact":{"numerator":str(ri2),"denominator_power_of_two":ri_exp},
            "correction_bound_squared_exact":{"numerator":str(correction_num),"denominator_power_of_two":correction_exp},
            "lambda_squared_exact":{"numerator":str(li*li),"denominator_power_of_two":2*le},
            "right_inverse_residual_frobenius_approx":math.sqrt(float(Fraction(ri2,1 << ri_exp))),
            "correction_frobenius_bound_approx":math.sqrt(float(Fraction(correction_num,1 << correction_exp))),
            "lambda_approx":float(lam)}


def verify_negative(g,coeff):
    M,me,b,co=exact_equations(g)
    yi,ye=dyadic_array(coeff)
    if int(yi[0])>=0:return {"verified":False,"reason":"trace coefficient is not negative"}
    zv=M.T@yi
    for k,(i,j) in enumerate(zip(co.i,co.j)):
        if i!=j:
            quotient,remainder=divmod(int(zv[k]),2)
            if remainder:raise ArithmeticError("Off-diagonal coefficient should be even")
            zv[k]=quotient
    pd,pd_info=positive_definite_integer(vech_matrix(zv,co))
    return {"verified":bool(pd),"type":"dual_infeasibility",
            "point_coordinates_interpreted_as_exact_dyadics":True,
            "positive_definiteness":pd_info,
            "negative_trace_coefficient_exact":{"numerator":str(int(yi[0])),"denominator_power_of_two":ye},
            "dual_inner_product_on_trace_slice_approx":float(co.d*coeff[0])}


def verify_witness(witness):
    g=from_hex_array(witness["g"])
    if witness["type"]=="primal_existence":
        return verify_positive(g,from_hex_array(witness["X"]),from_hex_array(witness["right_inverse"]),float.fromhex(witness["lambda_hex"]))
    if witness["type"]=="dual_infeasibility":
        return verify_negative(g,from_hex_array(witness["coefficients"]))
    raise ValueError(witness["type"])


def construct(d,m,seed,sign):
    # SDP packages are needed only to propose a new witness. Saved-witness
    # verification above requires NumPy and the standard library alone.
    import scipy.linalg as la
    from margin_oracle import solve_margin, generate_features
    tic=time.perf_counter()
    g=np.random.default_rng(seed).standard_normal((m,d))
    features=generate_features(d,m,"R",seed)
    sol=solve_margin(features,d,backend="clarabel",tol=1e-10,keep_vectors=True)
    M,me,b,co=exact_equations(g)
    mf=np.asarray(M,dtype=float)*math.ldexp(1.,-me)
    if sign>0:
        X=sol["X_primal"]
        B=la.pinv(mf,check_finite=False)
        lam=sol["lower"]/2
        witness={"type":"primal_existence","g":hex_array(g),"X":hex_array(X),
                 "right_inverse":hex_array(B),"lambda_hex":float(lam).hex()}
    else:
        Z=sol["Z_repaired"]
        functional=Z[co.i,co.j]*np.where(co.i==co.j,1.,2.)
        coeff=la.lstsq(mf.T,functional,check_finite=False)[0]
        # Adding -coeff[0]/2 times I gives a strict PSD buffer while retaining
        # a negative trace coefficient. The exact verification decides success.
        coeff[0]/=2
        witness={"type":"dual_infeasibility","g":hex_array(g),"coefficients":hex_array(coeff)}
    result=verify_witness(witness)
    result.update({"d":d,"m":m,"seed":seed,"original_numeric_sign":sign,
                   "original_numeric_margin":sol["tau_solver"],"elapsed_seconds":time.perf_counter()-tic})
    return witness,result


def main():
    selected={}
    with (ROOT/"raw_records.jsonl").open() as stream:
        for line in stream:
            try:r=json.loads(line)
            except json.JSONDecodeError:continue # only completed R records are used
            if r.get("ensemble")!="R" or r["d"] not in (8,16,24,32) or "error" in r:continue
            m=r["fixed_m"]["haar"];a=r["solves"][str(m)]
            sign=a["sign_from_numerical_bounds"]
            if not sign:continue
            key=(r["d"],sign)
            if key not in selected or abs(a["tau_solver"])<abs(selected[key]["margin"]):
                selected[key]={"d":r["d"],"m":m,"seed":r["seed"],"sign":sign,"margin":a["tau_solver"]}
    summaries=[]
    for key,item in sorted(selected.items()):
        witness,result=construct(item["d"],item["m"],item["seed"],item["sign"])
        name=f"exact_witness_d{item['d']}_{'positive' if item['sign']>0 else 'negative'}.json.gz"
        with gzip.open(ROOT/name,"wt") as stream:json.dump(witness,stream,separators=(",",":"))
        result["witness_file"]=name
        summaries.append(result)
        print(json.dumps(result),flush=True)
    (ROOT/"exact_certificate_summary.json").write_text(json.dumps(summaries,indent=2)+"\n")


if __name__=="__main__":main()
