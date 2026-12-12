import graph.mp.weighted_binomial_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import graph.offdiag.schur.h2
import graph.offdiag.schur.normal.h2_receiver

/-!
# Only circle

This module collects the following parts, each in its own section:

- `ordinary_scalar_envelope`
- `only_circle`: A monochromatic source-only circle is a genuine source H₂ color
-/

/-! ## `ordinary_scalar_envelope` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Scalar
open MPForcedRecurrence

noncomputable def profilePool (S j u : ℕ) : ℕ := 8*S+10*j+212*u
noncomputable def rowPool (S j u : ℕ) : ℕ := 9*S+10*j+212*u
noncomputable def addressBase (S j E : ℕ) : ℝ :=
  ((rowPool S j E+1 : ℕ) : ℝ)^386*((4*rowPool S j E+1 : ℕ) : ℝ)^1544
noncomputable def baseline (S j : ℕ) : ℝ :=
  (1922 : ℝ)^j*(17 : ℝ)^(2*S+3*j)*((profilePool S j 0 : ℕ) : ℝ)^j*
    ((1024*S+512*j+1 : ℕ) : ℝ)^j*(2 : ℝ)^(S+j)
noncomputable def ratio (S j E d : ℕ) : ℝ :=
  (d : ℝ)⁻¹*(17 : ℝ)^53*Real.exp 24*addressBase S j E*(8 : ℝ)^11*2
noncomputable def envelope (S j q u d : ℕ) : ℝ :=
  (d : ℝ)^(-((q : ℤ)+(u : ℤ)))*(1922 : ℝ)^j*
    (17 : ℝ)^(2*S+3*j+53*u)*((profilePool S j u : ℕ) : ℝ)^j*
    ((rowPool S j u+1 : ℕ) : ℝ)^(386*u)*
    ((4*rowPool S j u+1 : ℕ) : ℝ)^(1544*u)*
    ((1024*S+512*j+1 : ℕ) : ℝ)^j*(8 : ℝ)^(11*u)*(2 : ℝ)^(S+j+u)

/-- Uniform in the actual number j of original sources: profile growth
costs a fixed exponential per OWN surplus, rather than an exponential in j*u. -/
theorem profile_pool_power_le_baseline_exp (S j u : ℕ) (hj : 0 < j) :
    ((profilePool S j u : ℕ) : ℝ)^j  ≤ 
      ((profilePool S j 0 : ℕ) : ℝ)^j*(Real.exp 24)^u := by
  let v : ℝ := (profilePool S j 0 : ℕ)
  let x : ℝ := 212*(u : ℝ)/v
  have hv : 0 < v := by dsimp [v,profilePool];positivity
  have hx : 0  ≤  x := by dsimp [x];positivity
  have hp : ((profilePool S j u : ℕ) : ℝ)=v*(1+x) := by
    have he : ((profilePool S j u : ℕ) : ℝ)=v+212*(u : ℝ) := by
      dsimp [v,profilePool]
      push_cast
      ring
    rw [he]
    change v+212*(u : ℝ)=v*(1+212*(u : ℝ)/v)
    field_simp [hv.ne']
  have hc : 212*(j : ℝ)  ≤  24*v := by
    dsimp [v,profilePool]
    push_cast
    nlinarith [(Nat.cast_nonneg S : (0 : ℝ)  ≤  S),(Nat.cast_nonneg j : (0 : ℝ)  ≤  j)]
  have hscale : (j : ℝ)*x  ≤  24*(u : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg u)
    dsimp [x]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hv).mpr
    nlinarith only [hh]
  have he : (1+x)^j  ≤  (Real.exp 24)^u := by
    calc
      _  ≤  (Real.exp x)^j := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1+x by linarith)
        (by simpa only [add_comm] using Real.add_one_le_exp x) j
      _ = Real.exp ((j : ℝ)*x) := (Real.exp_nat_mul x j).symm
      _  ≤  Real.exp (24*(u : ℝ)) := Real.exp_le_exp.mpr hscale
      _ = _ := by rw [show (24 : ℝ)*(u : ℝ)=(u : ℝ)*24 by ring,Real.exp_nat_mul]
  rw [hp,mul_pow]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg hv.le j)

private theorem ordinary82_address_pow_le (S j E u : ℕ) (hu : u  ≤  E) :
    ((rowPool S j u+1 : ℕ) : ℝ)^(386*u)*
      ((4*rowPool S j u+1 : ℕ) : ℝ)^(1544*u)  ≤  (addressBase S j E)^u := by
  have hr : rowPool S j u  ≤  rowPool S j E := by unfold rowPool;omega
  have h1 : ((rowPool S j u+1 : ℕ) : ℝ)  ≤  ((rowPool S j E+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hr 1
  have h4 : ((4*rowPool S j u+1 : ℕ) : ℝ)  ≤  ((4*rowPool S j E+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 4*rowPool S j u+1  ≤  4*rowPool S j E+1 by omega)
  calc
    _  ≤  ((rowPool S j E+1 : ℕ) : ℝ)^(386*u)*
        ((4*rowPool S j E+1 : ℕ) : ℝ)^(1544*u) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) (pow_le_pow_left₀ (by positivity) h4 _)
        (by positivity) (by positivity)
    _ = _ := by unfold addressBase;rw [mul_pow,pow_mul,pow_mul]

/-- Maximal finite addresses occur only to the surplus power u. The
zero-surplus j-profile and bad-record bases remain outside the ratio. -/
theorem envelope_le_baseline_geometric (S j q E u d : ℕ)
    (hj : 0 < j) (hd : 0 < d) (hu : u  ≤  E) :
    envelope S j q u d  ≤  (d : ℝ)^(-(q : ℤ))*baseline S j*(ratio S j E d)^u := by
  have hdR : (d : ℝ)  ≠  0 := by exact_mod_cast hd.ne'
  have hpow : (d : ℝ)^(-(u : ℤ))=((d : ℝ)⁻¹)^u := by
    rw [zpow_neg,zpow_natCast,inv_pow]
  have hdim : (d : ℝ)^(-((q : ℤ)+(u : ℤ)))=
      (d : ℝ)^(-(q : ℤ))*((d : ℝ)⁻¹)^u := by
    rw [show -((q : ℤ)+(u : ℤ))=-(q : ℤ)+-(u : ℤ) by ring,zpow_add₀ hdR,hpow]
  have hp := profile_pool_power_le_baseline_exp S j u hj
  have ha := ordinary82_address_pow_le S j E u hu
  have hprod : ((profilePool S j u : ℕ) : ℝ)^j*
      (((rowPool S j u+1 : ℕ) : ℝ)^(386*u)*
        ((4*rowPool S j u+1 : ℕ) : ℝ)^(1544*u))  ≤ 
      (((profilePool S j 0 : ℕ) : ℝ)^j*(Real.exp 24)^u)*(addressBase S j E)^u :=
    mul_le_mul hp ha (by positivity) (by positivity)
  let c : ℝ := (d : ℝ)^(-(q : ℤ))*((d : ℝ)⁻¹)^u*(1922 : ℝ)^j*
    (17 : ℝ)^(2*S+3*j+53*u)*((1024*S+512*j+1 : ℕ) : ℝ)^j*
      (8 : ℝ)^(11*u)*(2 : ℝ)^(S+j+u)
  have hc : 0  ≤  c := by dsimp [c];positivity
  calc
    _ = c*(((profilePool S j u : ℕ) : ℝ)^j*
        (((rowPool S j u+1 : ℕ) : ℝ)^(386*u)*
          ((4*rowPool S j u+1 : ℕ) : ℝ)^(1544*u))) := by
      unfold envelope
      rw [hdim]
      dsimp only [c]
      ring
    _  ≤  c*((((profilePool S j 0 : ℕ) : ℝ)^j*(Real.exp 24)^u)*(addressBase S j E)^u) :=
      mul_le_mul_of_nonneg_left hprod hc
    _ = _ := by
      dsimp only [c,baseline,ratio]
      rw [pow_add (17 : ℝ) (2*S+3*j) (53*u),pow_mul (17 : ℝ) 53 u,
        pow_mul (8 : ℝ) 11 u,pow_add (2 : ℝ) (S+j) u]
      simp only [mul_pow]
      ring

/-- The complete finite surplus sum has no E+1 multiplicity. Its only
room premise is the explicit fixed-degree address ratio divided by d. -/
theorem finite_envelope_sum_le_two_baseline (S j q E d : ℕ)
    (hj : 0 < j) (hd : 0 < d) (hroom : ratio S j E d  ≤  1/2) :
    (∑u : Fin (E+1),envelope S j q u.val d)  ≤ 
      2*(d : ℝ)^(-(q : ℤ))*baseline S j := by
  have hr : 0  ≤  ratio S j E d := by unfold ratio addressBase;positivity
  have hg : (∑u : Fin (E+1),(ratio S j E d)^u.val)  ≤  2 := by
    rw [Fin.sum_univ_eq_sum_range]
    generalize ratio S j E d = r at hr hroom ⊢
    have h := finite_geometric_mass_le hr (lt_of_le_of_lt hroom (by norm_num)) (Finset.range (E+1))
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1/2)
      (show (1/2 : ℝ)  ≤  1-r by linarith)
    norm_num at hi
    exact h.trans hi
  calc
    _  ≤  ∑u : Fin (E+1),(d : ℝ)^(-(q : ℤ))*baseline S j*(ratio S j E d)^u.val :=
      Finset.sum_le_sum (fun u _=>envelope_le_baseline_geometric S j q E u.val d hj hd
        (Nat.le_of_lt_succ u.isLt))
    _ = (d : ℝ)^(-(q : ℤ))*baseline S j*(∑u : Fin (E+1),(ratio S j E d)^u.val) := by
      rw [Finset.mul_sum]
    _  ≤  (d : ℝ)^(-(q : ℤ))*baseline S j*2 :=
      mul_le_mul_of_nonneg_left hg (by unfold baseline;positivity)
    _ = _ := by ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Scalar

end

/-! ## `only_circle` -/

section

/-! # A monochromatic source-only circle is a genuine source H₂ color

Both original ports of the physical circle lie in one actual generated
row class consisting entirely of old source rows. Physical copy is fixed
by the circle; source sample injection then identifies those old rows.
Original incidence injectivity identifies the factor, and its two ports
force degree two. This excludes every H₁ circle and the output root
without an abstract clean/normal-circle premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I] {d m : ℕ}

noncomputable local instance schurSourceOnlyCircleQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem source_only_monochromatic_circle_is_sourceH2
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (R : Quotient (rowSetoid τ l (fun _=>0) W.val)) (c : Circle τ l)
    (hsource : ∀r : Row τ l,Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=R→
      ∃a : VerticalRootPairGramWick.SourceRows τ,r=.inl a)
    (hmono : ∀z : GlobalSlots (sectorDegree τ l (fun _=>0)),factorCircle τ l z.1=c→
      Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (factorRow τ l z.1)=R) :
    IsSourceH2Circle τ l c:=by
  classical
  let F:={z : GlobalSlots (sectorDegree τ l (fun _=>0)) //factorCircle τ l z.1=c}
  obtain ⟨z,w,hne,_⟩:=(Nat.card_eq_two_iff).mp (physicalCircleFiber_card_two τ l hshape c)
  change F at z w
  obtain ⟨⟨b,q⟩,hzrow⟩:=hsource (factorRow τ l z.val.1) (hmono z.val z.property)
  obtain ⟨⟨b',q'⟩,hwrow⟩:=hsource (factorRow τ l w.val.1) (hmono w.val w.property)
  have hcopy:=congrArg (circleCopy τ l) (z.property.trans w.property.symm)
  rw [circleCopy_factorCircle,circleCopy_factorCircle] at hcopy
  have hzc:=congrArg (rowCopy τ l) hzrow
  have hwc:=congrArg (rowCopy τ l) hwrow
  rw [rowCopy_factorRow] at hzc hwc
  change factorCopy τ l z.val.1=b at hzc
  change factorCopy τ l w.val.1=b' at hwc
  rw [hzc,hwc] at hcopy
  subst b'
  have hzR : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩)=R:=by
    rw [←hzrow]
    exact hmono z.val z.property
  have hwR : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q'⟩)=R:=by
    rw [←hwrow]
    exact hmono w.val w.property
  have hqq : q=q':=sourceRowClass_injective τ l S C A D (fun b=>(0,X b)) W b
    (hzR.trans hwR.symm)
  subst q'
  have hf : z.val.1=w.val.1:=factorRowCircle_injective τ l
    (Prod.ext (hzrow.trans hwrow.symm) (z.property.trans w.property.symm))
  have hzw : z.val≠w.val:=by
    intro he
    exact hne (Subtype.ext he)
  have hge:=two_distinct_slots_same_factor_degree_ge_two τ l (fun _=>0) z.val w.val hzw hf
  have hle:=sectorDegree_le_two_of_proper_source τ l hshape z.val.1
  have htwo : sectorDegree τ l (fun _=>0) z.val.1=2:=by omega
  rcases sectorDegree_two_cases τ l z.val.1 htwo with ⟨b0,q0,c0,hfactor,h2⟩ | ⟨b0,hfactor⟩
  · rw [←z.property,hfactor]
    exact ⟨q0,h2⟩
  · rw [hfactor] at hzrow
    cases hzrow

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
