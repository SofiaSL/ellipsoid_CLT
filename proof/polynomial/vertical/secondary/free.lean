import proof.polynomial.vertical.canonical_lift
import proof.polynomial.vertical.secondary.symm
import proof.polynomial.vertical.secondary.polynomial
import proof.vertical.long_single_created

/-!
# Free

This module collects the following parts, each in its own section:

- `later`: The complete positive-depth Jacobi forcing of a family of rooted stems
- `family_bounds`: True positive-depth residuals and tail of the retained rooted derivative
- `free`: Free initial Jacobi forcing of signed framed families
-/

/-! ## `later` -/

section

/-! # The complete positive-depth Jacobi forcing of a family of rooted stems -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion
  JacobiKernel
variable {ι : Type*} [Fintype ι] {d m N : ℕ}

theorem base_polynomial (σ : ι→ BipartiteShape) (w : ι→ℝ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ => baseField σ w v i j) := by
  simp only [baseField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ fun a _ => ((σ a).matrix_isPolyFn i j).smul _

private theorem drop_zero {α A : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid A] (L : Finset α)
    (f g : α→ A) (hz : ∀x∈L,f x=0) (ht : ∀x∉L,f x=g x) : ∑x,f x=∑x∈Finset.univ \ L,g x := by
  rw [←Finset.sum_sdiff (Finset.subset_univ L),Finset.sum_eq_zero hz,add_zero]
  exact Finset.sum_congr rfl fun x hx=>ht x (Finset.mem_sdiff.mp hx).2

private theorem forcing_parts (τ : ι→ FramedShape) (w : ι→ℝ) (v : Fin m→ Fin d→ℝ) (γ : ℝ) (k : ℕ) :
    let φ := fun i=>FramedShape.stem k (τ i)
    let σ := fun i=>(φ i).wrap.toShape
    let S := fun i=>Finset.univ \ wrapLeading (φ i)
    let b := fun i=>w i*wrapTermCoeff (τ i) d m γ k (.inr none)
    let c := fun i=>(2*w i)*wrapTermCoeff (τ i) d m γ k (.inr (some true))
    mpForcing v γ (familyWrap v τ w) k =
      selectedField σ w S v + (baseField σ b v + matrixSymmetricPart (baseField (fun i=>(φ i).toShape) c v)) := by
  intro φ σ S b c
  rw [mpForcing_familyWrap]
  unfold selectedField baseField
  rw [map_sum]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mpForcing_framedWrap_eq,Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_bool]
  have hS : (∑ j,wrapTermCoeff (τ i) d m γ k (.inl j) • (wrapTermShape (τ i) k (.inl j)).matrix v) =
      ∑j∈S i,termCoeff (σ i) d m j.1 j.2 • (termShape (σ i) j.1 j.2).matrix v := by
    apply drop_zero (wrapLeading (φ i))
    · intro x hx
      exact (congrArg (· • (wrapTermShape (τ i) k (.inl x)).matrix v)
        (show wrapTermCoeff (τ i) d m γ k (.inl x)=0 from ite_eq_left hx)).trans (zero_smul ..)
    · intro x hx
      exact congrArg (· • (wrapTermShape (τ i) k (.inl x)).matrix v)
        (show wrapTermCoeff (τ i) d m γ k (.inl x)=termCoeff (σ i) d m x.1 x.2 from ite_eq_right hx)
  rw [hS]
  simp only [smul_add]
  apply congrArg₂ (·+·) rfl
  change w i • (wrapTermCoeff (τ i) d m γ k (.inr none) • (σ i).matrix v) +
      (w i • (wrapTermCoeff (τ i) d m γ k (.inr (some true)) • (φ i).toShape.matrix v) +
       w i • (wrapTermCoeff (τ i) d m γ k (.inr (some true)) • (φ i).toShape.transpose.matrix v)) = _
  rw [matrix_transpose,map_smul]
  change _ = _ + c i • ((1/2:ℝ) • ((φ i).toShape.matrix v + ((φ i).toShape.matrix v)ᵀ))
  dsimp only [b,c]
  module

theorem integral_later_forcing_unoriented (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (k : ℕ)
    (ha : ∀i, GeometricWord.Admissible (τ i).toShape) (hi : ∀i u a,(τ i).toShape.index u a≤6)
    (hγ : 1/4≤γ) (hg : γ≤1) (hd : 1≤ d) (hN : 1≤ N) (hm : m≤ d^2)
    (hcal : (m:ℝ)=γ/2*(d:ℝ)^2) (hlarge : 300*(N:ℝ)≤ d)
    (hs : ∀i,(FramedShape.stem (k+1) (τ i)).toShape.squares+1≤ N)
    (hc : ∀i,(FramedShape.stem (k+1) (τ i)).toShape.circles+2≤ N) :
    let Z := baseField (d:=d) (m:=m) (fun i=>(τ i).toShape) (fun i=>|w i|)
    let F := fun v : Fin m→ Fin d→ℝ => mpForcing v γ (familyWrap v τ w) k
    (∫v,frobInner (F v) (F v) ∂gaussianSample d m) ≤
      (2*(64^2*256*10^4*(N:ℝ)^6/(d:ℝ))+4*(13*(N:ℝ)/(d:ℝ))^2+4*(8*(N:ℝ)/(d:ℝ))^2)*
        (∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) := by
  intro Z F
  let φ := fun i=>FramedShape.stem k (τ i)
  let σ := fun i=>(φ i).wrap.toShape
  let S := fun i=>Finset.univ \ wrapLeading (φ i)
  let b := fun i=>w i*wrapTermCoeff (τ i) d m γ k (.inr none)
  let c := fun i=>(2*w i)*wrapTermCoeff (τ i) d m γ k (.inr (some true))
  let X := selectedField (d:=d) (m:=m) σ w S
  let Y := baseField (d:=d) (m:=m) σ b
  let W₀ := baseField (d:=d) (m:=m) (fun i=>(φ i).toShape) c
  let W := fun v=>matrixSymmetricPart (W₀ v)
  let μ := gaussianSample d m
  let E := fun (A : (Fin m→ Fin d→ℝ)→ Mat d)=>∫v,frobInner (A v) (A v) ∂μ
  have he v : F v=X v+(Y v+W v) := forcing_parts τ w v γ k
  have hM := integral_selected_le σ w S 10 hd hN hm (by decide)
    (fun i u a => by have H := FramedShape.index_stem_le (k+1) (τ i) (hi i) u a
                     change (FramedShape.stem (k+1) (τ i)).toShape.index u a+4≤10;omega)
    (fun i=>FramedShape.admissible_stem (k+1) (ha i)) hs hc
    (fun i π b hp hv _ => secondary_budget (σ i) (FramedShape.admissible_stem (k+1) (ha i))
      ((φ i).wrap.boundary_distinct) π b hv (fun h=> (Finset.mem_sdiff.mp hp).2
        ((isLeading_wrap_iff (φ i) (FramedShape.admissible_stem (k+1) (ha i)) π b hv).mp h)))
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hcal' : γ=2*(m:ℝ)/(d:ℝ)^2 := by field_simp;linarith only [hcal]
  have hstem (s : ℕ) :
      E (baseField (fun i=>(FramedShape.stem s (τ i)).toShape) (fun i=>|w i|)) ≤ E Z := by
    have h := Canonical.integral_stem_base τ (fun i=>|w i|) hd hcal' s
    simp only [abs_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith only [hγ] : 0≤γ) hg)
      (integral_nonneg (fun _=>frobInner_self_nonneg _))).trans_eq (one_mul _))
  have hN' : 1≤(N:ℝ) := by exact_mod_cast hN
  have hsc i : ((φ i).squares+1:ℕ)≤ N ∧ ((φ i).interior+4:ℕ)≤ N := by
    have H := hs i
    have G := hc i
    change (φ i).squares+1+1≤ N at H
    change (φ i).interior+2+2+2≤ N at G
    omega
  have hb i : |b i|≤(13*(N:ℝ)/(d:ℝ))*|w i| := by
    rw [show |b i|=_ from abs_mul ..,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact abs_wrap_coeff_one_sub_le hcal hγ hN' (by exact_mod_cast (show (φ i).interior+4≤2*N by have h:=hsc i;omega))
      (by exact_mod_cast (hsc i).1) hlarge
  have hw i : |c i|≤(8*(N:ℝ)/(d:ℝ))*|w i| := by
    dsimp only [c]
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h : |wrapTermCoeff (τ i) d m γ k (.inr (some true))|≤4*(N:ℝ)/d :=
      abs_wrap_coeff_two_sub_le hcal hγ hg hN' (by exact_mod_cast (show (φ i).interior+2≤2*N by have h:=hsc i;omega))
        (by exact_mod_cast (show (φ i).squares≤ N by have h:=hsc i;omega)) hlarge
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  have hY := (base_integral_domination (d:=d) (m:=m) σ w b _ hb).trans
    (mul_le_mul_of_nonneg_left (hstem (k+1)) (sq_nonneg _))
  have hW₀ := (base_integral_domination (d:=d) (m:=m) (fun i=>(φ i).toShape) w c _ hw).trans
    (mul_le_mul_of_nonneg_left (hstem k) (sq_nonneg _))
  have hX := hM.trans (mul_le_mul_of_nonneg_left (hstem (k+1)) (by positivity))
  have hXp (i j : Fin d) : IsPolyFn (fun v=>X v i j) := by
    simp only [X,selectedField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun a _ => (IsPolyFn.sum _ (fun u _ => ((termShape (σ a) u.1 u.2).matrix_isPolyFn i j).smul _)).smul _
  have hYp := base_polynomial (m:=m) (d:=d) σ b
  have hW₀p := base_polynomial (m:=m) (d:=d) (fun i=>(φ i).toShape) c
  have hWp := symmetricPart_poly W₀ hW₀p
  have hW := (symmetricPart_integral_le W₀ hW₀p).trans hW₀
  have hYZ := integral_frob_add Y W hYp hWp
  simp_rw [he]
  apply (integral_frob_add X (fun v=>Y v+W v) hXp (fun i j=>(hYp i j).add (hWp i j))).trans
  change (2*E X+2*E (fun v=>Y v+W v))≤_ * E Z
  change E (fun v=>Y v+W v)≤2*E Y+2*E W at hYZ
  change E X≤_*E Z at hX
  change E Y≤_*E Z at hY
  change E W≤_*E Z at hW
  linarith only [hYZ,hX,hY,hW]

theorem integral_later_forcing (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (k : ℕ)
    (ha : ∀i, GeometricWord.Admissible (τ i).toShape) (hi : ∀i u a,(τ i).toShape.index u a≤6)
    (_hsymm : ∀i (v : Fin m→ Fin d→ℝ),((τ i).toShape.matrix v).IsSymm)
    (hγ : 1/4≤γ) (hg : γ≤1) (hd : 1≤ d) (hN : 1≤ N) (hm : m≤ d^2)
    (hcal : (m:ℝ)=γ/2*(d:ℝ)^2) (hlarge : 300*(N:ℝ)≤ d)
    (hs : ∀i,(FramedShape.stem (k+1) (τ i)).toShape.squares+1≤ N)
    (hc : ∀i,(FramedShape.stem (k+1) (τ i)).toShape.circles+2≤ N) :
    let Z := baseField (d:=d) (m:=m) (fun i=>(τ i).toShape) (fun i=>|w i|)
    let F := fun v : Fin m→ Fin d→ℝ => mpForcing v γ (familyWrap v τ w) k
    (∫v,frobInner (F v) (F v) ∂gaussianSample d m) ≤
      (2*(64^2*256*10^4*(N:ℝ)^6/(d:ℝ))+4*(13*(N:ℝ)/(d:ℝ))^2+4*(8*(N:ℝ)/(d:ℝ))^2)*
        (∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) :=
  integral_later_forcing_unoriented τ w γ k ha hi hγ hg hd hN hm hcal hlarge hs hc

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end

/-! ## `family_bounds` -/

section

/-! # True positive-depth residuals and tail of the retained rooted derivative -/
open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion
  JacobiKernel HorizontalMPEvolution InitialRootedWick.SourcePins Quantitative
variable {d m : ℕ}

noncomputable def leadFunctional (g : FramedShape→ Mat d) (m : ℕ) : FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => ∑p : RscLeadRoot τ.toShape,
    termCoeff τ.toShape d m (rscLeadPattern _ p).1 (rscLeadPattern _ p).2 • g (rscLeadShape τ.toShape p).toFramed)

theorem leadFunctional_eq (H : FramedCombination) (g : FramedShape→ Mat d) :
    leadFunctional g m H=∑i : RscLeadIndex H,rscLeadCoefficient H d m i • g (rscLeadFrame H i) := by
  rw [Fintype.sum_sigma]
  simp only [leadFunctional,Finsupp.linearCombination_apply,Finsupp.sum]
  rw [←Finset.sum_coe_sort H.support]
  simp only [Finset.smul_sum,smul_smul,rscLeadCoefficient,rscLeadFrame]

theorem leadFunctional_poly (H : FramedCombination) (g : (Fin m→ Fin d→ℝ)→ FramedShape→ Mat d)
    (h : ∀τ i j,IsPolyFn (fun v=>g v τ i j)) (i j : Fin d) : IsPolyFn (fun v=>leadFunctional (g v) m H i j) := by
  simp only [leadFunctional_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun _ _=>(h _ i j).smul _)

noncomputable def laterLinear (v : Fin m→ Fin d→ℝ) (γ : ℝ) (k : ℕ) := leadFunctional
  (fun τ=>mpForcing v γ (framedWrap v τ) k) m

theorem later_linear (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (γ : ℝ) (k : ℕ) :
    mpForcing v γ (rscLeadSequence H v) k=laterLinear v γ k H := by
  rw [rscLeadSequence,mpForcing_familyWrap,laterLinear,leadFunctional_eq]

theorem later_integrable (H : FramedCombination) (γ : ℝ) (k : ℕ) :
    Integrable (fun v : Fin m→ Fin d→ℝ => frobInner (laterLinear v γ k H) (laterLinear v γ k H)) (gaussianSample d m) := by
  apply integrable_frob
  apply leadFunctional_poly
  intro τ i j
  simp only [mpForcing_framedWrap_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun x _ => ((wrapTermShape τ k x).matrix_isPolyFn i j).smul _)

noncomputable def stemLinear (v : Fin m→ Fin d→ℝ) (s : ℕ) :=
  leadFunctional (fun τ=>(FramedShape.stem s τ).toShape.matrix v) m

theorem stem_linear (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (s : ℕ) :
    rscLeadSequence H v (s+1)=stemLinear v (s+1) H := by
  rw [stemLinear,leadFunctional_eq]
  rfl

theorem stem_integrable (H : FramedCombination) (s : ℕ) :
    Integrable (fun v : Fin m→ Fin d→ℝ => frobInner (stemLinear v s H) (stemLinear v s H)) (gaussianSample d m) := by
  apply integrable_frob
  exact leadFunctional_poly H _ (fun τ i j=>(FramedShape.stem s τ).toShape.matrix_isPolyFn i j)

theorem frame_root_symm (H : FramedCombination) (i : RscLeadIndex H) (v : Fin m→ Fin d→ℝ) :
    ((rscLeadFrame H i).toShape.matrix v).IsSymm := by
  obtain ⟨hL,hR,hu⟩ := rscLeadFrame_root_boundary H i
  apply matrix_isSymm_of_index_left_eq
  intro z
  by_cases he : z=rscLeadRoot H i
  · rw [he,hL,hR]
  · rw [(hu z he).1,(hu z he).2]

theorem polynomial_later_energy {D S N : ℕ} {B γ U : ℝ} (hd : 1≤ d) (hm : m≤ d^2)
    (hγ : 1/4≤γ) (hu : γ≤1) (hcal : (m:ℝ)=γ/2*(d:ℝ)^2) (hlarge : 300*(N:ℝ)≤ d)
    (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (f : DerivationTree→₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (k : ℕ) (hN : 3*(D*S)+2*k+10≤ N) (hU : 0≤ U)
    (hraw : ∀j,2≤ j → j≤ D →
      (∑a : Fin 4→ Fin 5,∑x : InitialRootedWick.SourcePins.Raw f j d m,rawTerm a x) ≤ U) :
    let H := properHorizontalPolynomial b D f
    let L := 2*(64^2*256*10^4*(N:ℝ)^6/(d:ℝ))+4*(13*(N:ℝ)/(d:ℝ))^2+4*(8*(N:ℝ)/(d:ℝ))^2
    (∫v,frobInner (laterLinear v γ k H) (laterLinear v γ k H) ∂gaussianSample d m) ≤
      (D+1:ℝ)^2*B^2*(L*(1+(d:ℝ)*U)) := by
  apply polynomial_frob_energy (fun v=>laterLinear v γ k) b hb f (by positivity) (fun _=>later_integrable _ _ _)
  intro j hj hD
  let H := properHorizontalChain f j
  have hp : ∀τ∈H.support,ProperHorizontalShape τ := horizontalSpace_support (properHorizontalChain_mem_horizontalSpace f j hf hj)
  have hv (i : RscLeadIndex H) : (rscLeadFrame H i).toShape.vertexCount+2*k+6≤ N := by
    have h₁ := (rscLeadFrame_metadata H hp i).2.2.2
    have h₂ := properHorizontalChain_support_vertexCount f S hs j (by omega) i.1.val i.1.property
    have h₃ := Nat.mul_le_mul_right S hD
    omega
  have h₁ (i : RscLeadIndex H) : (FramedShape.stem (k+1) (rscLeadFrame H i)).toShape.squares+1≤ N := by
    have h := hv i
    change (rscLeadFrame H i).squares+((rscLeadFrame H i).interior+2)+2*k+6≤ N at h
    change (FramedShape.stem (k+1) _).squares+1≤ N
    rw [FramedShape.stem_squares]
    omega
  have h₂ (i : RscLeadIndex H) : (FramedShape.stem (k+1) (rscLeadFrame H i)).toShape.circles+2≤ N := by
    have h := hv i
    change (rscLeadFrame H i).squares+((rscLeadFrame H i).interior+2)+2*k+6≤ N at h
    change (FramedShape.stem (k+1) _).interior+2+2≤ N
    rw [FramedShape.stem_interior]
    omega
  simp_rw [←later_linear]
  exact (integral_later_forcing (rscLeadFrame H) (rscLeadCoefficient H d m) γ k
    (fun i=>(rscLeadFrame_metadata H hp i).1) (fun i=>(rscLeadFrame_metadata H hp i).2.2.1)
    (frame_root_symm H) hγ hu hd (by omega) hm hcal hlarge h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (absolute_frob_of_budget hj hf (hraw j hj hD)) (by positivity))

theorem polynomial_stem_energy {D : ℕ} {B γ U : ℝ} (hd : 1≤ d) (hcal : γ=2*(m:ℝ)/(d:ℝ)^2)
    (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (f : DerivationTree→₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (s : ℕ) (hU : 0≤ U) (hraw : ∀j,2≤ j → j≤ D →
      (∑a : Fin 4→ Fin 5,∑x : InitialRootedWick.SourcePins.Raw f j d m,rawTerm a x) ≤ U) :
    let H := properHorizontalPolynomial b D f
    (∫v,frobInner (stemLinear v s H) (stemLinear v s H) ∂gaussianSample d m) ≤
      (D+1:ℝ)^2*B^2*(γ^s*(1+(d:ℝ)*U)) := by
  have hγ : 0≤γ := by rw [hcal];positivity
  apply polynomial_frob_energy (fun v=>stemLinear v s) b hb f (by positivity) (fun _=>stem_integrable _ _)
  intro j hj hD
  let H := properHorizontalChain f j
  simp only [stemLinear,leadFunctional_eq]
  exact (Canonical.integral_stem_base (rscLeadFrame H) (rscLeadCoefficient H d m) hd hcal s).trans
    (mul_le_mul_of_nonneg_left (absolute_frob_of_budget hj hf (hraw j hj hD)) (pow_nonneg hγ _))

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end

/-! ## `free` -/

section

/-! # Free initial Jacobi forcing of signed framed families -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion
  JacobiKernel

variable {ι : Type*} [Fintype ι] {d m N : ℕ}

private theorem free_forcing_parts (τ : ι→ FramedShape) (w : ι→ℝ) (v : Fin m→ Fin d→ℝ) (γ : ℝ) :
    let σ := fun i=>(τ i).toShape
    let S := fun i=>Finset.univ \ framedLeading (τ i)
    let b := fun i=>(2*w i)*freeTermCoeff (τ i) d m γ (.inr true)
    seedForcing v γ (familyWrap v τ w) =
      selectedField σ w S v + matrixSymmetricPart (baseField σ b v) := by
  intro σ S b
  rw [seedForcing_familyWrap]
  unfold selectedField baseField
  rw [map_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [seedForcing_framedWrap_eq,Fintype.sum_sum_type,Fintype.sum_bool]
  have hS : (∑j,freeTermCoeff (τ i) d m γ (.inl j) • (freeTermShape (τ i) (.inl j)).matrix v) =
      ∑j∈S i,termCoeff (σ i) d m j.1 j.2 • (termShape (σ i) j.1 j.2).matrix v := by
    rw [←Finset.sum_sdiff (Finset.subset_univ (framedLeading (τ i)))]
    have hz : ∑j∈framedLeading (τ i),freeTermCoeff (τ i) d m γ (.inl j) •
        (freeTermShape (τ i) (.inl j)).matrix v = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [freeTermCoeff,ite_eq_left hj,zero_smul]
    rw [hz,add_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [freeTermCoeff,ite_eq_right (Finset.mem_sdiff.mp hj).2];rfl
  rw [hS,smul_add]
  apply congrArg₂ (·+·) rfl
  rw [map_smul]
  change w i • (_ • (σ i).matrix v + _ • (σ i).transpose.matrix v) =
    (2*w i*freeTermCoeff (τ i) d m γ (.inr true)) • ((1/2:ℝ) • ((σ i).matrix v + ((σ i).matrix v)ᵀ))
  rw [matrix_transpose]
  simp only [freeTermCoeff]
  module

theorem integral_free_forcing (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ)
    (ha : ∀i,GeometricWord.Admissible (τ i).toShape)
    (hf : ∀i,CreatedFree (τ i).toShape) (hi : ∀i u a,(τ i).toShape.index u a≤6)
    (hd : 1≤ d) (hN : 1≤ N) (hm : m≤ d^2) (hcal : (m:ℝ)=γ/2*(d:ℝ)^2)
    (hs : ∀i,(τ i).toShape.squares+1≤ N) (hc : ∀i,(τ i).toShape.circles+2≤ N) :
    let Z := baseField (d:=d) (m:=m) (fun i=>(τ i).toShape) (fun i=>|w i|)
    let F := fun v : Fin m→ Fin d→ℝ => seedForcing v γ (familyWrap v τ w)
    (∫v,frobInner (F v) (F v) ∂gaussianSample d m) ≤
      (2*(64^2*256*10^4*(N:ℝ)^6/(d:ℝ))+2*(2*(N:ℝ)/(d:ℝ)^2)^2)*
        (∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) := by
  intro Z F
  let σ := fun i=>(τ i).toShape
  let S := fun i=>Finset.univ \ framedLeading (τ i)
  let b := fun i=>(2*w i)*freeTermCoeff (τ i) d m γ (.inr true)
  let X := selectedField (d:=d) (m:=m) σ w S
  let Y := baseField (d:=d) (m:=m) σ b
  have he v : F v=X v+matrixSymmetricPart (Y v) := free_forcing_parts τ w v γ
  have hM := integral_selected_le σ w S 10 hd hN hm (by decide)
    (fun i u a=>by have h:=hi i u a;change (τ i).toShape.index u a+4≤10;omega) ha hs hc
    (fun i π b hp hv _ => secondary_budget (σ i) (ha i) ((τ i).boundary_distinct) π b hv
      (fun h=>(Finset.mem_sdiff.mp hp).2 ((isLeading_framed_iff (τ i) (ha i) (hf i) π b hv).mp h)))
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hw (i) : |b i|≤(2*(N:ℝ)/(d:ℝ)^2)*|w i| := by
    have hs' : (τ i).squares≤ N := by have h:=hs i;change (τ i).squares+1≤ N at h;omega
    have hmn : m-(τ i).squares+min m (τ i).squares=m := by omega
    have hh : ((m-(τ i).squares:ℕ):ℝ)+((min m (τ i).squares:ℕ):ℝ)=m := by exact_mod_cast hmn
    have hb : freeTermCoeff (τ i) d m γ (.inr true) = -((min m (τ i).squares:ℕ):ℝ)/(d:ℝ)^2 := by
      change _ / _ - _ = _
      field_simp
      linarith only [hh,hcal]
    simp only [b,hb,abs_mul,abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (min m (τ i).squares)),
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity : (0:ℝ)<(d:ℝ)^2)]
    have hk : ((min m (τ i).squares : ℕ):ℝ) ≤ N := by exact_mod_cast ((Nat.min_le_right _ _).trans hs')
    calc
      _ ≤ 2*|w i| *((N:ℝ)/(d:ℝ)^2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have hXp (i j : Fin d) : IsPolyFn (fun v=>X v i j) := by
    simp only [X,selectedField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun a _ => (IsPolyFn.sum _ (fun u _ => ((termShape (σ a) u.1 u.2).matrix_isPolyFn i j).smul _)).smul _
  have hYp := base_polynomial (d:=d) (m:=m) σ b
  have hY := (symmetricPart_integral_le Y hYp).trans (base_integral_domination σ w b _ hw)
  simp_rw [he]
  apply (integral_frob_add X (fun v=>matrixSymmetricPart (Y v)) hXp (symmetricPart_poly Y hYp)).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left hY (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end
