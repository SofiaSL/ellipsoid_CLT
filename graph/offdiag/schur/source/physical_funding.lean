import graph.offdiag.schur.multi_walk_clean_chart
import graph.horizontal.source

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I]

noncomputable local instance sourceFundingQuotientFintype {V : Type*} [Finite V]
    (r : Setoid V) : Fintype (Quotient r) := Fintype.ofFinite _

/-- Row continuation has coefficient ONE in the exact physical count. -/
theorem sourcePhysicalRows_eq_continuation_add_twice_classes
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2) (P : RawPairing τ l s)
    (hrows : NoSingletonPhysicalRows τ l s P) :
    quotientContinuationCost (rowSetoid τ l s P)+
      2*Nat.card (Quotient (rowSetoid τ l s P))=
        (∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I := by
  have h := quotientContinuationCost_identity (rowSetoid τ l s P)
  have hz := quotientSingletonClasses_eq_empty_of_no_singletons
    (rowSetoid τ l s P) hrows
  rw [hz,Finset.card_empty,add_zero,←Nat.card_eq_fintype_card,schurPhysicalRow_card] at h
  exact h

/-- Parity-safe cancellation of the SQUARED paired completion factor
against the genuine aspect weight. No floor exponent is replaced by an
unsupported half-integer equality. -/
private theorem physicalAspect_cross (S D κ R : ℕ) (h : κ+2*R=S+D) (γ : ℝ) :
    (2 : ℝ)^(S+D)*(γ/2)^(2*R)*γ^κ=
      (2 : ℝ)^κ*γ^(S+D) := by
  calc
    _=(2 : ℝ)^κ*((2 : ℝ)^(2*R)*(γ^(2*R)/(2 : ℝ)^(2*R)))*γ^κ := by
      rw [←h,pow_add,div_pow]
      ring
    _=(2 : ℝ)^κ*(γ^(2*R)*γ^κ) := by
      field_simp
    _=(2 : ℝ)^κ*γ^(S+D) := by
      have hexp : 2*R+κ=S+D := by omega
      rw [←pow_add,hexp]

/-- Every clean physical pair has weight a*gamma. Combining that exact
weight with the actual row class factor leaves only 2^κ and gamma^-κ
as continuation costs, in addition to gamma^S and the finite a correction. -/
theorem sourcePhysicalAspect_funding_exact
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2) (P : RawPairing τ l s)
    (hrows : NoSingletonPhysicalRows τ l s P) (γ a : ℝ) (hγ : γ  ≠  0) (ha : a  ≠  0) :
    (2 : ℝ)^((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I)*
        (γ/2)^(2*Nat.card (Quotient (rowSetoid τ l s P)))/
          ((a*γ)^((∑b : I,l b)+Fintype.card I))=
      (2 : ℝ)^(quotientContinuationCost (rowSetoid τ l s P))*
        γ^(∑b : I,(τ b).squares)/
          (γ^(quotientContinuationCost (rowSetoid τ l s P))*
            a^((∑b : I,l b)+Fintype.card I)) := by
  let S := ∑b : I,(τ b).squares
  let D := (∑b : I,l b)+Fintype.card I
  let κ := quotientContinuationCost (rowSetoid τ l s P)
  let R := Nat.card (Quotient (rowSetoid τ l s P))
  have hrow : κ+2*R=S+D := by
    simpa only [κ,R,S,D,add_assoc] using
      sourcePhysicalRows_eq_continuation_add_twice_classes τ l s P hrows
  simp only [add_assoc]
  change (2 : ℝ)^(S+D)*(γ/2)^(2*R)/(a*γ)^D=
    (2 : ℝ)^κ*γ^S/(γ^κ*a^D)
  rw [div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ha hγ))
    (mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ ha))]
  calc
    _=((2 : ℝ)^(S+D)*(γ/2)^(2*R)*γ^κ)*a^D := by ring
    _=((2 : ℝ)^κ*γ^(S+D))*a^D := by rw [physicalAspect_cross S D κ R hrow γ]
    _=_ := by rw [pow_add,mul_pow];ring

/-- A parity-safe weighted excess bound. The physical factor stays at
its ACTUAL source profile until cancellation. Only genuine continuation
is charged to the excess; no physical source-size exponential survives. -/
theorem sourcePhysicalAspect_funding_le_excess
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2) (P : RawPairing τ l s)
    (hrows : NoSingletonPhysicalRows τ l s P) (u : ℕ)
    (hk : quotientContinuationCost (rowSetoid τ l s P)  ≤  11*u)
    (γ a : ℝ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a) :
    (2 : ℝ)^((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I)*
        (γ/2)^(2*Nat.card (Quotient (rowSetoid τ l s P)))/
          ((a*γ)^((∑b : I,l b)+Fintype.card I))  ≤ 
      (8 : ℝ)^(11*u)/a^((∑b : I,l b)+Fintype.card I) := by
  let S := ∑b : I,(τ b).squares
  let D := (∑b : I,l b)+Fintype.card I
  let κ := quotientContinuationCost (rowSetoid τ l s P)
  have hγ : 0 < γ := by linarith
  have hγone : γ  ≤  1 := by linarith
  have hratio : 2/γ  ≤  (8 : ℝ) := (div_le_iff₀ hγ).mpr (by linarith)
  have hpower : γ^S  ≤  1 := pow_le_one₀ hγ.le hγone
  rw [sourcePhysicalAspect_funding_exact τ l s P hrows γ a hγ.ne' ha.ne']
  change (2 : ℝ)^κ*γ^S/(γ^κ*a^D)  ≤  (8 : ℝ)^(11*u)/a^D
  calc
    _=((2/γ)^κ*γ^S)/a^D := by
      rw [div_pow]
      field_simp [hγ.ne',ha.ne']
    _ ≤ ((8 : ℝ)^κ*1)/a^D := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg ha.le D)
      exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (by norm_num) hγ.le) hratio κ)
        hpower (pow_nonneg hγ.le S) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ)  ≤  8) hk) (pow_nonneg ha.le D)

/-- LITERAL source-response funding: the ordinary G*(XG)^l kernel
has physical exponent sum(l), without the additional held-ROOT shifts.
The output-copy contribution remains in the helpful gamma numerator. -/
theorem sourcePhysicalAspect_source_response_funding_exact
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2) (P : RawPairing τ l s)
    (hrows : NoSingletonPhysicalRows τ l s P) (γ a : ℝ) (hγ : γ  ≠  0) (ha : a  ≠  0) :
    (2 : ℝ)^((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I)*
        (γ/2)^(2*Nat.card (Quotient (rowSetoid τ l s P)))/
          ((a*γ)^(∑b : I,l b))=
      (2 : ℝ)^(quotientContinuationCost (rowSetoid τ l s P))*
        γ^((∑b : I,(τ b).squares)+Fintype.card I)/
          (γ^(quotientContinuationCost (rowSetoid τ l s P))*a^(∑b : I,l b)) := by
  let S := (∑b : I,(τ b).squares)+Fintype.card I
  let D := ∑b : I,l b
  let κ := quotientContinuationCost (rowSetoid τ l s P)
  let R := Nat.card (Quotient (rowSetoid τ l s P))
  have hrow : κ+2*R=S+D := by
    have h := sourcePhysicalRows_eq_continuation_add_twice_classes τ l s P hrows
    dsimp only [κ,R,S,D]
    omega
  have hprofile : (∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I=S+D := by
    dsimp only [S,D]
    omega
  rw [hprofile]
  change (2 : ℝ)^(S+D)*(γ/2)^(2*R)/(a*γ)^D=
    (2 : ℝ)^κ*γ^S/(γ^κ*a^D)
  rw [div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ha hγ))
    (mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ ha))]
  calc
    _=((2 : ℝ)^(S+D)*(γ/2)^(2*R)*γ^κ)*a^D := by ring
    _=((2 : ℝ)^κ*γ^(S+D))*a^D := by rw [physicalAspect_cross S D κ R hrow γ]
    _=_ := by rw [pow_add,mul_pow];ring

/-- The actual ordinary-source physical weight pays only own excess.
There is no artificial extra response mode per output copy. -/
theorem sourcePhysicalAspect_source_response_le_excess
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2) (P : RawPairing τ l s)
    (hrows : NoSingletonPhysicalRows τ l s P) (u : ℕ)
    (hk : quotientContinuationCost (rowSetoid τ l s P)  ≤  11*u)
    (γ a : ℝ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (ha : 0 < a) :
    (2 : ℝ)^((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I)*
        (γ/2)^(2*Nat.card (Quotient (rowSetoid τ l s P)))/
          ((a*γ)^(∑b : I,l b))  ≤ 
      (8 : ℝ)^(11*u)/a^(∑b : I,l b) := by
  let S := (∑b : I,(τ b).squares)+Fintype.card I
  let D := ∑b : I,l b
  let κ := quotientContinuationCost (rowSetoid τ l s P)
  have hγ : 0 < γ := by linarith
  have hγone : γ  ≤  1 := by linarith
  have hratio : 2/γ  ≤  (8 : ℝ) := (div_le_iff₀ hγ).mpr (by linarith)
  have hpower : γ^S  ≤  1 := pow_le_one₀ hγ.le hγone
  rw [sourcePhysicalAspect_source_response_funding_exact τ l s P hrows γ a hγ.ne' ha.ne']
  change (2 : ℝ)^κ*γ^S/(γ^κ*a^D)  ≤  (8 : ℝ)^(11*u)/a^D
  calc
    _=((2/γ)^κ*γ^S)/a^D := by
      rw [div_pow]
      field_simp [hγ.ne',ha.ne']
    _ ≤ ((8 : ℝ)^κ*1)/a^D := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg ha.le D)
      exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (by norm_num) hγ.le) hratio κ)
        hpower (pow_nonneg hγ.le S) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ)  ≤  8) hk) (pow_nonneg ha.le D)

/-- The fixed source allocation pays the genuine two-run-per-square
cost together with 2^5 local choices per original square. This uses the
proved ORIGINAL proper-source vertex budget, without a long-stem budget. -/
theorem sourcePhysical_cleanSquare_funding {K : ℕ}
    (τ : Fin K  →  FramedShape) (hτ : ∀b,ProperHorizontalShape (τ b))
    (Dv : ℕ) (hDv : ∀b,(τ b).toShape.vertexCount  ≤  Dv) :
    (2 : ℝ)^(5*(∑b : Fin K,(τ b).squares))*
      (17 : ℝ)^(2*(∑b : Fin K,(τ b).squares))*(27 : ℝ)^K  ≤  27^(K*Dv) := by
  have hbase : (9248 : ℝ)  ≤  19683 := by norm_num
  calc
    _=(9248 : ℝ)^(∑b : Fin K,(τ b).squares)*(27 : ℝ)^K := by
      rw [pow_mul,pow_mul,←mul_pow]
      norm_num
    _ ≤ (19683 : ℝ)^(∑b : Fin K,(τ b).squares)*(27 : ℝ)^K :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hbase _) (by positivity)
    _ ≤ _ := properHorizontalFamily_exponential_vertex_budget τ hτ Dv hDv

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
