import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial absorption

This module collects the following parts, each in its own section:

- `copy_support_count`: One actual middle position per copy removes a global q-degree
- `polynomial_absorption`: Polynomial local addresses fit the strict ordinary-tree entropy margin
-/

/-! ## `copy_support_count` -/

section

/-! # One actual middle position per copy removes a global q-degree -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

abbrev CopyHittingSet (n B e : ℕ) :=
  {S : Finset (Fin n × Fin B) // S.card = n+e ∧ ∀ i, ∃ a, (i,a) ∈ S}

noncomputable def chosenPosition {n B e : ℕ} (S : CopyHittingSet n B e) (i : Fin n) : Fin B :=
  Classical.choose (S.property.2 i)

noncomputable def primaryPositions {n B : ℕ} (a : Fin n → Fin B) : Finset (Fin n × Fin B) :=
  Finset.univ.image (fun i => (i,a i))

theorem primaryPositions_card {n B : ℕ} (a : Fin n → Fin B) :
    (primaryPositions a).card = n := by
  classical
  rw [primaryPositions,Finset.card_image_of_injective]
  · exact Fintype.card_fin n
  · intro i j he
    exact congrArg Prod.fst he

theorem primaryPositions_subset {n B e : ℕ} (S : CopyHittingSet n B e) :
    primaryPositions (chosenPosition S) ⊆ S.val := by
  classical
  rintro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Classical.choose_spec (S.property.2 i)

noncomputable def copySupportEncode {n B e : ℕ} (S : CopyHittingSet n B e) :
    (Fin n → Fin B) × (Finset.univ.powersetCard e : Finset (Finset (Fin n × Fin B))) := by
  refine ⟨chosenPosition S,⟨S.val \ primaryPositions (chosenPosition S),?_⟩⟩
  apply Finset.mem_powersetCard.mpr
  refine ⟨Finset.subset_univ _,?_⟩
  rw [Finset.card_sdiff_of_subset (primaryPositions_subset S),S.property.1,primaryPositions_card]
  omega

theorem copySupportEncode_injective {n B e : ℕ} :
    Function.Injective (copySupportEncode (n := n) (B := B) (e := e)) := by
  classical
  intro S T he
  have ha : chosenPosition S = chosenPosition T := congrArg Prod.fst he
  have hx : S.val \ primaryPositions (chosenPosition S) =
      T.val \ primaryPositions (chosenPosition T) :=
    congrArg (fun z : (Fin n → Fin B) ×
      (Finset.univ.powersetCard e : Finset (Finset (Fin n × Fin B))) => z.2.val) he
  apply Subtype.ext
  calc
    _ = primaryPositions (chosenPosition S) ∪ (S.val \ primaryPositions (chosenPosition S)) :=
      (Finset.union_sdiff_of_subset (primaryPositions_subset S)).symm
    _ = primaryPositions (chosenPosition T) ∪ (T.val \ primaryPositions (chosenPosition T)) := by
      rw [hx,ha]
    _ = _ := Finset.union_sdiff_of_subset (primaryPositions_subset T)

/-- One position per copy costs only the local copy length. Only extra
middle positions spend addresses in the global original-factor pool. -/
theorem copyHittingSet_card_le (n B e : ℕ) :
    Nat.card (CopyHittingSet n B e) ≤ B^n*(n*B)^e := by
  classical
  calc
    _ ≤ Nat.card ((Fin n → Fin B) ×
        (Finset.univ.powersetCard e : Finset (Finset (Fin n × Fin B)))) :=
      Nat.card_le_card_of_injective copySupportEncode copySupportEncode_injective
    _ = B^n*(n*B).choose e := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]
    _ ≤ _ := Nat.mul_le_mul_left (B^n) (Nat.choose_le_pow (n*B) e)

end EllipsoidFitting.Graph.OriginalEstimatesProof.MarkedCopyWords

end

/-! ## `polynomial_absorption` -/

section

/-! # Polynomial local addresses fit the strict ordinary-tree entropy margin -/

set_option maxRecDepth 4096
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- A fixed polynomial has a uniform exponential bound with any positive
exponential rate. The constant depends only on the polynomial degree. -/
theorem exists_polynomial_nat_exp_bound (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ((N : ℝ)+1)^M ≤ C*Real.exp (η*N) := by
  let c : ℝ := η/(M+1)
  have hc : 0 < c := div_pos hη (by positivity)
  let C : ℝ := max 1 ((1/c)^M*Real.exp η)
  refine ⟨C,le_max_left _ _,?_⟩
  intro N
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have he : c*((N : ℝ)+1) ≤ Real.exp (c*((N : ℝ)+1)) :=
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
  have hbase : (N : ℝ)+1 ≤ (1/c)*Real.exp (c*((N : ℝ)+1)) := by
    calc
      _ = (c*((N : ℝ)+1))/c := by field_simp [hc.ne']
      _ ≤ Real.exp (c*((N : ℝ)+1))/c := div_le_div_of_nonneg_right he hc.le
      _ = _ := by rw [one_div]; ring
  have hMc : (M : ℝ)*c ≤ η := by
    calc
      _ = c*(M : ℝ) := mul_comm _ _
      _ ≤ c*((M : ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = _ := by dsimp only [c]; exact div_mul_cancel₀ _ (by positivity)
  calc
    _ ≤ ((1/c)*Real.exp (c*((N : ℝ)+1)))^M :=
      pow_le_pow_left₀ (by positivity) hbase M
    _ = (1/c)^M*Real.exp ((M : ℝ)*c*((N : ℝ)+1)) := by
      rw [mul_pow,← Real.exp_nat_mul]
      congr 1
      ring_nf
    _ ≤ (1/c)^M*Real.exp (η*((N : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hMc (by positivity))) (pow_nonneg (by positivity) M)
    _ = ((1/c)^M*Real.exp η)*Real.exp (η*N) := by rw [show η*((N : ℝ)+1)=η+η*N by ring,Real.exp_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- All fixed local vertex-address powers fit the strict difference
between 2^(28Tδ) and 3^(6Dq), for δ at most 1.001q. -/
theorem exists_low_excess_ordinary_entropy_bound (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T D q δ : ℕ, 3*T ≤ D → 1000*δ ≤ 1001*q →
      (2 : ℝ)^(28*T*δ)*((D : ℝ)+1)^(M*δ) ≤
        C^(2*q)*(3 : ℝ)^(6*D*q) := by
  obtain ⟨C,hC,hpoly⟩ := exists_polynomial_nat_exp_bound M (by norm_num : (0 : ℝ) < 1/100)
  refine ⟨C,lt_of_lt_of_le zero_lt_one hC,?_⟩
  intro T D q δ hT hδ
  have hδ2 : δ ≤ 2*q := by omega
  have hδR : (13/2 : ℝ)*δ ≤ (327/50 : ℝ)*q := by
    have hh : (1000 : ℝ)*δ ≤ 1001*q := by exact_mod_cast hδ
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hTreal : (3 : ℝ)*T ≤ D := by exact_mod_cast hT
  have hlog2 : Real.log 2 ≤ (139/200 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog3 : (109/100 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hfirst : (28 : ℝ)*T*Real.log 2+(1/100 : ℝ)*D ≤ (13/2 : ℝ)*D := by
    have hh := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 28*T)
    nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D),(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have htotal : (28 : ℝ)*T*δ*Real.log 2+(1/100 : ℝ)*D*δ ≤ 6*(D : ℝ)*q*Real.log 3 := by
    have h1 := mul_le_mul_of_nonneg_right hfirst (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
    have h2 := mul_le_mul_of_nonneg_left hδR (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    have h3 := mul_le_mul_of_nonneg_left hlog3 (by positivity : (0 : ℝ) ≤ 6*(D : ℝ)*q)
    nlinarith
  have h2pow : (2 : ℝ)^(28*T*δ)=Real.exp ((28 : ℝ)*T*δ*Real.log 2) := by
    calc
      _ = (Real.exp (Real.log 2))^(28*T*δ) := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp (((28*T*δ : ℕ) : ℝ)*Real.log 2) := (Real.exp_nat_mul _ _).symm
      _ = _ := by congr 1; push_cast; ring
  have h3pow : (3 : ℝ)^(6*D*q)=Real.exp (6*(D : ℝ)*q*Real.log 3) := by
    calc
      _ = (Real.exp (Real.log 3))^(6*D*q) := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      _ = Real.exp (((6*D*q : ℕ) : ℝ)*Real.log 3) := (Real.exp_nat_mul _ _).symm
      _ = _ := by congr 1; push_cast; ring

  calc
    _ ≤ (2 : ℝ)^(28*T*δ)*(C*Real.exp ((1/100 : ℝ)*D))^δ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (by positivity) M) (hpoly D) δ
    _ = C^δ*Real.exp ((28 : ℝ)*T*δ*Real.log 2+(1/100 : ℝ)*D*δ) := by
      rw [h2pow,mul_pow,← Real.exp_nat_mul,Real.exp_add]
      ring_nf
    _ ≤ C^(2*q)*Real.exp (6*(D : ℝ)*q*Real.log 3) :=
      mul_le_mul (pow_le_pow_right₀ hC hδ2) (Real.exp_le_exp.mpr htotal)
        (Real.exp_nonneg _) (pow_nonneg (zero_le_one.trans hC) _)
    _ = _ := by rw [h3pow]

/-- Polynomial local arity choices fit the two-per-factor radius; only
extra global middle positions require separate excess-deficit metadata. -/
theorem exists_local_arity_polynomial_bound (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j q δ : ℕ, δ ≤ 2*q →
      ((j : ℝ)+1)^(M*δ) ≤ C^(2*q)*(2 : ℝ)^(j*(2*q)) := by
  obtain ⟨C,hC,hpoly⟩ := exists_polynomial_nat_exp_bound M (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  refine ⟨C,lt_of_lt_of_le zero_lt_one hC,?_⟩
  intro j q δ hδ
  calc
    _ ≤ (C*Real.exp (Real.log 2*j))^δ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (by positivity) M) (hpoly j) δ
    _ = C^δ*((2 : ℝ)^j)^δ := by
      rw [mul_pow,show Real.log 2*(j : ℝ)=(j : ℝ)*Real.log 2 by ring,
        Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ C^(2*q)*((2 : ℝ)^j)^(2*q) :=
      mul_le_mul (pow_le_pow_right₀ hC hδ)
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hδ)
        (pow_nonneg (by positivity) δ) (pow_nonneg (zero_le_one.trans hC) _)
    _ = _ := by rw [pow_mul (2 : ℝ) j (2*q)]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
