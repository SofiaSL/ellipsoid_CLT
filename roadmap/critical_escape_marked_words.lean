import roadmap.critical_profile_escape_cutoff

/-! # Long trees in every copy of the signed escape remainder

The difference between the original and cost-truncated collision at each
positive location is the signed sum of the original words containing a
tree above the cutoff. Its fourth trace keeps precisely the Wick summands
with such a tree in each of the four copies. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments VerticalTailVariance ShortCollision

/-- A word contains at least one discarded tree. -/
def HasLongTree {j : ℕ} (T : ℕ) (w : Fin j → DerivationTree) : Prop :=
  ∃ i, T < (w i).cost

private def shortWordEquiv (T : ℕ) (f : DerivationTree →₀ ℝ) (j : ℕ) :
    (Fin j → (shortInput T f).support) ≃
      {w : Fin j → f.support // ∀ i, (w i).val.cost ≤ T} where
  toFun w := ⟨fun i => ⟨(w i).val,(Finset.mem_filter.mp (w i).property).1⟩,
    fun i => (Finset.mem_filter.mp (w i).property).2⟩
  invFun w := fun i => ⟨(w.val i).val, Finset.mem_filter.mpr ⟨(w.val i).property,w.property i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem short_word_sum {j : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ)
    {A : Type*} [AddCommMonoid A] (F : (Fin j → DerivationTree) → A) :
    (∑ w : Fin j → (shortInput T f).support, F (fun i => (w i).val)) =
    ∑ w : Fin j → f.support, if ∀ i, (w i).val.cost ≤ T then F (fun i => (w i).val) else 0 := by
  let P := fun w : Fin j → f.support => ∀ i, (w i).val.cost ≤ T
  calc
    _ = ∑ w : {w // P w}, F (fun i => (w.val i).val) := by
      apply Fintype.sum_equiv (shortWordEquiv T f j)
      intro w; rfl
    _ = _ := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter P) (p:=P) (by simp) (fun w => F (fun i => (w i).val))).symm

private noncomputable def treeSector {n d m : ℕ} (w : Fin (n+2) → DerivationTree)
    (b : Bool) (v : Fin m → Fin d → ℝ) : Mat d :=
  headCollisionSectorMatrix (Cactus.encode (w 0)) (fun j => Cactus.encode (w j.succ)) b v

private noncomputable def longAmplitude {j : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ)
    (w : Fin j → f.support) : ℝ :=
  if HasLongTree T (fun i => (w i).val) then ∏ i, f (w i).val else 0

/-- Exact signed expansion of either random sector of the truncation error. -/
theorem sector_remainder_eq_long_words {n d m : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ)
    (b : Bool) (v : Fin m → Fin d → ℝ) :
    randomCollisionLevel f n b v - randomCollisionLevel (shortInput T f) n b v =
    ∑ w : Fin (n+2) → f.support,
      (if HasLongTree T (fun i => (w i).val) then ∏ i, f (w i).val else 0) •
        headCollisionSectorMatrix (Cactus.encode (w 0).val) (fun j => Cactus.encode (w j.succ).val) b v := by
  let F := fun w : Fin (n+2) → DerivationTree => (∏ i, f (w i)) • treeSector w b v
  have hshort : randomCollisionLevel (shortInput T f) n b v =
      ∑ w : Fin (n+2) → (shortInput T f).support, F (fun i => (w i).val) := by
    rw [randomCollisionLevel_eq_supported_words]
    apply Finset.sum_congr rfl
    intro w _
    have hcoef (i) : shortInput T f (w i).val = f (w i).val := by
      simp only [shortInput,Finsupp.filter_apply,ite_eq_left (Finset.mem_filter.mp (w i).property).2]
    simp only [F,treeSector,hcoef]
  rw [hshort,short_word_sum,randomCollisionLevel_eq_supported_words,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ∀ i, (w i).val.cost ≤ T
  · have hn : ¬HasLongTree T (fun i => (w i).val) := fun ⟨i,hi⟩ => (h i).not_gt hi
    simp [h,hn,F,treeSector]
  · have hp : HasLongTree T (fun i => (w i).val) := by simpa [HasLongTree] using h
    simp [h,hp]

/-- Each oriented copy of the trace word contains its own discarded tree. -/
def EveryCopyLong {c j : ℕ} (T : ℕ) (flip : Fin c → Bool)
    (w : Fin (c*j) → DerivationTree) : Prop :=
  ∀ i, HasLongTree T (unflattenOriented flip w i)

private theorem sector_trace_long_words {c n d m : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ)
    (C flip : Fin c → Bool) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin c => orientedMatrix
      (randomCollisionLevel f n (C i) v - randomCollisionLevel (shortInput T f) n (C i) v)
        (flip i))).prod.trace ∂gaussianSample d m) =
    ∑ w : Fin (c*(n+2)) → f.support,
      if EveryCopyLong T flip (fun i => (w i).val) then (∏ i,f (w i).val) *
        (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin c => orientedMatrix
          (headCollisionSectorMatrix (Cactus.encode (recoveredSource (fun a => (w a).val) flip i))
            (fun a => Cactus.encode (recoveredTail (fun a => (w a).val) flip i a)) (C i) v)
            (flip i))).prod.trace ∂gaussianSample d m) else 0 := by
  let A := fun (w : Fin c → Fin (n+2) → f.support) (v : Fin m → Fin d → ℝ) =>
    (List.ofFn (fun i : Fin c => orientedMatrix (treeSector (fun j => (w i j).val) (C i) v) (flip i))).prod.trace
  have hpoint (v : Fin m → Fin d → ℝ) :
      (List.ofFn (fun i : Fin c => orientedMatrix
        (randomCollisionLevel f n (C i) v-randomCollisionLevel (shortInput T f) n (C i) v) (flip i))).prod.trace =
      ∑ w : Fin c → Fin (n+2) → f.support, (∏ i,longAmplitude T f (w i))*A w v := by
    simp_rw [sector_remainder_eq_long_words,orientedMatrix_sum,orientedMatrix_smul]
    rw [matrixProduct_sum,Matrix.trace_sum]
    simp only [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]
    rfl
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · apply Fintype.sum_equiv (orientedWordEquiv flip)
    intro w
    let z := flattenOriented flip w
    have hrec (i : Fin c) (j : Fin (n+2)) :
        unflattenOriented flip (fun a => (z a).val) i j=(w i j).val := by
      change (flattenOriented flip w (finProdFinEquiv (i,if flip i then j.rev else j))).val=_
      rw [flattenOriented_place]
      cases h : flip i <;> simp
    have hlong : EveryCopyLong T flip (fun i => (z i).val) ↔
        ∀ i, HasLongTree T (fun j => (w i j).val) := by
      simp only [EveryCopyLong,HasLongTree,hrec]
    change _ = if EveryCopyLong T flip (fun i => (z i).val) then _ else _
    rw [integral_const_mul,hlong]
    simp only [longAmplitude,Fintype.prod_ite_zero]
    split_ifs
    · change _ = (∏ a, f (flattenOriented flip w a).val)*_
      rw [prod_flattenOriented flip w (fun t => f t.val)]
      congr 1
      change _ = ∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun i : Fin c => orientedMatrix
          (headCollisionSectorMatrix (Cactus.encode (recoveredSource (fun a => (z a).val) flip i))
            (fun a => Cactus.encode (recoveredTail (fun a => (z a).val) flip i a)) (C i) v)
            (flip i))).prod.trace ∂gaussianSample d m
      simp only [A,treeSector,recoveredSource,recoveredTail,hrec]
    · rw [zero_mul]
  · intro w _
    exact ((matrixProduct_trace_isPolyFn _
      (native_oriented_sector_isPolyFn (fun i j => (w i j).val) C flip)).integrable).const_mul _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private theorem sector_remainder_wick {n d m : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ) (C : Fin 4 → Bool) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin 4 => orientedMatrix
      (randomCollisionLevel f n (C i) v - randomCollisionLevel (shortInput T f) n (C i) v)
        (alternatingFlip 2 i))).prod.trace ∂gaussianSample d m) =
    ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if EveryCopyLong T (alternatingFlip 2) X.trees then collisionFourthTerm d m C X else 0 := by
  rw [sector_trace_long_words,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : EveryCopyLong T (alternatingFlip 2) (fun i => (w i).val)
  · simp only [hw,ite_true]
    rw [integral_trace_recovered_mixed_sectors _ _ _ (by omega),Fintype.sum_sigma,
      Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [collisionFourthTerm]
    by_cases hp : recoveredPatternSector (fun i => (w i).val) C (alternatingFlip 2) p
    · rw [ite_eq_left hp,partiallyCenteredOverlapWeight_eq_actual_surviving_wicks,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro W _
      simp only [SupportedOriginalWickInput.trees,SupportedOriginalWickInput.pattern,SupportedOriginalWickInput.witness]
      split_ifs <;> simp_all
    · simp [hp,SupportedOriginalWickInput.pattern]
  · simp [hw]

private theorem difference_poly {d m : ℕ} {u v : (Fin m → Fin d → ℝ) → ℝ}
    (hu : IsPolyFn u) (hv : IsPolyFn v) : IsPolyFn (fun x => u x - v x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hu.add (hv.smul (-1))

/-- The fourth moment of the actual signed difference, with exactly one native
Wick sum. Each of its four words must contain at least one tree of cost above
`T`. Words with several such trees still occur with their original multiplicity. -/
theorem remainder_fourth_eq_marked_wick_sum {d m : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ) (n : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      let A := randomCollisionPart f (n+1) v - randomCollisionPart (shortInput T f) (n+1) v
      ((A*A.transpose)^2).trace ∂gaussianSample d m) =
    ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if EveryCopyLong T (alternatingFlip 2) X.trees then collisionFourthTerm d m C X else 0 := by
  let flip := alternatingFlip 2
  let R := fun (v : Fin m → Fin d → ℝ) => randomCollisionPart f (n+1) v -
    randomCollisionPart (shortInput T f) (n+1) v
  let B := fun b (v : Fin m → Fin d → ℝ) => randomCollisionLevel f n b v -
    randomCollisionLevel (shortInput T f) n b v
  have he (v : Fin m → Fin d → ℝ) : ((R v*(R v).transpose)^2).trace =
      ∑ C : Fin 4 → Bool, (List.ofFn (fun i => orientedMatrix (B (C i) v) (flip i))).prod.trace := by
    rw [←product_alternatingMatrix]
    have hadd (i : Fin 4) : orientedMatrix (R v) (flip i) =
        ∑ b : Bool, orientedMatrix (B b v) (flip i) := by
      rw [←orientedMatrix_sum]
      congr 1
      simp [R,B,randomCollisionLevel,randomCollisionPart]
      abel
    change (List.ofFn (fun i : Fin 4 => orientedMatrix (R v) (flip i))).prod.trace = _
    simp_rw [hadd]
    rw [matrixProduct_sum,Matrix.trace_sum]
  change (∫ v, ((R v*(R v).transpose)^2).trace ∂gaussianSample d m) = _
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun C _ => sector_remainder_wick T f C
  · intro C _
    apply (matrixProduct_trace_isPolyFn _ (fun i j k => ?_)).integrable
    cases flip i <;> simp only [orientedMatrix,Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_apply,B,
      Matrix.sub_apply] <;> exact difference_poly (randomCollisionLevel_isPolyFn _ _ _ _) (randomCollisionLevel_isPolyFn _ _ _ _)

/-- Signed fourth-trace mass of the words retained by the remainder. -/
noncomputable def markedWickFourth (d m T n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if EveryCopyLong T (alternatingFlip 2) X.trees then collisionFourthTerm d m C X else 0

private theorem weighted_fourth {ι : Type*} (I : Finset ι) (x b : ι → ℝ)
    (hb : ∀ i ∈ I, 0 < b i) :
    (∑ i ∈ I,x i)^4 ≤ (∑ i ∈ I,b i)^3 * ∑ i ∈ I, (x i)^4/(b i)^3 := by
  let y := fun i => (x i)^2 / b i
  let z := fun i => (x i)^4 / (b i)^3
  have hb' i hi := (hb i hi).le
  have hsq := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I hb'
    (fun i hi => show 0 ≤ y i from div_nonneg (sq_nonneg _) (hb' i hi))
    (fun i hi => show (x i)^2 ≤ b i * y i by dsimp [y]; field_simp [(hb i hi).ne']; rfl)
  have hsq' := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I hb'
    (fun i hi => show 0 ≤ z i from div_nonneg (by positivity) (pow_nonneg (hb' i hi) _))
    (fun i hi => show (y i)^2 ≤ b i * z i by dsimp [y,z]; field_simp [(hb i hi).ne']; ring_nf; rfl)
  calc
    (∑ i ∈ I,x i)^4 = ((∑ i ∈ I,x i)^2)^2 := by ring
    _ ≤ ((∑ i ∈ I,b i)*(∑ i ∈ I,y i))^2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hsq' (sq_nonneg _)).trans_eq (by dsimp [z]; ring)

/-- A weighted fourth-moment argument on one sample. Each nonnegative
observable may have a different fourth-root budget and an integrable
majorant for its fourth power. -/
theorem gaussian_fourth_budget_failure {d m : ℕ} (I : Finset ℕ)
    (X Z : ℕ → (Fin m → Fin d → ℝ) → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (b : ℕ → ℝ)
    (hb : ∀ s ∈ I, 0 < b s) (hX : ∀ s ∈ I, ∀ v, 0 ≤ X s v)
    (hXZ : ∀ s ∈ I, ∀ v, (X s v)^4 ≤ Z s v)
    (hi : ∀ s ∈ I, Integrable (Z s) (gaussianSample d m))
    (hD : ∀ s ∈ I, (∫ v, Z s v ∂gaussianSample d m) ≤ (b s)^4) :
    gaussianSample d m {v | ¬(∑ s ∈ I, X s v) ≤ ρ} ≤
      ENNReal.ofReal (((∑ s ∈ I, b s)/ρ)^4) := by
  let μ := gaussianSample d m
  let B := ∑ s ∈ I,b s
  let Y := fun v => B^3 * ∑ s ∈ I, Z s v / (b s)^3
  have hB : 0 ≤ B := Finset.sum_nonneg fun s hs => (hb s hs).le
  have hpoint (v) : (∑ s ∈ I, X s v)^4 ≤ Y v :=
    (weighted_fourth I (fun s => X s v) b hb).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s hs => div_le_div_of_nonneg_right
        (hXZ s hs v) (pow_nonneg (hb s hs).le _)) (pow_nonneg hB _))
  have hInt : Integrable Y μ := (integrable_finsetSum I fun s hs => (hi s hs).div_const _).const_mul _
  have hE : (∫ v,Y v ∂μ) ≤ B^4 := by
    dsimp only [Y]
    rw [integral_const_mul,integral_finsetSum I (fun s hs => (hi s hs).div_const _)]
    rw [show B^4 = B^3*B by ring]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB 3)
    apply Finset.sum_le_sum
    intro s hs
    rw [integral_div]
    apply (div_le_iff₀ (pow_pos (hb s hs) _)).mpr
    exact (hD s hs).trans_eq (by ring)
  apply (measure_mono (t:={v | ρ^4 ≤ Y v}) ?_).trans
  · have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun v => (pow_nonneg (Finset.sum_nonneg fun s hs => hX s hs v) 4).trans (hpoint v)) hInt (ρ^4)
    rw [←ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    exact ((le_div_iff₀' (pow_pos hρ 4)).mpr (hmarkov.trans hE)).trans_eq (div_pow B ρ 4).symm
  · intro v hv
    exact (pow_le_pow_left₀ hρ.le (le_of_lt (lt_of_not_ge hv)) 4).trans (hpoint v)

/-- A summable family of fourth-root budgets controls the norm sum of
matrix-valued functions of a common Gaussian sample. -/
theorem gaussian_trace_escape_failure {d m : ℕ} (J : ℕ)
    (X : ℕ → (Fin m → Fin d → ℝ) → Mat d) {ρ : ℝ} (hρ : 0 < ρ) (b : ℕ → ℝ)
    (hb : ∀ s ∈ Finset.Ico 2 J, 0 < b s)
    (hi : ∀ s ∈ Finset.Ico 2 J, Integrable (fun v => ((X s v*(X s v).transpose)^2).trace) (gaussianSample d m))
    (hD : ∀ s ∈ Finset.Ico 2 J, (∫ v, ((X s v*(X s v).transpose)^2).trace ∂gaussianSample d m) ≤ (b s)^4) :
    gaussianSample d m {v | ¬(∑ s ∈ Finset.Ico 2 J, ‖X s v‖) ≤ ρ} ≤
      ENNReal.ofReal (((∑ s ∈ Finset.Ico 2 J,b s)/ρ)^4) := by
  apply gaussian_fourth_budget_failure _ (fun s v => ‖X s v‖)
    (fun s v => ((X s v*(X s v).transpose)^2).trace) hρ b hb
    (fun _ _ _ => norm_nonneg _) _ hi hD
  exact fun s _ v => norm_four_mul_le_trace_mul_transpose (X s v) (q:=1) (by decide)

/-- Finite-sample failure probability with a separate fourth-root budget at
each location. All levels are evaluated on the same sample. -/
theorem marked_escape_failure {d m : ℕ} (J T : ℕ) (f : DerivationTree →₀ ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (b : ℕ → ℝ)
    (hb : ∀ s ∈ Finset.Ico 2 J, 0 < b s)
    (hmark : ∀ s ∈ Finset.Ico 2 J, markedWickFourth d m T (s-1) f ≤ (b s)^4) :
    gaussianSample d m {v | ¬(∑ s ∈ Finset.Ico 2 J,
      ‖randomCollisionPart f s v-randomCollisionPart (shortInput T f) s v‖) ≤ ρ} ≤
      ENNReal.ofReal (((∑ s ∈ Finset.Ico 2 J,b s)/ρ)^4) := by
  let I := Finset.Ico 2 J
  let X := fun s (v : Fin m → Fin d → ℝ) => randomCollisionPart f s v-randomCollisionPart (shortInput T f) s v
  let Z := fun s v => ((X s v*(X s v).transpose)^2).trace
  have hpoly (s) (hs : s ∈ I) (i j : Fin d) : IsPolyFn (fun v => X s v i j) := by
    have hpos := (Finset.mem_Ico.mp hs).1
    have hR (g : DerivationTree →₀ ℝ) : IsPolyFn (fun v : Fin m → Fin d → ℝ => randomCollisionPart g s v i j) := by
      have h₁ := randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=s-1) g false i j
      have h₂ := randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=s-1) g true i j
      simpa only [randomCollisionPart,Matrix.add_apply,randomCollisionLevel,Bool.false_eq_true,
        ite_false,ite_true,show s-1+1=s by omega] using h₁.add h₂
    exact difference_poly (hR _) (hR _)
  have hi (s) (hs : s ∈ I) : Integrable (Z s) (gaussianSample d m) := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (hpoly s hs i k).mul (hpoly s hs j k)
  have hD s (hs : s∈I) : (∫ v, Z s v ∂gaussianSample d m) ≤ (b s)^4 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by have := (Finset.mem_Ico.mp hs).1; omega)
    simpa only [Nat.add_sub_cancel,markedWickFourth,←remainder_fourth_eq_marked_wick_sum] using hmark (n+1) hs
  exact gaussian_trace_escape_failure J X hρ b hb hi hD

/-- A vanishing sum of fourth-root bounds for the explicitly marked Wick
terms suffices for the full signed random escape test on both witnesses. -/
theorem calibrated_escape_of_marked_moments {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1) (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 2 (levels ε d), 0 < b d s ∧
      markedWickFourth d (m d) ⌊(d:ℝ)^α⌋₊ (s-1) (retainedWith ε c (witness hε hu).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d => ∑ s ∈ Finset.Ico 2 (levels ε d),b d s) atTop (𝓝 0)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/8) := by
  apply calibrated_escape_of_polynomial_remainder hε hu fam hα hpow
  apply Quantitative.polynomialWitness.feedback_good_of_rate (r:=fun d => ENNReal.ofReal (((∑ s ∈ Finset.Ico 2 (levels ε d),b d s)/(1/16:ℝ))^4))
  · simpa using ENNReal.tendsto_ofReal ((hlim.div_const (1/16)).pow 4)
  filter_upwards [hb] with d h
  exact marked_escape_failure _ _ _ (by norm_num) (b d) (fun s hs => (h s hs).1) (fun s hs => (h s hs).2)

/-- Before physical label factors are introduced, the squared coefficient mass
of long words is the difference of the two powers of single-tree masses. -/
theorem long_word_mass (γ : ℝ) (T j : ℕ) (f : DerivationTree →₀ ℝ) :
    (∑ w : Fin j → f.support,
      if HasLongTree T (fun i => (w i).val) then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) =
    (orderedMass γ f)^j - (orderedMass γ (shortInput T f))^j := by
  let q := fun t : DerivationTree => γ^t.cost*(f t)^2
  have hfull : (orderedMass γ f)^j = ∑ w : Fin j → f.support, ∏ i,q (w i).val := by
    change (∑ t ∈ f.support,q t)^j = _
    rw [←Finset.sum_coe_sort f.support q,Fintype.sum_pow]
  have hshort : (orderedMass γ (shortInput T f))^j = ∑ w : Fin j → (shortInput T f).support, ∏ i,q (w i).val := by
    have hmass : orderedMass γ (shortInput T f) = ∑ t : (shortInput T f).support,q t.val := by
      rw [Finset.sum_coe_sort,orderedMass_shortInput]
      rfl
    rw [hmass,Fintype.sum_pow]
  rw [hfull,hshort,short_word_sum T f (fun w => ∏ i, q (w i)),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ∀ i, (w i).val.cost ≤ T
  · have hn : ¬HasLongTree T (fun i => (w i).val) := fun ⟨i,hi⟩ => (h i).not_gt hi
    simp [h,hn]
  · have hl : HasLongTree T (fun i => (w i).val) := by simpa [HasLongTree] using h
    simp [h,hl,q]

/-- Marking at least one letter costs one factor of the discarded coefficient
mass per word, times at most the number of possible positions. -/
theorem long_word_mass_le_discarded {γ : ℝ} (hγ : 0 ≤ γ) (T j : ℕ) (f : DerivationTree →₀ ℝ)
    (hv : orderedMass γ f ≤ 1) :
    (∑ w : Fin j → f.support,
      if HasLongTree T (fun i => (w i).val) then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤
      (j:ℝ)*(orderedMass γ f-orderedMass γ (shortInput T f)) := by
  let a := orderedMass γ f
  let b := orderedMass γ (shortInput T f)
  have hnn (t : DerivationTree) : 0 ≤ γ^t.cost*(f t)^2 := mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have hab : b ≤ a := by
    dsimp only [b,a]
    rw [orderedMass_shortInput]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ => hnn t
  have hbn : 0 ≤ b := by
    dsimp only [b]
    rw [orderedMass_shortInput]
    exact Finset.sum_nonneg fun t _ => hnn t
  have ha := hbn.trans hab
  have hb := abs_pow_sub_pow_le a b j
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hbn hab j)),
    abs_of_nonneg (sub_nonneg.mpr hab),abs_of_nonneg ha,abs_of_nonneg hbn,max_eq_left hab] at hb
  rw [long_word_mass]
  have h := mul_le_mul_of_nonneg_left (pow_le_one₀ ha hv (n:=j-1))
    (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg j))
  exact (hb.trans (h.trans_eq (mul_one _))).trans_eq (mul_comm ..)

/-- Exact total squared coefficient mass on the marked support of the Wick
expansion, before multiplying in the contractions of the physical labels. -/
theorem marked_copy_mass {c j : ℕ} (T : ℕ) (flip : Fin c → Bool) (γ : ℝ) (f : DerivationTree →₀ ℝ) :
    (∑ w : Fin (c*j) → f.support,
      if EveryCopyLong T flip (fun i => (w i).val) then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) =
      ((orderedMass γ f)^j-(orderedMass γ (shortInput T f))^j)^c := by
  let q := fun t : f.support => γ^t.val.cost*(f t.val)^2
  rw [← long_word_mass γ T j f,Fintype.sum_pow]
  symm
  apply Fintype.sum_equiv (orientedWordEquiv flip)
  intro w
  change (∏ a, if HasLongTree T (fun i => (w a i).val) then ∏ i, q (w a i) else 0) =
    if EveryCopyLong T flip (fun i => (flattenOriented flip w i).val) then ∏ i, q (flattenOriented flip w i) else 0
  have hrec (i : Fin c) (k : Fin j) : unflattenOriented flip (fun a => (flattenOriented flip w a).val) i k = (w i k).val := by
    change (flattenOriented flip w (finProdFinEquiv (i,if flip i then k.rev else k))).val=_
    rw [flattenOriented_place]
    cases flip i <;> simp
  rw [Fintype.prod_ite_zero,prod_flattenOriented flip w q]
  simp only [EveryCopyLong,HasLongTree,hrec]
  split_ifs with h
  · exact ite_eq_left h
  · exact ite_eq_right h

/-- In the four-copy remainder the single-word loss occurs independently
four times in the coefficient sum. This bound leaves the actual Wick label
factors to be estimated on the marked support. -/
theorem marked_four_copy_mass_le_discarded {j : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (T : ℕ) (f : DerivationTree →₀ ℝ)
    (hv : orderedMass γ f ≤ 1) :
    (∑ w : Fin (4*j) → f.support,
      if EveryCopyLong T (alternatingFlip 2) (fun i => (w i).val)
      then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤
      ((j:ℝ)*(orderedMass γ f-orderedMass γ (shortInput T f)))^4 := by
  rw [marked_copy_mass,←long_word_mass γ T j f]
  apply pow_le_pow_left₀ _ (long_word_mass_le_discarded hγ T j f hv)
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact Finset.prod_nonneg fun i _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  · exact le_rfl

/-- A bounded second tree-cost moment yields an explicit inverse-square
cutoff gain in each of the four words. -/
theorem marked_four_copy_mass_le {j : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (T : ℕ) (f : DerivationTree →₀ ℝ)
    (hv : orderedMass γ f ≤ 1) :
    (∑ w : Fin (4*j) → f.support,
      if EveryCopyLong T (alternatingFlip 2) (fun i => (w i).val)
      then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤
      ((j:ℝ)*(FiniteForcing.costMoment γ f/((T:ℝ)+1)^2))^4 := by
  apply (marked_four_copy_mass_le_discarded hγ T f hv).trans
  have hsub : 0 ≤ orderedMass γ f - orderedMass γ (shortInput T f) := by
    rw [sub_nonneg,orderedMass_shortInput]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun t _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg (f t))
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg j) hsub)
    (mul_le_mul_of_nonneg_left (discarded_mass_le_second_cost hγ f T) (Nat.cast_nonneg j)) _

end EllipsoidFitting.Roadmap.ProfileEscape
