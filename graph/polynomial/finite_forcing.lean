import graph.polynomial.terminal_chain
import graph.vertical.finite.forcing_eventual
import graph.original.estimates
import graph.coarse.completion

/-! # Finite-label forcing at polynomial degree

Each weighted child word is either a horizontal chain or a chain with a
proper root and a vertical stem. The isomorphism row bound controls the
second moment by the ordered squared mass in both cases. The explicit
label-exclusion coefficients of size at most eight times the graph order
divided by the dimension then bound the full primitive response.
-/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalSourceMoments
  OriginalEstimatesProof VerticalTailVariance CompressedLiftGram MPInverse WrapTelescope MPForcedRecurrence

noncomputable def frameOf (p : Option ℕ) (τ : FramedShape) : FramedShape :=
  p.elim τ (fun n => FramedShape.stem n τ.wrap)

noncomputable def weightedLevel {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (p : Option ℕ) (w : FramedShape → ℝ) : FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ fun τ => w τ • (frameOf p τ).toShape.matrix v

private abbrev Word (f : DerivationTree →₀ ℝ) (j : ℕ) := Fin j → f.support
private noncomputable def wordFrame {f : DerivationTree →₀ ℝ} {j : ℕ} (a : Word f j) :=
  FramedShape.chain (List.ofFn fun i => Cactus.encode (a i).val)

private theorem level_poly {d m : ℕ} (p : Option ℕ) (w : FramedShape → ℝ)
    (H : FramedCombination) (i k : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => weightedLevel v p w H i k) := by
  simp only [weightedLevel,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun τ _ => (((frameOf p τ).toShape.matrix_isPolyFn i k).smul (w τ)).smul (H τ))

private theorem weighted_level_word_energy {d m : ℕ} (hd : 0 < d) {γ B : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hmass : orderedMass γ f ≤ 1) (j : ℕ) (hj : 2 ≤ j)
    (p : Option ℕ) (w : FramedShape → ℝ) (hB : 0 ≤ B) (hw : ∀ a : Word f j, |w (wordFrame a)| ≤ B) :
    (∫ v, frobInner (weightedLevel v p w (properHorizontalChain f j))
      (weightedLevel v p w (properHorizontalChain f j)) ∂gaussianSample d m) ≤ 2*(d:ℝ)*B^2*γ^(p.elim 0 (fun n => n+1)) := by
  let c := fun a : Word f j => ∏ i, f (a i).val
  let H := properHorizontalChain f j
  let X := fun v : Fin m → Fin d → ℝ => weightedLevel v p w H
  have he (v : Fin m → Fin d → ℝ) (i k : Fin d) :
      X v i k = ∑ a : Word f j, (c a * w (wordFrame a)) *
        (frameOf p (wordFrame a)).toShape.matrix v i k := by
    simp only [X,H,properHorizontalChain,map_sum,weightedLevel,Finsupp.linearCombination_single,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,c,wordFrame,mul_assoc]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hi (i k : Fin d) := ((level_poly (m:=m) p w H i k).pow 2).integrable
  have hE : (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) =
      ∑ i, ∑ k, ∫ v, (X v i k)^2 ∂gaussianSample d m := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun k _ => hi i k)
  change (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤ _
  rw [hE,←div_le_div_iff_of_pos_right hd',show 2*(d:ℝ)*B^2*γ^(p.elim 0 (fun n => n+1))/(d:ℝ)=2*B^2*γ^(p.elim 0 (fun n => n+1)) by field_simp]
  simp_rw [he]
  have hnon : 0 ≤ orderedMass γ f := Finset.sum_nonneg fun t _ => by positivity
  cases p with
  | none =>
    simp only [Option.elim, pow_zero, mul_one]
    have hh := TerminalChain.weighted_word_second_moment hd hγ hcal f hf j (by omega) w hB hw
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ hnon hmass (n:=j)) (sq_nonneg B)])
  | some n =>
    let tree := fun a : Word f j => DerivationTree.node n (List.ofFn fun i => (a i).val)
    have hinj : Function.Injective tree := by
      intro a b h
      have ht := List.ofFn_injective (DerivationTree.node.inj h).2
      exact funext fun i => Subtype.ext (congrFun ht i)
    have hp (a : Word f j) : Cactus.Proper (tree a) := by
      apply Cactus.Proper.branch
      · simpa only [List.length_ofFn] using hj
      · intro t ht
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
        exact hf _ (a i).property
    have ht (a : Word f j) : Cactus.encode (tree a)=frameOf (some n) (wordFrame a) :=
      encode_assembled_nonempty f n j (by omega) a
    have hc (a : Word f j) : (tree a).cost = (n+1) + ∑ i,(a i).val.cost := by
      simp [tree,DerivationTree.cost_node,List.map_ofFn,List.sum_ofFn,Function.comp_def]; omega
    simp_rw [←ht]
    apply (Cactus.family_second_moment_le Finset.univ (fun a => c a*w (wordFrame a))
      tree d m hd hγ hcal (fun a _ => ?_)).trans
    · have heq := Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
      change (∑ t : f.support, γ^t.val.cost * f t.val^2)=orderedMass γ f at heq
      have hm : (∑ a : Word f j, γ^(∑ i,(a i).val.cost)*(c a)^2)=(orderedMass γ f)^j := by
        rw [←heq,Fintype.sum_pow]
        simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow,c]
      calc
        _ ≤ ∑ a : Word f j, (γ^(∑ i,(a i).val.cost)*(c a)^2)*(B^2*γ^(n+1)) := by
          apply Finset.sum_le_sum
          intro a _
          rw [hc,pow_add,mul_pow]
          have hw2 := pow_le_pow_left₀ (abs_nonneg _) (hw a) 2
          rw [sq_abs] at hw2
          nlinarith only [mul_le_mul_of_nonneg_right hw2
            (show 0≤γ^(n+1)*γ^(∑i,(a i).val.cost)*(c a)^2 by positivity)]
        _ = (orderedMass γ f)^j*(B^2*γ^(n+1)) := by rw [←Finset.sum_mul,hm]
        _ ≤ 2*B^2*γ^(n+1) := by
          nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ hnon hmass (n:=j))
            (show 0 ≤ B^2*γ^(n+1) by positivity),show 0 ≤ B^2*γ^(n+1) by positivity]
    · rw [←Finset.sum_mul]
      convert Cactus.proper_family_iso_count (tree a) tree hinj hp using 2
      apply Finset.sum_congr rfl
      intro b _
      exact BipartiteShape.Iso.card_comm _ _

/-- The full signed source retains one aspect-ratio factor for each vertical stem row. -/
theorem weighted_level_energy_decay {d m D : ℕ} (hd : 0 < d) {γ B W : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B)
    (p : Option ℕ) (w : FramedShape → ℝ) (hW : 0 ≤ W)
    (hw : ∀ j : Fin (D+1), 2 ≤ j.val → ∀ a : Word f j.val, |w (wordFrame a)| ≤ W) :
    (∫ v, frobInner (weightedLevel v p w (properHorizontalPolynomial b D f))
      (weightedLevel v p w (properHorizontalPolynomial b D f)) ∂gaussianSample d m) ≤
      2*(D+1:ℝ)^2 * B^2 * d * W^2 * γ^(p.elim 0 (fun n => n+1)) := by
  let μ := gaussianSample d m
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let X := fun j (v : Fin m → Fin d → ℝ) => weightedLevel v p w (properHorizontalChain f j)
  let E := fun j v => frobInner (X j v) (X j v)
  have hI (j : ℕ) : Integrable (E j) μ := by
    simp only [E, X, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
      ((level_poly p w (properHorizontalChain f j) i k).pow 2).integrable))
  have hM (j : Fin (D+1)) (hj : 2 ≤ j.val) : ∫ v, E j.val v ∂μ ≤ 2*d*W^2*γ^(p.elim 0 (fun n => n+1)) :=
    weighted_level_word_energy hd hγ hcal f hf hm j.val hj p w hW (hw j hj)
  have hcard : (s.card:ℝ) ≤ D+1 := by
    exact_mod_cast (by simpa [s] using
      (Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin (D+1)) ))) : s.card ≤ D+1)
  let U := fun v => (s.card:ℝ)*∑ j ∈ s, b j.val ^2 * E j.val v
  have hU : Integrable U μ :=
    (integrable_finsetSum s (fun j _ => (hI j.val).const_mul _)).const_mul _
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => frobInner_self_nonneg _) hU
    (Eventually.of_forall (fun v => ?_))).trans
  · dsimp only [U]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hI j.val).const_mul _)]
    simp_rw [integral_const_mul]
    have hsum : (∑ j ∈ s, b j.val ^2 * ∫ v, E j.val v ∂μ) ≤ s.card*(B^2*(2*d*W^2*γ^(p.elim 0 (fun n => n+1)))) := by
      apply le_trans (Finset.sum_le_sum fun j hj => mul_le_mul
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb j.val) 2)
        (hM j (Finset.mem_filter.mp hj).2) (integral_nonneg fun _ => frobInner_self_nonneg _) (sq_nonneg _))
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact le_rfl
    exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans (by
      calc
        _ ≤ ((D:ℝ)+1)*(((D:ℝ)+1)*(B^2*(2*d*W^2*γ^(p.elim 0 (fun n => n+1))))) := by gcongr
        _ = _ := by ring)
  · simp only [properHorizontalPolynomial,map_sum,map_smul]
    simpa only [U, s, E, X, frob_smul_self] using
      frob_sum_le_card s (fun j => b j.val • X j.val v)


theorem weighted_level_energy {d m D : ℕ} (hd : 0 < d) {γ B W : ℝ}
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B)
    (p : Option ℕ) (w : FramedShape → ℝ) (hW : 0 ≤ W)
    (hw : ∀ j : Fin (D+1), 2 ≤ j.val → ∀ a : Word f j.val, |w (wordFrame a)| ≤ W) :
    (∫ v, frobInner (weightedLevel v p w (properHorizontalPolynomial b D f))
      (weightedLevel v p w (properHorizontalPolynomial b D f)) ∂gaussianSample d m) ≤
      2*(D+1:ℝ)^2 * B^2 * d * W^2 := by
  exact (weighted_level_energy_decay hd hγ hcal f hf hm b hb p w hW hw).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ hu))

private theorem level_stem {d m : ℕ} (v : Fin m → Fin d → ℝ) (n : ℕ)
    (w : FramedShape → ℝ) (H : FramedCombination) (hH : H ∈ horizontalSpace) :
    evaluate v (weightedStem H n w) = weightedLevel v (some n) w H := by
  rw [weightedStem_evaluate H hH]
  rfl

/-- At every forcing index, the finite-label correction has squared Frobenius
energy bounded using the children's ordered squared mass, uniformly in degree. -/
theorem finiteCoefficientComponent_energy {d m D S T : ℕ} {γ B : ℝ}
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B)
    (hdim : 3*D*S+1+3*(T+2)+1 ≤ d) (a : Fin (T+1)) :
    let H := properHorizontalPolynomial b D f
    let W := 3*D*S+1+3*(T+2)
    (∫ v, frobInner (finiteCoefficientComponent H v γ T a)
      (finiteCoefficientComponent H v γ T a) ∂gaussianSample d m) ≤
      8*(D+1:ℝ)^2*B^2*d*(8*(W:ℝ)/d)^2 := by
  let H := properHorizontalPolynomial b D f
  let W := 3*D*S+1+3*(T+2)
  let L : ℝ := 8*(W:ℝ)/d
  let M : ℝ := 2*(D+1:ℝ)^2*B^2*d*L^2
  let X := fun p w (v : Fin m → Fin d → ℝ) => weightedLevel v p w H
  let E := fun (Y : (Fin m → Fin d → ℝ) → Mat d) => fun v => frobInner (Y v) (Y v)
  let μ := gaussianSample d m
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hd : 0 < d := by omega
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hs (j : Fin (D+1)) (hj : 2 ≤ j.val) (c : Word f j.val) :
      (wordFrame c).toShape.vertexCount ≤ 3*D*S+1 := by
    rw [wordFrame,horizontalChain_vertexCount f j.val (by omega)]
    have hsum : (∑ i, (c i).val.cost) ≤ D*S := calc
      _ ≤ ∑ _ : Fin j.val, S := Finset.sum_le_sum fun i _ => hsize _ (c i).property
      _ = j.val*S := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc]
    omega
  have hbound (p : Option ℕ) (w : FramedShape → ℝ)
      (hw : ∀ τ : FramedShape, τ.toShape.vertexCount ≤ 3*D*S+1 → |w τ| ≤ L) :
      ∫ v, E (X p w) v ∂μ ≤ M :=
    weighted_level_energy hd hγ hu hcal f hf hm b hb p w hL (fun j hj c => hw _ (hs j hj c))
  have hI (p : Option ℕ) (w : FramedShape → ℝ) : Integrable (E (X p w)) μ := by
    simpa only [pow_one] using frob_pow_integrable (X p w) (level_poly p w H) 1
  have hpair (p q : Option ℕ) (w u : FramedShape → ℝ)
      (hw : ∀ τ : FramedShape, τ.toShape.vertexCount ≤ 3*D*S+1 → |w τ| ≤ L)
      (hu : ∀ τ : FramedShape, τ.toShape.vertexCount ≤ 3*D*S+1 → |u τ| ≤ L) :
      ∫ v, E (fun v => X p w v+X q u v) v ∂μ ≤ 4*M := by
    apply (integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _)
      (((hI p w).add (hI q u)).const_mul 2) (.of_forall fun v => frob_two_add_le _ _)).trans
    simp only [integral_const_mul,Pi.add_apply,integral_add (hI p w) (hI q u)]
    linarith only [hbound p w hw,hbound q u hu]
  change (∫ v, E (fun v => finiteCoefficientComponent H v γ T a) v ∂μ) ≤ _
  suffices hh : (∫ v, E (fun v => finiteCoefficientComponent H v γ T a) v ∂μ) ≤ 4*M by
    exact hh.trans_eq (by dsimp [M,L,W]; ring)
  by_cases hz : a.val = 0
  · simp only [finiteCoefficientComponent,hz,ite_true]
    let w := fun τ : FramedShape => 2*(τ.squares:ℝ)/(d:ℝ)^2
    have he (v : Fin m → Fin d → ℝ) : usedRowCorrection v H = X none w v := by
      have hy := (squareWeightedHorizontal_isSymm v H hH).eq
      rw [usedRowCorrection,hy,←two_smul ℝ,smul_smul]
      simp only [X,weightedLevel,
        weightedHorizontalEvaluation,Finsupp.linearCombination_apply,Finsupp.sum,
        Finset.smul_sum,smul_smul,frameOf,Option.elim,w]
      apply Finset.sum_congr rfl
      intro τ _
      congr 1
      ring
    have hw (τ : FramedShape) (ht : τ.toShape.vertexCount ≤ 3*D*S+1) : |w τ| ≤ L := by
      have hh : τ.squares ≤ W := by
        simp only [BipartiteShape.vertexCount,FramedShape.toShape_squares] at ht
        dsimp [W];omega
      dsimp [w,L]
      rw [abs_of_nonneg (by positivity),div_le_div_iff₀ (sq_pos_of_pos hd') hd']
      have hc : (τ.squares:ℝ) ≤ W := by exact_mod_cast hh
      nlinarith only [mul_le_mul_of_nonneg_right hc hd'.le,
        mul_le_mul_of_nonneg_left hd1 (show (0:ℝ) ≤ W*d by positivity),
        mul_nonneg (Nat.cast_nonneg W) hd'.le]
    simp_rw [he]
    exact (hbound _ w hw).trans (by have hM : 0 ≤ M := by dsimp [M]; positivity
                                    linarith)
  · simp only [finiteCoefficientComponent,hz,ite_false]
    cases hr : a.val-1 with
    | zero =>
      simp only [finiteCoefficientForcing,initialFiniteCoefficientSector,level_stem _ _ _ H hH]
      apply hpair (some 0) none
      · intro τ ht
        exact (finiteCoefficients_abs_le hW hdim τ (by dsimp [W]; omega) hγ hu).1
      · intro τ ht
        exact (finiteCoefficients_abs_le hW hdim τ (by dsimp [W]; omega) hγ hu).2
    | succ r =>
      have he (v : Fin m → Fin d → ℝ) : finiteCoefficientForcing H v γ (r+1) =
          X (some (r+1)) (fun τ => currentCoefficient (FramedShape.stem r τ.wrap) d γ) v
          + X (some r) (fun τ => previousCoefficient (FramedShape.stem r τ.wrap) d γ) v := by
        rw [finiteCoefficientForcing,←laterFiniteCombination_evaluate H hH]
        simp only [laterFiniteCombination,map_add,level_stem _ _ _ H hH]
        rfl
      have hs' (τ : FramedShape) (ht : τ.toShape.vertexCount ≤ 3*D*S+1) :
          (FramedShape.stem r τ.wrap).toShape.vertexCount ≤ W := by
        rw [FramedShape.stem_vertexCount,FramedShape.wrap_vertexCount]
        dsimp [W]; omega
      simp_rw [he]
      exact hpair _ _ _ _ (fun τ ht => (finiteCoefficients_abs_le hW hdim _ (hs' τ ht) hγ hu).1)
        (fun τ ht => (finiteCoefficients_abs_le hW hdim _ (hs' τ ht) hγ hu).2)

/-- Failure probability of the complete finite-label forcing response on
the Marchenko–Pastur spectral event. -/
theorem finiteCoefficientRawResponse_mass_failure {d m D S T : ℕ} {γ B r : ℝ}
    (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B)
    (hdim : 3*D*S+1+3*(T+2)+1 ≤ d) (hr : 0 < r) :
    let H := properHorizontalPolynomial b D f
    let W := 3*D*S+1+3*(T+2)
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧ ¬QFBound (finiteCoefficientRawResponse H v γ T) r} ≤
      ENNReal.ofReal (primitiveFrobConstant^2*(T+1:ℝ)^5*8*(D+1:ℝ)^2*B^2*d*(8*(W:ℝ)/d)^2/r^2) := by
  let H := properHorizontalPolynomial b D f
  let W := 3*D*S+1+3*(T+2)
  let μ := gaussianSample d m
  let E := fun j (v : Fin m → Fin d → ℝ) => frobInner (finiteCoefficientComponent H v γ T j)
    (finiteCoefficientComponent H v γ T j)
  let A := fun v => ∑ j, E j v
  let M : ℝ := 8*(D+1:ℝ)^2*B^2*d*(8*(W:ℝ)/d)^2
  let R : ℝ := primitiveFrobConstant^2*(T+1:ℝ)^4
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hE (j : Fin (T+1)) : Integrable (E j) μ := by
    simpa only [pow_one] using frob_pow_integrable _ (finiteCoefficientComponent_isPolyFn H hH γ T j) 1
  have hI : Integrable A μ := integrable_finsetSum _ (fun j _ => hE j)
  have hM : ∫ v, A v ∂μ ≤ (T+1:ℝ)*M := by
    dsimp only [A]
    rw [integral_finsetSum _ (fun j _ => hE j)]
    calc
      _ ≤ ∑ _ : Fin (T+1), M := Finset.sum_le_sum fun j _ =>
        finiteCoefficientComponent_energy (by linarith only [hγ]) (by linarith only [hu])
          hcal f hf hsize hm b hb hdim j
      _ = _ := by simp
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply (((hI.const_mul R).div_const (r^2)).measure_le_integral
    (.of_forall fun v => div_nonneg (mul_nonneg hR (Finset.sum_nonneg fun _ _ => frobInner_self_nonneg _)) (sq_nonneg r))
    (fun v hv => ?_)).trans
  · rw [integral_div,integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hR) (sq_nonneg r)).trans_eq (by dsimp [R,M,W]; ring)
  · have hresp := finiteCoefficientRawResponse_frob_le_component_sum H hH v hγ hu hv.1 T
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [one_mul]
    apply le_trans _ hresp
    exact le_of_lt (lt_of_not_ge (fun he => hv.2 (QFBound_of_frobInner_self_le
      (finiteCoefficientRawResponse_isSymm H hH v γ T) hr.le he)))

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
