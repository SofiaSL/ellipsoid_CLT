import graph.polynomial.terminal_chain
import graph.cyclic_bool_cut_count
import roadmap.critical_chain_orthogonality
import roadmap.finite_forcing_energy
import graph.polynomial.horizontal.direct
import graph.vertical.physical.pair_fiber_identity

/-!
# Critical horizontal pair

This module collects the following parts, each in its own section:

- `critical_chain_energy`: Exact retained energy of an injective horizontal level
- `critical_gram_collision_energy`: Upper Gram tests from the energies of individual collisions
- `critical_horizontal_pair`: Two endpoint columns of a horizontal collision
-/

/-! ## `critical_chain_energy` -/

section

/-! # Exact retained energy of an injective horizontal level

The rooted orbit of a retained word contains both orientations of its
outer chain. Reversing the word pairs the two contributions, and the
finite-label correction depends only on the sum of the child costs. -/

open Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap.ChainEnergy

open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape OriginalEstimatesProof
open private Word root cost parts frame root_cost root_proper root_wrap root_injective word_norm from graph.polynomial.terminal_chain
open private ofFn_rev from graph.semicircle.recurrence
open private chainReversalIso from graph.norm.correction

private def children : SquareTree → List SquareTree
  | .node ts => ts

private theorem child_stats {f : DerivationTree →₀ ℝ}
    (hf : ∀ t u : SquareTree, SquareTree.Reoriented t u → f t.compress = f u.compress)
    {t u : SquareTree} (h : SquareTree.Reoriented t u) :
    (children t).length = (children u).length ∧
      ((children t).map (fun x => f x.compress)).prod =
        ((children u).map (fun x => f x.compress)).prod := by
  let c := fun x : SquareTree => f x.compress
  refine SquareTree.Reoriented.rec
    (motive_1 := fun t u _ => (children t).length = (children u).length ∧
      ((children t).map c).prod = ((children u).map c).prod)
    (motive_2 := fun ts us _ => ts.length = us.length ∧ (ts.map c).prod = (us.map c).prod)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun _ => ⟨rfl,rfl⟩
  · intro ts
    simp only [children,List.length_reverse,List.map_reverse,List.prod_reverse,and_self]
  · intro ts us _ ih; exact ih
  · intro t u v _ _ a b; exact ⟨a.1.trans b.1,a.2.trans b.2⟩
  · exact ⟨rfl,rfl⟩
  · intro t u ts us htu _ _ b
    exact ⟨congrArg Nat.succ b.1,congrArg₂ (· * ·) (hf t u htu) b.2⟩

private def weight {f : DerivationTree →₀ ℝ} {j : ℕ} (a : Word f j) : ℝ :=
  ∏ i, f (a i).val

private theorem word_stats {f : DerivationTree →₀ ℝ}
    (hp : ∀ t ∈ f.support, Cactus.Proper t) {j : ℕ} (a : Word f j) :
    (children (SquareTree.expand (root a))).length = j ∧
      ((children (SquareTree.expand (root a))).map (fun x => f x.compress)).prod = weight a := by
  simp only [root,SquareTree.expand,SquareTree.stem,children,List.length_ofFn,
    List.map_ofFn,Function.comp_def,SquareTree.compress_expand _ (hp _ (a _).property),
    Fin.prod_ofFn,weight,and_self]

private theorem reoriented_of_iso {t u : DerivationTree}
    (e : Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) :
    SquareTree.Reoriented (SquareTree.expand t) (SquareTree.expand u) :=
  SquareTree.Realization.reoriented_of_same_graph
    (Cactus.encode_h1NeighborsUnique u) (Cactus.encode_parentPairs u) (Cactus.outgoingAssignment u)
    (SquareTree.realizationOfDerivation t e) (SquareTree.realizationOfDerivation u (Iso.refl _))

private theorem root_complete {f : DerivationTree →₀ ℝ}
    (hp : ∀ t ∈ f.support, Cactus.Proper t)
    (hf : ∀ t u : SquareTree, SquareTree.Reoriented t u → f t.compress = f u.compress)
    {j : ℕ} (hj : 2 ≤ j) (a : Word f j)
    (u : DerivationTree) (hu : Cactus.Proper u)
    (e : Iso (Cactus.encode u).toShape (Cactus.encode (root a)).toShape) :
    ∃ b : Word f j, root b = u := by
  have hh := child_stats hf (reoriented_of_iso e)
  have ha := word_stats hp a
  obtain ⟨xs,hxs⟩ : ∃ xs, SquareTree.expand u = .node xs := by cases SquareTree.expand u with | node xs => exact ⟨_,rfl⟩
  rw [hxs] at hh
  have hlen : xs.length = j := hh.1.trans ha.1
  have hprod : (xs.map (fun x => f x.compress)).prod ≠ 0 := by
    rw [show (xs.map (fun x => f x.compress)).prod = weight a from hh.2.trans ha.2]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finsupp.mem_support_iff.mp (a i).property
  have hmem (x) (hx : x ∈ xs) : x.compress ∈ f.support := by
    apply Finsupp.mem_support_iff.mpr
    intro h
    exact hprod (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨x,hx,h⟩))
  have hu' := SquareTree.compress_expand u hu
  rw [hxs,SquareTree.compress_node_of_arity_ne_one xs (by omega)] at hu'
  subst j
  refine ⟨fun i => ⟨(xs.get i).compress,hmem _ (xs.get_mem _)⟩,?_⟩
  apply Eq.trans _ hu'
  unfold root
  congr 1
  exact (List.ofFn_comp' xs.get SquareTree.compress).trans (congrArg _ (List.ofFn_get xs))

private theorem weight_eq {f : DerivationTree →₀ ℝ}
    (hp : ∀ t ∈ f.support, Cactus.Proper t)
    (hf : ∀ t u : SquareTree, SquareTree.Reoriented t u → f t.compress = f u.compress)
    {j : ℕ} (hj : 0 < j) (a b : Word f j) (e : Iso (frame a).toShape (frame b).toShape) :
    weight a = weight b := by
  have ee : Iso (Cactus.encode (root a)).toShape (Cactus.encode (root b)).toShape := by
    rw [root_wrap hj a,root_wrap hj b]; exact FramedShape.wrapCongrIso e
  exact (word_stats hp a).2.symm.trans ((child_stats hf (reoriented_of_iso ee)).2.trans (word_stats hp b).2)

private def reversal {f : DerivationTree →₀ ℝ} {j : ℕ} : Word f j ≃ Word f j where
  toFun a := fun i => a i.rev
  invFun a := fun i => a i.rev
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

private noncomputable def reverseIso {f : DerivationTree →₀ ℝ} {j : ℕ} (a : Word f j) :
    Iso (frame a).toShape.transpose (frame (reversal a)).toShape := by
  have e := chainReversalIso (List.ofFn fun i => (a i).val)
  simpa only [frame,parts,reversal,Equiv.coe_fn_mk,List.map_ofFn,List.map_reverse,
    Function.comp_def,←ofFn_rev] using e

private noncomputable def flipTarget {A B C : BipartiteShape} (e : Iso B.transpose C) :
    Iso A.transpose B ≃ Iso A C where
  toFun q := q.reverseSymm.symm.trans e
  invFun q := (e.trans q.symm).reverseSymm
  left_inv q := by
    apply Iso.ext
    · exact Equiv.ext fun x => e.square.symm_apply_apply (q.square x)
    · exact Equiv.ext fun x => e.circle.symm_apply_apply (q.circle x)
  right_inv q := by
    apply Iso.ext
    · exact Equiv.ext fun x => e.square.apply_symm_apply (q.square x)
    · exact Equiv.ext fun x => e.circle.apply_symm_apply (q.circle x)

/-- The wrapped orbit counts each boundary orientation once. The exact
unwrapped row therefore has one orientation per nonterminal square. -/
private theorem word_iso_count {f : DerivationTree →₀ ℝ}
    (hp : ∀ t ∈ f.support, Cactus.Proper t)
    (hf : ∀ t u : SquareTree, SquareTree.Reoriented t u → f t.compress = f u.compress)
    {j : ℕ} (hj : 2 ≤ j) (a : Word f j) :
    (∑ b : Word f j, Fintype.card (Iso (frame a).toShape (frame b).toShape)) *
      2^(root a).leafCount = 2^(cost a) := by
  let P := fun b : Word f j => Fintype.card (Iso (frame a).toShape (frame b).toShape)
  let Q := fun b : Word f j => Fintype.card (Iso (frame a).toShape.transpose (frame b).toShape)
  have hm : (∑ b, Q b) = ∑ b, P b := Fintype.sum_equiv reversal _ _ fun b =>
    Fintype.card_congr (flipTarget (A:=(frame a).toShape) (reverseIso b))
  have hc := Cactus.proper_family_iso_count_eq (root a) root root_injective (root_proper hj hp)
    (fun u hu ⟨e⟩ => root_complete hp hf hj a u hu e)
  have he (b : Word f j) :
      Fintype.card (Iso (Cactus.encode (root b)).toShape (Cactus.encode (root a)).toShape) = P b + Q b := by
    rw [Iso.card_comm,root_wrap (by omega) a,root_wrap (by omega) b,RootedStemPayload.wrapIso_card_eq]
  simp_rw [he] at hc
  rw [Finset.sum_add_distrib,hm,add_mul,root_cost,pow_succ] at hc
  change (∑ b, P b)*2^(root a).leafCount = 2^cost a
  omega

private theorem word_covariance {f : DerivationTree →₀ ℝ} {j d m : ℕ} (hj : 0 < j)
    (hd : 0 < d) (hm : 0 < m) {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2)
    (a b : Word f j) :
    covarianceKernel (frame a).toShape (frame b).toShape d m =
      (Fintype.card (Iso (frame a).toShape (frame b).toShape):ℝ) *
      2^(root a).leafCount * (γ/2)^cost a * finiteLabelFactor d m (2*cost a+1) (cost a) := by
  obtain ⟨hai,has,hac,hsa,hca⟩ := TerminalChain.word_fourier_geometry hj a
  obtain ⟨hbi,hbs,hbc,_,_⟩ := TerminalChain.word_fourier_geometry hj b
  change (frame a).toShape.squares = cost a at hsa
  change (frame a).toShape.circles = 2*cost a+1 at hca
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [covarianceKernel_eq (frame a).toShape (frame b).toShape hai hbi has hac hbs hbc,BipartiteShape.card_labeling,hsa,hca,
    word_norm hj,←hcal]
  simp only [Nat.cast_mul,finiteLabelFactor,finiteLabelRatio,div_pow,pow_add,pow_mul',pow_one]
  field_simp [hdR,hmR]
  ring

/-- The signed covariance row of a retained word, summed over its entire orbit. -/
theorem retained_word_covariance_row {d m j : ℕ} (hd : 0 < d) (hm : 0 < m) (hj : 2 ≤ j)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1 = 0)
    (a : Fin j → (retained c L D S).support) :
    let f := retained c L D S
    (∑ b : Fin j → f.support, weight a * weight b *
        covarianceKernel (frame a).toShape (frame b).toShape d m) =
      (∏ i, γ^(a i).val.cost * (f (a i).val)^2) *
        finiteLabelFactor d m (2*(∑ i, (a i).val.cost)+1) (∑ i, (a i).val.cost) := by
  intro f
  have hp := retained_support_proper c L D S hc
  have hf (t u : SquareTree) (h : SquareTree.Reoriented t u) : f t.compress = f u.compress :=
    h.retainedCoefficient_eq c L D S
  let N := fun b : Word f j => (Fintype.card (Iso (frame a).toShape (frame b).toShape) : ℝ)
  let A := finiteLabelFactor d m (2*cost a+1) (cost a)
  have hw (b : Word f j) : weight a * weight b * N b = weight a ^ 2 * N b := by
    by_cases h : Nonempty (Iso (frame a).toShape (frame b).toShape)
    · rw [←weight_eq hp hf (by omega) a b h.some, pow_two]
    · have hz : N b = 0 := by
        dsimp only [N]; rw [Fintype.card_eq_zero_iff.mpr ⟨fun e => h ⟨e⟩⟩,Nat.cast_zero]
      rw [hz,mul_zero,mul_zero]
  have horbit : (∑ b, N b)*2^(root a).leafCount = 2^(cost a) := by
    dsimp only [N]
    exact_mod_cast word_iso_count hp hf hj a
  calc
    _ = ∑ b, (weight a^2*N b)*2^(root a).leafCount*(γ/2)^cost a*A := by
      apply Finset.sum_congr rfl
      intro b _
      rw [word_covariance (by omega) hd hm hcal]
      change weight a * weight b * (N b * 2^(root a).leafCount * (γ/2)^cost a * A) = _
      rw [←hw b]; ring
    _ = weight a^2 * ((∑ b, N b)*2^(root a).leafCount) * (γ/2)^cost a * A := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    _ = (∏ i, γ^(a i).val.cost*(f (a i).val)^2)*A := by
      rw [horbit,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow]
      change weight a^2 * 2^cost a * (γ/2)^cost a * A = (γ^cost a*weight a^2)*A
      rw [mul_assoc (weight a^2), ←mul_pow, show (2:ℝ)*(γ/2)=γ by ring]
      ring

/-- Exact energy including finite injectivity losses, with the complete signed
weight on each child. This holds at the original sample size and dimension. -/
theorem retained_level_energy {d m j : ℕ} (hd : 0 < d) (hm : 0 < m) (hj : 2 ≤ j)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1 = 0) :
    let f := retained c L D S
    (∫ v, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v)
      ∂gaussianSample d m) / d =
      ∑ a : Fin j → f.support, (∏ i, γ^(a i).val.cost * (f (a i).val)^2) *
        finiteLabelFactor d m (2*(∑ i, (a i).val.cost)+1) (∑ i, (a i).val.cost) := by
  intro f
  let H := properHorizontalChain f j
  have he (v : Fin m → Fin d → ℝ) (i k : Fin d) :
      evaluateFramed v H i k = ∑ a : Word f j, weight a * (frame a).toShape.matrix v i k := by
    simp only [H,properHorizontalChain,map_sum,evaluateFramed,Finsupp.linearCombination_single,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,weight,frame,parts]
  have hi (i k : Fin d) := ((evaluateFramed_isPolyFn H i k (m:=m)).pow 2).integrable
  have hE : (∫ v, frobInner (evaluateFramed v H) (evaluateFramed v H) ∂gaussianSample d m) =
      ∑ i, ∑ k, ∫ v, (evaluateFramed v H i k)^2 ∂gaussianSample d m := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun k _ => hi i k)
  simp only [horizontalRecurrenceLevel_pos f (by omega : 0 < j)]
  change (∫ v, frobInner (evaluateFramed v H) (evaluateFramed v H) ∂gaussianSample d m)/d = _
  rw [hE]
  simp_rw [he]
  rw [combination_second_moment Finset.univ weight (fun a : Word f j => (frame a).toShape)]
  apply Finset.sum_congr rfl
  intro a _
  exact retained_word_covariance_row hd hm hj hcal c L D S hc a

/-- The expected energy differs from the leading variance to the arity-th
power by the birthday loss of the actual word. Its size uses the second
retained cost moment in place of the maximum child size. -/
theorem retained_level_deficit {d m j : ℕ} (hd : 0 < d) (hdm : d ≤ m) (hj : 2 ≤ j)
    {γ : ℝ} (hg : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2)
    (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1 = 0) :
    let f := retained c L D S
    let V := leadingVariance γ f
    let E := ∫ v, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v) ∂gaussianSample d m
    V ≤ 1 → 0 ≤ d*V^j - E ∧ d*V^j - E ≤ 10*(j:ℝ)^2*FiniteForcing.costMoment γ f := by
  intro f V E hV
  have hdR : (0:ℝ)< d := by exact_mod_cast hd
  have hm := hd.trans_le hdm
  let q := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let Q := fun a : Word f j => ∏ i, q (a i)
  let F := fun a : Word f j => finiteLabelFactor d m (2*cost a+1) (cost a)
  have hq (t) : 0 ≤ q t := by dsimp only [q]; positivity
  have hQ (a) : 0 ≤ Q a := Finset.prod_nonneg fun i _ => hq _
  have hmass : ∑ t, q t = V := by
    rw [show V = ∑ t ∈ f.support, γ ^ t.cost * f t ^ 2 from retained_leadingVariance_eq c L D S hc γ]
    exact Finset.sum_coe_sort f.support (fun t => γ^t.cost * (f t)^2)
  have htot : ∑ a, Q a = V^j := by
    rw [←hmass,Fintype.sum_pow]
  have hmoment := FiniteForcing.word_cost_energy j q (fun t => (t.val.cost:ℝ)) hq (hmass ▸ hV)
  have hM : ∑ t : f.support, q t*(t.val.cost:ℝ)^2 = FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost * (f t)^2 * (t.cost:ℝ)^2)
  rw [hM] at hmoment
  have hE : E / d = ∑ a, Q a*F a := retained_level_energy hd hm hj hcal c L D S hc
  have hDef : V^j-E/d = ∑ a, Q a*(1-F a) := by
    rw [hE,←htot]; simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  have hbound (a : Word f j) : 0 ≤ 1-F a ∧ 1-F a ≤ (10/d)*(cost a:ℝ)^2 := by
    have h := finiteLabelFactor_deficit_le hd hm (2*cost a+1) (cost a)
    have hx : 1 ≤ cost a := (DerivationTree.cost_pos (a ⟨0,by omega⟩).val).trans_le
      (Finset.single_le_sum (f:= fun i => (a i).val.cost) (by simp) (Finset.mem_univ _))
    have hxR : (1:ℝ) ≤ cost a := by exact_mod_cast hx
    have hmR : (d:ℝ) ≤ m := by exact_mod_cast hdm
    refine ⟨h.1,h.2.trans ?_⟩
    push_cast
    calc _ ≤ (2*(cost a:ℝ)+1)^2/d+(cost a:ℝ)^2/d := by
           gcongr
         _ ≤ _ := by
           rw [←add_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hdR]
           nlinarith [sq_nonneg ((cost a:ℝ)-1)]
  have hnon : 0 ≤ V^j-E/d := hDef ▸ Finset.sum_nonneg fun a _ => mul_nonneg (hQ a) (hbound a).1
  have hle : V^j-E/d ≤ (10/d)*((j:ℝ)^2*FiniteForcing.costMoment γ f) := by
    rw [hDef]
    calc
      _ ≤ ∑ a, Q a*((10/d)*(cost a:ℝ)^2) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbound a).2 (hQ a)
      _ = (10/d)*∑ a, Q a*(cost a:ℝ)^2 := by simp only [Finset.mul_sum]; congr 1; funext a; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Q,cost,Nat.cast_sum] using hmoment
  have he : (d:ℝ)*(V^j-E/d) = d*V^j-E := by field_simp
  rw [←he]
  refine ⟨mul_nonneg hdR.le hnon,(mul_le_mul_of_nonneg_left hle hdR.le).trans_eq ?_⟩
  field_simp

/-- The second weighted mass of the nonlinear activation is uniform in K. -/
theorem activation_square_mass (K : ℕ) :
    ∑ i ∈ CriticalGram.modes K, (i.val:ℝ)^2 * (activationCoefficients K i.val)^2 ≤ 16 := by
  let b := positiveLocalizedOffspringCoefficients K
  calc
    _ ≤ ∑ i : Fin (12*K+2+1), (i.val:ℝ)^2 * (activationCoefficients K i.val)^2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = ∑ i, (i.val:ℝ)^2*(b i)^2 := rfl
    _ = _ := nonlinearCoefficients_moment b (activationCoefficients_one K) (by decide : 2 ≠ 0)
    _ ≤ 16 := (positiveLocalizedOffspringCoefficients_quadratic_bound K).second_le

/-- With variance within 1/d of one, the whole nonlinear Gram score has
bounded mean. The dimension-independent constant is linear in the second
moment of the cost of one child. -/
theorem quadratic_mean {d m : ℕ} (hd : 0 < d) (hdm : d ≤ m) {γ : ℝ} (hg : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1 = 0) :
    let f := retained c L D S
    let V := leadingVariance γ f
    1-1/(d:ℝ) ≤ V → V ≤ 1 →
      |∫ v, CriticalGram.quadraticDefect f v K ∂gaussianSample d m| ≤ 16*(1+10*FiniteForcing.costMoment γ f) := by
  intro f V hlo hhi
  let M := FiniteForcing.costMoment γ f
  have hM : 0 ≤ M := Finset.sum_nonneg (fun t _ => by positivity)
  have hV : 0 ≤ V := leadingVariance_nonneg hg f
  have hVd : (1-V)*d ≤ 1 := by
    have hh : 1-V ≤ 1/d := by linarith
    have hdR : (0:ℝ)< d := by exact_mod_cast hd
    exact (le_div_iff₀ hdR).mp hh
  have hlevel (i : Fin (12*K+2+1)) (hi : i ∈ CriticalGram.modes K) :
      |(∫ v, frobInner (horizontalRecurrenceLevel f i.val v) (horizontalRecurrenceLevel f i.val v)
        ∂gaussianSample d m)-d| ≤ (i.val:ℝ)^2 * (1+10*M) := by
    have hj : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
    have hj1 : (1:ℝ) ≤ i.val := by exact_mod_cast (by omega : 1 ≤ i.val)
    obtain ⟨h₁,h₂⟩ := retained_level_deficit hd hdm hj hg hcal c L D S hc hhi
    change 0 ≤ d*V^i.val - _ at h₁
    change d*V^i.val - _ ≤ 10*(i.val:ℝ)^2*M at h₂
    have hb := mul_le_mul_of_nonneg_left (pow_le_one₀ hV hhi (n:=i.val)) (Nat.cast_nonneg d : (0:ℝ) ≤ d)
    rw [mul_one] at hb
    rw [abs_of_nonpos (by linarith only [hb,h₁])]
    have h₃ := mul_le_mul_of_nonneg_right (OffspringLaw.one_sub_pow_le V hV hhi i.val) (Nat.cast_nonneg d : (0:ℝ) ≤ d)
    have h₄ := mul_le_mul_of_nonneg_left hVd (Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val)
    nlinarith only [h₂,h₃,h₄,mul_nonneg (sub_nonneg.mpr hj1) (Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val)]
  rw [CriticalGram.integral_quadraticDefect_eq_diagonal]
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ i ∈ CriticalGram.modes K, ((i.val:ℝ)^2*(activationCoefficients K i.val)^2)*(1+10*M) := by
         apply Finset.sum_le_sum
         intro i hi
         rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
         exact (mul_le_mul_of_nonneg_left (hlevel i hi) (sq_nonneg _)).trans_eq (by ring)
       _ ≤ _ := by
         rw [←Finset.sum_mul]
         exact mul_le_mul_of_nonneg_right (activation_square_mass K) (by positivity)

open Filter Topology

/-- Centering a score of bounded mean preserves a clipped quadratic bound
with a fixed fraction of the same moment budget. -/
theorem clipped_of_centered {n : ℕ → ℕ} {X : (d : ℕ) → (Fin (n d) → Fin d → ℝ) → ℝ}
    (hp : ∀ d, IsPolyFn (X d)) {η B : ℝ} (hη : 0 ≤ η)
    (hmean : ∀ᶠ d : ℕ in atTop, |∫ v, X d v ∂gaussianSample d (n d)| ≤ B)
    (hfluc : ∀ᶠ d : ℕ in atTop,
      (∫ v, min ((X d v - ∫ w, X d w ∂gaussianSample d (n d))^2) ((d:ℝ)^2) ∂gaussianSample d (n d)) ≤
        (d:ℝ)^(1+η)/4) : CriticalGram.ClippedSecondMoment η X := by
  have hl := (tendsto_rpow_atTop (by linarith : 0 < 1+η)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hmean,hfluc,hl.eventually_ge_atTop (4*B^2)] with d hb hf hlarge
  let μ := gaussianSample d (n d)
  let b := ∫ w, X d w ∂μ
  let t := (d:ℝ)^2
  have hi (Y : (Fin (n d) → Fin d → ℝ) → ℝ) (hY : IsPolyFn Y) :
      Integrable (fun v => min ((Y v)^2) t) μ := by
    have hsq := ((hY.pow 2).integrable (d:=d) (m:=n d))
    exact hsq.mono' (hsq.aestronglyMeasurable.inf aestronglyMeasurable_const)
      (.of_forall fun v => by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_left _ _)
  let Z := fun v => min ((X d v-b)^2) t
  have hZ : Integrable Z μ := hi _ (by simpa only [sub_eq_add_neg] using (hp d).add (IsPolyFn.const (-b)))
  have hb' : b^2 ≤ B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hs (v) : min ((X d v)^2) t ≤ 2*Z v + 2*B^2 := by
    dsimp only [Z]
    by_cases hv : (X d v-b)^2 ≤ t
    · rw [min_eq_left hv]
      apply (min_le_left _ _).trans
      nlinarith only [sq_nonneg (X d v-2*b),hb']
    · rw [min_eq_right (le_of_not_ge hv)]
      apply (min_le_right _ _).trans
      nlinarith only [sq_nonneg (d:ℝ),sq_nonneg B,show t=(d:ℝ)^2 from rfl]
  have hh := integral_mono (hi _ (hp d)) ((hZ.const_mul 2).add (integrable_const (2*B^2))) hs
  simp only [Pi.add_apply] at hh
  rw [integral_add (hZ.const_mul 2) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul] at hh
  change (∫ v, Z v ∂μ) ≤ (d:ℝ)^(1+η)/4 at hf
  change 4*B^2 ≤ (d:ℝ)^(1+η) at hlarge
  linarith only [hh,hf,hlarge]

end EllipsoidFitting.Roadmap.ChainEnergy

end

/-! ## `critical_gram_collision_energy` -/

section

/-! # Upper Gram tests from the energies of individual collisions

A common cutoff event can be used at every level. Only the individual
second moments on that event enter the bound. The ordered pairs of levels
can be dependent. -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof

private structure AbsMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ) (B : ℝ) : Prop where
  int : Integrable F μ
  le : (∫ x, |F x| ∂μ) ≤ B

namespace AbsMean
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F G : Ω → ℝ} {a b : ℝ}

private theorem mono (h : AbsMean μ F a) (hab : a ≤ b) : AbsMean μ F b := ⟨h.int,h.le.trans hab⟩

private theorem add (h : AbsMean μ F a) (g : AbsMean μ G b) :
    AbsMean μ (fun x => F x + G x) (a+b) := by
  refine ⟨h.int.add g.int, ?_⟩
  calc _ ≤ ∫ x, |F x| + |G x| ∂μ := integral_mono (h.int.add g.int).abs
          (h.int.abs.add g.int.abs) (fun _ => abs_add_le _ _)
       _ ≤ _ := by rw [integral_add h.int.abs g.int.abs]; exact add_le_add h.le g.le

private theorem sub (h : AbsMean μ F a) (g : AbsMean μ G b) :
    AbsMean μ (fun x => F x - G x) (a+b) := by
  have hn : AbsMean μ (fun x => -G x) b := ⟨g.int.neg, by simpa only [abs_neg] using g.le⟩
  simpa only [sub_eq_add_neg] using h.add hn

private theorem scale (c : ℝ) (h : AbsMean μ F a) :
    AbsMean μ (fun x => c * F x) (|c| *a) := by
  refine ⟨h.int.const_mul _, ?_⟩
  simp only [abs_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)

private theorem sum (s : Finset ι) {f : ι → Ω → ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ s, AbsMean μ (f i) (B i)) :
    AbsMean μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, B i) := by
  have hi := integrable_finsetSum s (fun i hi => (h i hi).int)
  refine ⟨hi, ?_⟩
  calc _ ≤ ∫ x, ∑ i ∈ s, |f i x| ∂μ := integral_mono hi.abs
          (integrable_finsetSum _ fun i hi => (h i hi).int.abs) (fun _ => Finset.abs_sum_le_sum_abs _ _)
       _ ≤ _ := by rw [integral_finsetSum _ (fun i hi => (h i hi).int.abs)]
                   exact Finset.sum_le_sum fun i hi => (h i hi).le

end AbsMean

variable {d m : ℕ} (f : DerivationTree →₀ ℝ)
private abbrev Sample (d m : ℕ) := Fin m → Fin d → ℝ

private theorem diagonal_mean_bound {μ : Measure (Sample d m)} {D n k : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (ht : ∀ j, 1 ≤ j → j ≤ D → AbsMean μ (fun v => (semicircleCollision f j v).trace) B)
    (hp : ∀ a b, 1 ≤ a → a ≤ D → 1 ≤ b → b ≤ D → AbsMean μ (fun v =>
      frobInner (horizontalRecurrenceLevel f a v) (semicircleCollision f b v) -
      frobInner (semicircleCollision f a v) (horizontalRecurrenceLevel f b v)) B)
    (hD : 2*n+k ≤ D) :
    AbsMean μ (fun v => collisionDiagonal f v n k) ((n:ℝ)^2*B) := by
  unfold collisionDiagonal
  apply (AbsMean.sum (Finset.range n) (B := fun _ => (n:ℝ)*B) ?_).mono
  · simp [sq,mul_assoc]
  intro r hr
  have hrn := Finset.mem_range.mp hr
  let j := k+2*(n-1-r)
  unfold collisionIncrement
  apply ((ht (j+1) (by omega) (by dsimp [j]; omega)).add
    (AbsMean.sum (Finset.range r) (B := fun _ => B) (fun s hs => hp (s+1) (s+j+2)
      (by omega) (by have := Finset.mem_range.mp hs; omega) (by omega)
      (by dsimp [j]; have := Finset.mem_range.mp hs; omega)))).mono
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hh : (r:ℝ)+1 ≤ n := by exact_mod_cast hrn
  nlinarith only [mul_le_mul_of_nonneg_right hh hB]

private theorem gram_mean_bound {μ : Measure (Sample d m)} (K : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ j, 1 ≤ j → j ≤ 2*(12*K+2) →
      AbsMean μ (fun v => (semicircleCollision f j v).trace) B)
    (hp : ∀ a b, 1 ≤ a → a ≤ 2*(12*K+2) → 1 ≤ b → b ≤ 2*(12*K+2) →
      AbsMean μ (fun v =>
        frobInner (horizontalRecurrenceLevel f a v) (semicircleCollision f b v) -
        frobInner (semicircleCollision f a v) (horizontalRecurrenceLevel f b v)) B) :
    (∫ v, |mixedTrace f v K| ∂μ) ≤ weightBound K * B ∧
      (∫ v, |quadraticDefect f v K| ∂μ) ≤ (weightBound K)^2 * B := by
  let w := fun i : Fin (12*K+2+1) => (i.val:ℝ)*|activationCoefficients K i.val|
  have hw (i) : 0 ≤ w i := by dsimp [w]; positivity
  have hmass : ∑ i ∈ modes K, w i ≤ weightBound K := activation_first_weighted_abs K
  constructor
  · have h := AbsMean.sum (modes K) (B := fun i => w i*B) (fun i hi =>
        ((ht i.val (by have := (Finset.mem_filter.mp hi).2; omega)
          (by have := i.isLt; omega)).scale (activationCoefficients K i.val)).mono
        (show |activationCoefficients K i.val| *B ≤ w i*B from
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _)
            (by exact_mod_cast (show 1 ≤ i.val by have := (Finset.mem_filter.mp hi).2; omega))) hB))
    apply h.le.trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hmass hB
  · simp_rw [quadraticDefect_eq_collision_sum]
    have h := AbsMean.sum (modes K) (B := fun i => ∑ j ∈ modes K, w i*w j*B) (fun i _ =>
      AbsMean.sum (modes K) (B := fun j => w i*w j*B) (fun j _ => by
        let n := min i.val j.val
        let k := max i.val j.val - n
        have hD : 2*n+k ≤ 2*(12*K+2) := by dsimp [n,k]; have := i.isLt; have := j.isLt; omega
        have hn : (n:ℝ)^2 ≤ (i.val:ℝ)*j.val := by
          rw [sq]
          exact mul_le_mul (mod_cast min_le_left _ _) (mod_cast min_le_right _ _) (by positivity) (by positivity)
        apply ((diagonal_mean_bound f hB ht hp hD).scale
          (activationCoefficients K i.val*activationCoefficients K j.val)).mono
        rw [abs_mul]
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hB) (by positivity)).trans_eq
        dsimp [w]; ring))
    apply h.le.trans
    have hx : (∑ i ∈ modes K, ∑ j ∈ modes K, w i*w j*B) = (∑ i ∈ modes K, w i)^2*B := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, sq]
    rw [hx]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hw i) hmass 2) hB

private theorem pair_poly {A E : Sample d m → Mat d}
    (hA : ∀ i j, IsPolyFn (fun x => A x i j)) (hE : ∀ i j, IsPolyFn (fun x => E x i j)) :
    IsPolyFn (fun x => frobInner (A x) (E x)) := by
  simp only [frobInner_eq_sum]
  exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hA i j).mul (hE i j)

private theorem young_pair (r : ℝ) (A E : Mat d) :
    2*r*|frobInner A E| ≤ r^2*frobInner A A + frobInner E E := by
  have expand (t : ℝ) := frobInner_self_nonneg (t • A + E)
  simp only [frobInner_add_left, frobInner_add_right, frobInner_smul_left] at expand
  have right (B : Mat d) (t : ℝ) : frobInner B (t • A) = t*frobInner A B := by
    rw [frobInner_comm B, frobInner_smul_left]
  simp only [right] at expand
  rcases le_total 0 (frobInner A E) with h | h
  · rw [abs_of_nonneg h]; linarith only [expand (-r)]
  · rw [abs_of_nonpos h]; linarith only [expand r]

private theorem tested_pair {μ : Measure (Sample d m)} (hμ : μ ≤ gaussianSample d m)
    {A E : Sample d m → Mat d} (hA : ∀ i j, IsPolyFn (fun x => A x i j))
    (hE : ∀ i j, IsPolyFn (fun x => E x i j)) {r : ℝ} (hr : 0 < r)
    (hX : (∫ x, frobInner (A x) (A x) ∂μ) ≤ 2*d)
    (hY : (∫ x, frobInner (E x) (E x) ∂μ) ≤ d*r^2) :
    AbsMean μ (fun x => frobInner (A x) (E x)) (3 * d * r / 2) := by
  have hI := (pair_poly hA hE).integrable.mono_measure hμ
  have hI₁ := (pair_poly hA hA).integrable.mono_measure hμ
  have hI₂ := (pair_poly hE hE).integrable.mono_measure hμ
  refine ⟨hI, ?_⟩
  have hy := integral_mono (hI.abs.const_mul (2*r)) ((hI₁.const_mul (r^2)).add hI₂)
    (fun x => young_pair r (A x) (E x))
  simp only [Pi.add_apply,integral_const_mul,integral_add (hI₁.const_mul (r^2)) hI₂] at hy
  have hb := hy.trans (add_le_add (mul_le_mul_of_nonneg_left hX (sq_nonneg _)) hY)
  apply le_of_mul_le_mul_left (a := 2*r) _ (by positivity)
  exact hb.trans_eq (by ring)

/-- On any common submeasure of the Gaussian law, a separate Frobenius second
moment at each collision level controls all three upper Gram tests. The largest
loss from summing over the activation modes is the square of a logarithm. -/
theorem scores_of_collision_energy {μ : Measure (Sample d m)} (hμ : μ ≤ gaussianSample d m)
    (K : ℕ) {r : ℝ} (hr : 0 < r)
    (hL : ∀ j, 1 ≤ j → j ≤ 2*(12*K+2) →
      (∫ v, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v)
        ∂gaussianSample d m) ≤ 2*d)
    (hE : ∀ j, 1 ≤ j → j ≤ 2*(12*K+2) →
      (∫ v, frobInner (semicircleCollision f j v) (semicircleCollision f j v) ∂μ) ≤ d*r^2) :
    (∫ v, |(semicircleCollision f 1 v).trace| ∂μ) ≤ 3*d*r ∧
    (∫ v, |mixedTrace f v K| ∂μ) ≤ weightBound K*(3*d*r) ∧
    (∫ v, |quadraticDefect f v K| ∂μ) ≤ (weightBound K)^2*(3*d*r) := by
  have hnon : 0 ≤ 3*(d:ℝ)*r := by positivity
  have ht (j) (hj : 1 ≤ j) (hj' : j ≤ 2*(12*K+2)) :
      AbsMean μ (fun v => (semicircleCollision f j v).trace) (3*d*r) := by
    have hId (i j : Fin d) : IsPolyFn (fun _ : Sample d m => (1 : Mat d) i j) := IsPolyFn.const _
    have hIdE : (∫ _ : Sample d m, frobInner (1 : Mat d) 1 ∂μ) ≤ 2*d := by
      rw [frobInner_one_one]
      refine (integral_mono_measure hμ (.of_forall fun _ => Nat.cast_nonneg d) (integrable_const _)).trans ?_
      simp; linarith only [Nat.cast_nonneg (α := ℝ) d]
    have h := tested_pair hμ hId (semicircleCollision_isPolyFn f j) hr hIdE (hE j hj hj')
    simpa only [frobInner_one_left] using h.mono (by linarith : 3*(d:ℝ)*r/2 ≤ 3*d*r)
  have hp (a b) (ha : 1 ≤ a) (ha' : a ≤ 2*(12*K+2)) (hb : 1 ≤ b) (hb' : b ≤ 2*(12*K+2)) :=
    tested_pair hμ (horizontalRecurrenceLevel_isPolyFn f a) (semicircleCollision_isPolyFn f b) hr
      ((integral_mono_measure hμ (.of_forall fun _ => frobInner_self_nonneg _)
        (pair_poly (horizontalRecurrenceLevel_isPolyFn f a) (horizontalRecurrenceLevel_isPolyFn f a)).integrable).trans
        (hL a ha ha')) (hE b hb hb')
  refine ⟨(ht 1 le_rfl (by omega)).le, gram_mean_bound f K hnon ht ?_⟩
  intro a b ha ha' hb hb'
  have hs := (hp a b ha ha' hb hb').sub (hp b a hb hb' ha ha')
  simpa only [frobInner_comm (semicircleCollision f a _)] using hs.mono (by linarith :
    3*(d:ℝ)*r/2 + 3*d*r/2 ≤ 3*d*r)

/-- For retained coefficients the level energies used in the transfer are automatic. -/
theorem retained_level_energy_le {γ : ℝ} (hd : 0 < d) (hg : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1 = 0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1) (j : ℕ) (hj : 1 ≤ j) :
    let f := retained c L D S
    (∫ v, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v)
      ∂gaussianSample d m) ≤ 2*d := by
  intro f
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  by_cases h1 : j = 1
  · subst j
    simp only [horizontalRecurrenceLevel_one, frobInner, (evaluate_isSymm f _).eq, ←sq]
    have h := (evaluate_second_trace_moment_le f d m hd hcal).trans
      (mul_le_mul_of_nonneg_left hV hd'.le)
    linarith
  · rw [retained_leadingVariance_eq _ _ _ _ hc] at hV
    have he := TerminalChain.chain_energy_le hd hg hcal f (retained_support_proper _ _ _ _ hc) j (by omega)
    have hmass : 0 ≤ VerticalTailVariance.orderedMass γ f := Finset.sum_nonneg fun _ _ => by positivity
    rw [show (fun v : Sample d m => frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v)) =
      (fun v => frobInner (evaluateFramed v (properHorizontalChain f j))
        (evaluateFramed v (properHorizontalChain f j))) by
          funext v; rw [horizontalRecurrenceLevel_pos f (by omega : 0 < j)]]
    apply (div_le_iff₀ hd').mp
    exact he.trans (by linarith only [pow_le_one₀ hmass hV (n:=j)])

end EllipsoidFitting.Roadmap.CriticalGram

end

/-! ## `critical_horizontal_pair` -/

section

/-! # Two endpoint columns of a horizontal collision

A horizontal word is bilinear in its two distinct boundary columns. In the
product of two words each endpoint can also occur in the opposite factor.
Averaging each row over its opposite column gives a single bilinear form for the
whole collision and a remainder containing precisely the two row differences.
-/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.HorizontalPair
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof
  Graph.HorizontalJoin Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage
  Graph.GaussianLinearHilbertMoment Quantitative

variable {d m : ℕ}
private abbrev Sample (d m : ℕ) := Fin m → Fin d → ℝ
private abbrev Column (m : ℕ) := Fin m → ℝ

private theorem refresh_comm (v : Sample d m) {i j : Fin d} (hij : i ≠ j)
    (x y : Column m) : PhysicalColumnLeverage.restoreColumn (PhysicalColumnLeverage.restoreColumn v i x) j y = PhysicalColumnLeverage.restoreColumn (PhysicalColumnLeverage.restoreColumn v j y) i x := by
  funext a k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [PhysicalColumnLeverage.restoreColumn]

private theorem pair_as_refresh (v : Sample d m) (i j : Fin d) (x y : Column m) :
    refreshPhysicalPair v i j x y = PhysicalColumnLeverage.restoreColumn (PhysicalColumnLeverage.restoreColumn v i x) j y := by
  funext a k
  by_cases hj : k=j <;> by_cases hi : k=i <;> simp_all [refreshPhysicalPair,PhysicalColumnLeverage.restoreColumn]

private theorem level_symm (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Sample d m) :
    (horizontalRecurrenceLevel f s v).IsSymm := by
  cases s with
  | zero => simp
  | succ n =>
    rw [horizontalRecurrenceLevel_pos f (Nat.succ_pos n)]
    exact evaluateFramed_horizontal_isSymm _ _ _

/-- Coefficient of one horizontal word on the two boundary columns. -/
noncomputable def levelKernel (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Sample d m)
    (i j : Fin d) : Mat m := fun a b =>
  horizontalRecurrenceLevel f s (refreshPhysicalPair v i j (Pi.single a 1) (Pi.single b 1)) i j

/-- The two refreshed columns of a horizontal level enter bilinearly, with no
degree or arity dependence. The identity level vanishes off the diagonal. -/
theorem level_pair (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Sample d m) {i j : Fin d}
    (hij : i ≠ j) (x y : Column m) :
    horizontalRecurrenceLevel f s (refreshPhysicalPair v i j x y) i j =
      x ⬝ᵥ (levelKernel f s v i j *ᵥ y) := by
  cases s with
  | zero => simp [levelKernel,horizontalRecurrenceLevel_zero,hij,Matrix.mulVec,dotProduct]
  | succ s =>
    let H := horizontalRecurrenceLevel (d:=d) (m:=m) f (s+1)
    have left (z : Column m) :
        H (refreshPhysicalPair v i j z y) i j =
        ∑ a, z a * H (refreshPhysicalPair v i j (Pi.single a 1) y) i j := by
      simp only [pair_as_refresh,refresh_comm v hij]
      have h := congrFun (level_row_refresh (Nat.succ_pos s) f (PhysicalColumnLeverage.restoreColumn v j y) i z) j
      simpa only [H,Matrix.mulVec,dotProduct,rowCoefficients,mul_comm (z _)] using h
    have right (z : Column m) :
        H (refreshPhysicalPair v i j z y) i j =
        ∑ b, H (refreshPhysicalPair v i j z (Pi.single b 1)) i j * y b := by
      simp only [pair_as_refresh]
      have h := congrFun (level_row_refresh (Nat.succ_pos s) f (PhysicalColumnLeverage.restoreColumn v i z) j y) i
      simp only [Matrix.mulVec,dotProduct,rowCoefficients] at h
      simpa only [H,(level_symm f (s+1) _).apply j i] using h
    exact (left x).trans (Finset.sum_congr rfl fun a _ => congrArg (x a * ·) (right _))

/-- Row coefficients averaged over the opposite Gaussian boundary column. -/
noncomputable def meanRow (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Sample d m)
    (i j : Fin d) : Matrix (Fin d) (Fin m) ℝ := fun k t =>
  ∫ z, rowCoefficients f s (PhysicalColumnLeverage.restoreColumn v j z) i k t ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹

/-- The coefficient matrix of the bilinear part, including the two subtracted
horizontal levels. The product of the row coefficients is formed before any
norm or expectation is taken. -/
noncomputable def collisionKernel (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Sample d m)
    (i j : Fin d) : Mat m :=
  (meanRow f 1 v i j).transpose * meanRow f s v j i -
    levelKernel f (s+1) v i j - levelKernel f (s-1) v i j

/-- Each term contains the fluctuation of one row factor about its mean
over the opposite endpoint. -/
noncomputable def oppositeRemainder (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Sample d m)
    (i j : Fin d) (x y : Column m) : ℝ :=
  let A := rowCoefficients f 1 (PhysicalColumnLeverage.restoreColumn v j y) i *ᵥ x
  let B := rowCoefficients f s (PhysicalColumnLeverage.restoreColumn v i x) j *ᵥ y
  let A₀ := meanRow f 1 v i j *ᵥ x
  let B₀ := meanRow f s v j i *ᵥ y
  (A-A₀) ⬝ᵥ B + A₀ ⬝ᵥ (B-B₀)

/-- Exact decomposition of every positive horizontal collision on its original
two-column Gaussian fiber. -/
theorem collision_pair (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s) (v : Sample d m)
    {i j : Fin d} (hij : i ≠ j) (x y : Column m) :
    semicircleCollision f s (refreshPhysicalPair v i j x y) i j =
      x ⬝ᵥ (collisionKernel f s v i j *ᵥ y) + oppositeRemainder f s v i j x y := by
  let w := refreshPhysicalPair v i j x y
  have ha : evaluate w f i = rowCoefficients f 1 (PhysicalColumnLeverage.restoreColumn v j y) i *ᵥ x := by
    rw [←horizontalRecurrenceLevel_one]
    simpa only [w,pair_as_refresh,refresh_comm v hij] using
      level_row_refresh (s:=1) (by decide) f (PhysicalColumnLeverage.restoreColumn v j y) i x
  have hb : horizontalRecurrenceLevel f s w j = rowCoefficients f s (PhysicalColumnLeverage.restoreColumn v i x) j *ᵥ y :=
    by simpa only [w,pair_as_refresh] using level_row_refresh hs f (PhysicalColumnLeverage.restoreColumn v i x) j y
  have he : (evaluate w f * horizontalRecurrenceLevel f s w) i j =
      (rowCoefficients f 1 (PhysicalColumnLeverage.restoreColumn v j y) i *ᵥ x) ⬝ᵥ
        (rowCoefficients f s (PhysicalColumnLeverage.restoreColumn v i x) j *ᵥ y) := by
    rw [←ha,←hb]
    simp only [Matrix.mul_apply,dotProduct]
    exact Finset.sum_congr rfl fun k _ => congrArg (evaluate w f i k * ·) ((level_symm f s w).apply j k)
  have hp (A B : Matrix (Fin d) (Fin m) ℝ) :
      x ⬝ᵥ ((A.transpose * B) *ᵥ y) = (A *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  dsimp only [w] at he
  simp only [semicircleCollision,Matrix.sub_apply,he,level_pair f _ v hij,collisionKernel,
    Matrix.sub_mulVec,dotProduct_sub,hp,oppositeRemainder,sub_dotProduct]
  ring

/-- At the first step the finite-label correction is scalar, so exactly the
same fiber formula gives the off-diagonal entry of the random collision itself. -/
theorem first_random_pair (hd : 0< d) (hm : 0 < m) (f : DerivationTree →₀ ℝ)
    (v : Sample d m) {i j : Fin d} (hij : i ≠ j) (x y : Column m) :
    randomCollisionPart f 1 (refreshPhysicalPair v i j x y) i j =
      x ⬝ᵥ (collisionKernel f 1 v i j *ᵥ y) + oppositeRemainder f 1 v i j x y := by
  let w := refreshPhysicalPair v i j x y
  have h := congrArg (fun M : Mat d => M i j) (semicircleCollision_eq_three_sectors f (s:=1) (by decide) w)
  change semicircleCollision f 1 w i j = randomCollisionPart f 1 w i j + backtrackNormCorrection f 1 w i j at h
  have hg : (m:ℝ)/(d:ℝ)^2 = aspect d m/2 := by unfold aspect; ring
  rw [backtrackNormCorrection_one_eq_scalar hd hm hg,Matrix.smul_apply,Matrix.one_apply_ne hij, smul_zero,add_zero] at h
  exact h.symm.trans (collision_pair f (s:=1) (by decide) v hij x y)

/-- Both endpoint columns have been replaced in every coefficient. -/
theorem kernel_refresh (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Sample d m) {i j : Fin d}
    (hij : i ≠ j) (x y : Column m) :
    collisionKernel f s (refreshPhysicalPair v i j x y) i j = collisionKernel f s v i j := by
  let w := refreshPhysicalPair v i j x y
  have hpair (a b : Column m) : refreshPhysicalPair w i j a b = refreshPhysicalPair v i j a b := by
    funext r k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [w,refreshPhysicalPair]
  have hrow {a b : Fin d} (hab : a≠b) (h : ∀ r k, k≠a → k≠b → w r k = v r k) (n : ℕ) :
      meanRow f n w a b = meanRow f n v a b := by
    ext k t
    apply integral_congr_ae
    filter_upwards [] with z
    apply congrArg (fun z => horizontalRecurrenceLevel f n z a k)
    funext r l
    by_cases ha : l=a <;> by_cases hb : l=b <;> simp_all [PhysicalColumnLeverage.restoreColumn]
  have hretain := fun r k (hi : k≠i) (hj : k≠j) => refreshPhysicalPair_apply_retained v i j k hi hj x y r
  have hK (n : ℕ) : levelKernel f n w i j = levelKernel f n v i j := by
    ext a b
    simp only [levelKernel,hpair]
  change collisionKernel f s w i j = _
  simp only [collisionKernel,hK,hrow hij hretain,hrow hij.symm (fun r k hj hi => hretain r k hi hj)]

end EllipsoidFitting.Roadmap.HorizontalPair

end
