import graph.cost
import graph.orbit_equality
import graph.variance.classes
import graph.k2.unit_scalar_envelope

/-!
# Orbit deficit allocation

This module collects the following parts, each in its own section:

- `cost_word_count`: Proper tree words have binary codes of their exact total cost
- `orbit_weighted_words`: Sharp orbit-weighted proper coefficient-word count
- `orbit_coefficient_mass`: Aspect-preserving coefficient mass with exponential base two
- `orbit_radius_mass`: The actual coefficient mass in homogeneous cost-two radius form
- `orbit_deficit_allocation`: Actual proper coefficient fibers fit the sharp deficit radius
-/

/-! ## `cost_word_count` -/

section

/-!
# Proper tree words have binary codes of their exact total cost

Expand a decorated node's path length into unary plane-tree vertices and
use the usual first-child/next-sibling binary representation. Omitting a
plane root leaves cost minus one binary nodes; the forest separators pay
exactly the omitted roots. Properness excludes unary child lists, precisely
the ambiguity between a decorated path and a branching node.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperCostWordCode

open Quantitative

def unary : ℕ → BinaryTree Unit → BinaryTree Unit
  | 0,t => t
  | n+1,t => .node () (unary n t) .nil

def addDecoration (n : ℕ) : DerivationTree → DerivationTree
  | .node l ts => .node (n+l) ts

def bump : DerivationTree → DerivationTree
  | .node l ts => .node (l+1) ts

def encode : DerivationTree → BinaryTree Unit
  | .node l ts => unary l (DerivationCode.forest (ts.map encode))

mutual
  def decode : BinaryTree Unit → DerivationTree
    | .nil => .node 0 []
    | .node _ a .nil => bump (decode a)
    | .node _ a (.node _ b c) => .node 0 (decode a :: decode b :: decodeForest c)
  def decodeForest : BinaryTree Unit → List DerivationTree
    | .nil => []
    | .node _ a b => decode a :: decodeForest b
end

theorem decodeForest_forest (ts : List (BinaryTree Unit)) :
    decodeForest (DerivationCode.forest ts) = ts.map decode := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [DerivationCode.forest,decodeForest,List.map_cons,ih]

theorem decode_forest (ts : List (BinaryTree Unit)) (hn : ts.length ≠ 1) :
    decode (DerivationCode.forest ts) = .node 0 (ts.map decode) := by
  cases ts with
  | nil => rfl
  | cons a ts =>
    cases ts with
    | nil => exact False.elim (hn rfl)
    | cons b ts =>
      simp only [DerivationCode.forest,decode,decodeForest_forest,List.map_cons]

theorem decode_unary (n : ℕ) (t : BinaryTree Unit) :
    decode (unary n t) = addDecoration n (decode t) := by
  induction n with
  | zero =>
    change decode t = addDecoration 0 (decode t)
    cases decode t
    simp only [addDecoration,Nat.zero_add]
  | succ n ih =>
    rw [unary,decode,ih]
    cases decode t with
    | node l ts =>
      simp only [addDecoration,bump]
      congr 1
      omega

/-- Expanding unary decorations is injective exactly on the proper grammar. -/
theorem decode_encode (t : DerivationTree) (ht : Cactus.Proper t) : decode (encode t) = t := by
  match t with
  | .node l ts =>
    have hn : (ts.map encode).length ≠ 1 := by
      simpa only [List.length_map] using ht.arity_ne_one
    have hs : ts.map (fun u => decode (encode u)) = ts := by
      calc
        _ = ts.map id := by
          apply List.map_congr_left
          intro u hu
          exact decode_encode u (ht.children u hu)
        _ = _ := List.map_id ts
    rw [encode,decode_unary,decode_forest _ hn]
    simp only [List.map_map,Function.comp_def,hs,addDecoration,Nat.add_zero]
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

theorem unary_numNodes (n : ℕ) (t : BinaryTree Unit) :
    (unary n t).numNodes = n + t.numNodes := by
  induction n with
  | zero => simp only [unary,Nat.zero_add]
  | succ n ih => simp only [unary,BinaryTree.numNodes,ih]; omega

/-- The omitted plane root is exactly one unit of derivation cost. -/
theorem encode_numNodes_add_one (t : DerivationTree) : (encode t).numNodes + 1 = t.cost := by
  match t with
  | .node l ts =>
    have hs : (ts.map (fun u => (encode u).numNodes + 1)).sum =
        (ts.map DerivationTree.cost).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro u hu
      exact encode_numNodes_add_one u
    simp only [encode,unary_numNodes,DerivationCode.forest_numNodes,List.map_map,
      Function.comp_def,DerivationTree.cost_node]
    rw [hs]
    omega
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

def wordCode {u : ℕ} (w : Fin u → DerivationTree) : BinaryTree Unit :=
  DerivationCode.forest ((List.ofFn w).map encode)

theorem decodeForest_wordCode {u : ℕ} (w : Fin u → DerivationTree)
    (hw : ∀ i, Cactus.Proper (w i)) : decodeForest (wordCode w) = List.ofFn w := by
  simp only [wordCode,decodeForest_forest,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext i
  exact decode_encode (w i) (hw i)

/-- Separators and tree roots together use exactly the total source cost. -/
theorem wordCode_numNodes {u : ℕ} (w : Fin u → DerivationTree) :
    (wordCode w).numNodes = ∑ i, (w i).cost := by
  calc
    _ = ∑ i, ((encode (w i)).numNodes + 1) := by
      simp only [wordCode,DerivationCode.forest_numNodes,
        List.map_ofFn,Function.comp_def,List.sum_ofFn]
    _ = _ := Finset.sum_congr rfl (fun i _ => encode_numNodes_add_one (w i))

/-- The exponential base is four per TOTAL cost, including the fixed word
separators, rather than sixteen from an arbitrary decorated-tree code. -/
theorem proper_family_card_le_of_total_cost {I : Type*} {u : ℕ}
    (S : Finset I) (word : I → Fin u → DerivationTree) (hinj : Function.Injective word)
    (R : ℕ) (hproper : ∀ w ∈ S, ∀ i, Cactus.Proper (word w i))
    (hcost : ∀ w ∈ S, (∑ i, (word w i).cost) ≤ R) :
    S.card ≤ (R+1) * 4 ^ R := by
  classical
  have hi : Set.InjOn (fun w => wordCode (word w)) S := by
    intro w hw z hz hcode
    apply hinj
    apply List.ofFn_injective
    have hh := congrArg decodeForest hcode
    rw [decodeForest_wordCode (word w) (hproper w hw),
      decodeForest_wordCode (word z) (hproper z hz)] at hh
    exact hh
  have hsub : S.image (fun w => wordCode (word w)) ⊆ DerivationCode.codesUpTo R := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
    apply DerivationCode.mem_codesUpTo.mpr
    rw [wordCode_numNodes]
    exact hcost w hw
  calc
    S.card = (S.image (fun w => wordCode (word w))).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ (DerivationCode.codesUpTo R).card := Finset.card_le_card hsub
    _ ≤ _ := DerivationCode.card_codesUpTo_le R

/-- Direct specialization for actual supported proper coefficient words. -/
theorem supported_proper_words_card_le (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (u R : ℕ) :
    (CostConstrainedWords.supportedWordsWithinCost f u R).card ≤ (R+1) * 4 ^ R := by
  refine proper_family_card_le_of_total_cost (CostConstrainedWords.supportedWordsWithinCost f u R)
    (fun w i => (w i).val) (by
    intro w z hwz
    funext i
    exact Subtype.ext (congrFun hwz i)) R ?_ ?_
  · intro w hw i
    exact hf (w i).val (w i).property
  · intro w hw
    exact (Finset.mem_filter.mp hw).2

end EllipsoidFitting.Graph.ProperCostWordCode

end

/-! ## `orbit_weighted_words` -/

section

/-!
# Sharp orbit-weighted proper coefficient-word count

The full proper isomorphism fiber has cardinality times its joint
isomorphism/Hermite norm equal to two to the derivation cost. Expanding
coordinate fibers of separated supported words gives distinct ordered
proper words. Their exact-cost binary codes have at most four to that
cost possibilities. Dividing by the exact orbit factor leaves two to the
cost, with no aspect-ratio or inverse-eight loss.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperOrbitWeightedWords

open Quantitative

noncomputable def normMultiplicity (t : DerivationTree) : ℕ :=
  Fintype.card (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) *
    2 ^ t.leafCount

theorem normMultiplicity_pos (t : DerivationTree) : 0 < normMultiplicity t := by
  apply Nat.mul_pos
  · exact Fintype.card_pos_iff.mpr ⟨BipartiteShape.Iso.refl _⟩
  · positivity

noncomputable def properTreeCut (R : ℕ) : Finset DerivationTree :=
  (DerivationCode.treesUpTo R).filter Cactus.Proper

noncomputable def treeOrbit (R : ℕ) (t : DerivationTree) : Finset DerivationTree :=
  (properTreeCut R).filter (fun u => Cactus.graphClass u = Cactus.graphClass t)

private theorem cost_eq_of_graphClass_eq {t u : DerivationTree}
    (h : Cactus.graphClass t = Cactus.graphClass u) : t.cost = u.cost := by
  obtain ⟨e⟩ := (Cactus.graphClass_eq_iff t u).mp h
  simpa only [Fintype.card_fin,FramedShape.toShape_squares,Cactus.encode_squares] using
    Fintype.card_congr e.square

/-- The actual finite full orbit identity, including all proper ordered
realizations and the terminal Hermite-two multiplicity. -/
theorem treeOrbit_card_mul_norm (R : ℕ) (t : DerivationTree) (ht : t.cost ≤ R) :
    (treeOrbit R t).card * normMultiplicity t = 2 ^ t.cost := by
  classical
  have hpoint (u : DerivationTree) :
      Fintype.card (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) *
          2 ^ t.leafCount =
        if Cactus.graphClass u = Cactus.graphClass t then normMultiplicity t else 0 := by
    by_cases he : Cactus.graphClass u = Cactus.graphClass t
    · obtain ⟨e⟩ := (Cactus.graphClass_eq_iff t u).mp he.symm
      simp only [ite_eq_left he,normMultiplicity,e.card_eq_self]
    · have hz : Fintype.card
          (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) = 0 := by
        apply Fintype.card_eq_zero_iff.mpr
        exact ⟨fun e => he ((Cactus.graphClass_eq_iff t u).mpr ⟨e⟩).symm⟩
      simp only [hz,zero_mul,ite_eq_right he]
  calc
    _ = ∑ u ∈ properTreeCut R with Cactus.graphClass u = Cactus.graphClass t,
        normMultiplicity t := by
      simp only [treeOrbit,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    _ = ∑ u ∈ properTreeCut R,
        if Cactus.graphClass u = Cactus.graphClass t then normMultiplicity t else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ u ∈ properTreeCut R,
        Fintype.card (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) *
          2 ^ t.leafCount := Finset.sum_congr rfl (fun u _ => (hpoint u).symm)
    _ = _ := Cactus.proper_finset_iso_row_eq t (properTreeCut R)
      (fun u hu => (Finset.mem_filter.mp hu).2) (by
        intro u hu hiso
        obtain ⟨e⟩ := hiso
        apply Finset.mem_filter.mpr
        refine ⟨(DerivationCode.mem_treesUpTo R u).mpr ?_,hu⟩
        have hc := cost_eq_of_graphClass_eq ((Cactus.graphClass_eq_iff u t).mpr ⟨e.symm⟩)
        exact hc.le.trans ht)

/-- An exact-cost proper family uses one actual binary node per unit cost. -/
theorem proper_family_card_le_exact_cost {I : Type*} {u : ℕ}
    (S : Finset I) (word : I → Fin u → DerivationTree) (hinj : Function.Injective word)
    (R : ℕ) (hproper : ∀ w ∈ S, ∀ i, Cactus.Proper (word w i))
    (hcost : ∀ w ∈ S, (∑ i, (word w i).cost) = R) : S.card ≤ 4 ^ R := by
  classical
  have hi : Set.InjOn (fun w => ProperCostWordCode.wordCode (word w)) S := by
    intro w hw z hz he
    apply hinj
    apply List.ofFn_injective
    have hh := congrArg ProperCostWordCode.decodeForest he
    rw [ProperCostWordCode.decodeForest_wordCode (word w) (hproper w hw),
      ProperCostWordCode.decodeForest_wordCode (word z) (hproper z hz)] at hh
    exact hh
  have hsub : S.image (fun w => ProperCostWordCode.wordCode (word w)) ⊆
      BinaryTree.treesOfNumNodesEq R := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
    apply BinaryTree.mem_treesOfNumNodesEq.mpr
    exact (ProperCostWordCode.wordCode_numNodes (word w)).trans (hcost w hw)
  calc
    S.card = (S.image (fun w => ProperCostWordCode.wordCode (word w))).card :=
      (Finset.card_image_of_injOn hi).symm
    _ ≤ (BinaryTree.treesOfNumNodesEq R).card := Finset.card_le_card hsub
    _ = catalan R := BinaryTree.treesOfNumNodesEq_card_eq_catalan R
    _ ≤ R.centralBinom := by rw [catalan_eq_centralBinom_div]; exact Nat.div_le_self _ _
    _ ≤ 4 ^ R := by
      have hh := Nat.choose_le_two_pow (2 * R) R
      change R.centralBinom ≤ _ at hh
      simpa only [pow_mul,show (2 : ℕ) ^ 2 = 4 by decide] using hh

noncomputable def supportedWordsExact (f : DerivationTree →₀ ℝ) (u r : ℕ) :
    Finset (Fin u → f.support) :=
  Finset.univ.filter (fun w => (∑ i, ((w i).val).cost) = r)

abbrev WordOrbit {u : ℕ} (R : ℕ) (w : Fin u → DerivationTree) :=
  ∀ i, treeOrbit R (w i)

def wordValues {u : ℕ} {f : DerivationTree →₀ ℝ} (w : Fin u → f.support) :
    Fin u → DerivationTree := fun i => (w i).val

private theorem exact_word_coordinate_cost_le {f : DerivationTree →₀ ℝ} {u r : ℕ}
    (w : supportedWordsExact f u r) (i : Fin u) : ((w.val i).val).cost ≤ r := by
  have hs : (∑ j, ((w.val j).val).cost) = r := (Finset.mem_filter.mp w.property).2
  have hi := Finset.single_le_sum (f := fun j => ((w.val j).val).cost)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hi.trans hs.le

private theorem wordOrbit_card_mul_norm {f : DerivationTree →₀ ℝ} {u r : ℕ}
    (w : supportedWordsExact f u r) :
    (Fintype.card (WordOrbit r (wordValues w.val)) : ℝ) *
      (∏ i, (normMultiplicity ((w.val i).val) : ℝ)) = (2 : ℝ) ^ r := by
  have hprod : (∏ i, (treeOrbit r ((w.val i).val)).card) *
      (∏ i, normMultiplicity ((w.val i).val)) = 2 ^ r := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [treeOrbit_card_mul_norm r _ (exact_word_coordinate_cost_le w _)]
    rw [Finset.prod_pow_eq_pow_sum,(Finset.mem_filter.mp w.property).2]
  have hcard : Fintype.card (WordOrbit r (wordValues w.val)) =
      ∏ i, (treeOrbit r ((w.val i).val)).card := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i hi
    exact Fintype.card_coe (treeOrbit r ((w.val i).val))
  rw [hcard]
  exact_mod_cast hprod

private theorem wordOrbit_fraction {f : DerivationTree →₀ ℝ} {u r : ℕ}
    (w : supportedWordsExact f u r) :
    (∏ i, 1 / (normMultiplicity ((w.val i).val) : ℝ)) =
      (Fintype.card (WordOrbit r (wordValues w.val)) : ℝ) / (2 : ℝ) ^ r := by
  have hpos : 0 < ∏ i, (normMultiplicity ((w.val i).val) : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast normMultiplicity_pos ((w.val i).val)
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const_one]
  symm
  apply (div_eq_div_iff (by positivity : (2 : ℝ) ^ r ≠ 0) (ne_of_gt hpos)).mpr
  simpa only [one_mul] using wordOrbit_card_mul_norm w

/-- Separation makes distinct source-word orbit fibers disjoint. Their
union is an actual proper exact-cost family, not independently chosen
representatives charged once per position. -/
theorem orbit_union_card_le {f : DerivationTree →₀ ℝ}
    (hf : NonnegativeMoments.Separated f) (u r : ℕ) :
    Fintype.card (Σ w : supportedWordsExact f u r, WordOrbit r (wordValues w.val)) ≤ 4 ^ r := by
  classical
  let raw : (Σ w : supportedWordsExact f u r, WordOrbit r (wordValues w.val)) →
      Fin u → DerivationTree := fun X i => (X.2 i).val
  have hinj : Function.Injective raw := by
    rintro ⟨w,x⟩ ⟨z,y⟩ he
    have hwz : w = z := by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      have hx := (Finset.mem_filter.mp (x i).property).2
      have hy := (Finset.mem_filter.mp (y i).property).2
      have hc : Cactus.graphClass ((w.val i).val) = Cactus.graphClass ((z.val i).val) :=
        hx.symm.trans ((congrArg Cactus.graphClass (congrFun he i)).trans hy)
      exact hf _ (w.val i).property _ (z.val i).property
        ((Cactus.graphClass_eq_iff _ _).mp hc)
    subst z
    have hxy : x = y := by
      funext i
      exact Subtype.ext (congrFun he i)
    exact congrArg (Sigma.mk w) hxy
  have hc := proper_family_card_le_exact_cost Finset.univ raw hinj r
    (by
      intro X hX i
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (X.2 i).property).1).2)
    (by
      rintro ⟨w,x⟩ hX
      have he : (∑ i, (x i).val.cost) = ∑ i, ((w.val i).val).cost := by
        apply Finset.sum_congr rfl
        intro i hi
        exact cost_eq_of_graphClass_eq (Finset.mem_filter.mp (x i).property).2
      exact he.trans (Finset.mem_filter.mp w.property).2)
  simpa only [Finset.card_univ] using hc

/-- The orbit-weighted supported word mass at exact total cost r is at
most two to r, including all source/receiver graph isomorphisms jointly. -/
theorem supported_exact_inverse_norm_sum_le {f : DerivationTree →₀ ℝ}
    (hf : NonnegativeMoments.Separated f) (u r : ℕ) :
    (∑ w ∈ supportedWordsExact f u r, ∏ i, 1 / (normMultiplicity ((w i).val) : ℝ)) ≤
      (2 : ℝ) ^ r := by
  classical
  rw [← Finset.sum_coe_sort (supportedWordsExact f u r)
    (fun w => ∏ i, 1 / (normMultiplicity ((w i).val) : ℝ))]
  simp_rw [wordOrbit_fraction]
  rw [← Finset.sum_div]
  have hsum : (∑ w : supportedWordsExact f u r,
      (Fintype.card (WordOrbit r (wordValues w.val)) : ℝ)) =
      (Fintype.card (Σ w : supportedWordsExact f u r, WordOrbit r (wordValues w.val)) : ℝ) := by
    rw [Fintype.card_sigma]
    simp only [Nat.cast_sum]
  rw [hsum]
  have hc : (Fintype.card (Σ w : supportedWordsExact f u r,
      WordOrbit r (wordValues w.val)) : ℝ) ≤ (4 : ℝ) ^ r := by
    exact_mod_cast orbit_union_card_le hf u r
  calc
    _ ≤ (4 : ℝ) ^ r / 2 ^ r := div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← div_pow]; norm_num

/-- The requested actual weighted bounded-cost count. No aspect inverse or
independent derivation-word factor is paid after orbit expansion. -/
theorem supported_within_cost_inverse_norm_sum_le {f : DerivationTree →₀ ℝ}
    (hf : NonnegativeMoments.Separated f) (u R : ℕ) :
    (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R,
      ∏ i, 1 / (normMultiplicity ((w i).val) : ℝ)) ≤ ((R+1 : ℕ) : ℝ) * 2 ^ R := by
  classical
  let cost : (Fin u → f.support) → ℕ := fun w => ∑ i, ((w i).val).cost
  let weight : (Fin u → f.support) → ℝ := fun w =>
    ∏ i, 1 / (normMultiplicity ((w i).val) : ℝ)
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := CostConstrainedWords.supportedWordsWithinCost f u R) (t := Finset.range (R+1))
    (g := cost) (by
      intro w hw
      have hh := (Finset.mem_filter.mp hw).2
      exact Finset.mem_range.mpr (by change cost w ≤ R at hh; omega)) weight
  have hfilter (r : ℕ) (hr : r ∈ Finset.range (R+1)) :
      (CostConstrainedWords.supportedWordsWithinCost f u R).filter (fun w => cost w = r) =
        supportedWordsExact f u r := by
    ext w
    simp only [CostConstrainedWords.supportedWordsWithinCost,supportedWordsExact,
      Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact And.right
    · intro he
      exact ⟨he.le.trans (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hr),he⟩
  change (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R, weight w) ≤ _
  rw [← hpart]
  calc
    _ ≤ ∑ r ∈ Finset.range (R+1), (2 : ℝ) ^ r := by
      apply Finset.sum_le_sum
      intro r hr
      rw [hfilter r hr]
      exact supported_exact_inverse_norm_sum_le hf u r
    _ ≤ ∑ _r ∈ Finset.range (R+1), (2 : ℝ) ^ R := by
      apply Finset.sum_le_sum
      intro r hr
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hr)
    _ = _ := by simp

end EllipsoidFitting.Graph.ProperOrbitWeightedWords

end

/-! ## `orbit_coefficient_mass` -/

section

/-!
# Aspect-preserving coefficient mass with exponential base two

The diagonal covariance is used before discarding the aspect weight.
Cauchy--Schwarz pairs its full product mass with the inverse joint
isomorphism/Hermite norm. The actual supported-word orbit count then
costs only two per unit of total cost. Multiplying the residual regular
square factor into the aspect weight replaces gamma/2 by gamma locally;
for gamma at most one this same mass has the independent L1 bound.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperOrbitCoefficientMass

open Quantitative ProperRecursion NonnegativeMoments ProperOrbitWeightedWords

noncomputable def discountedWord {u : ℕ} (η : ℝ) (f : DerivationTree →₀ ℝ)
    (w : Fin u → f.support) : ℝ :=
  ∏ i, |f (w i).val| * Real.sqrt (η ^ ((w i).val).cost)

noncomputable def inverseNormWord {u : ℕ} {f : DerivationTree →₀ ℝ}
    (w : Fin u → f.support) : ℝ :=
  ∏ i, 1 / (normMultiplicity ((w i).val) : ℝ)

noncomputable def diagonalWord {u : ℕ} (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (w : Fin u → f.support) : ℝ :=
  ∏ i, (f (w i).val) ^ 2 * Cactus.leadingCovariance γ (w i).val (w i).val

private theorem diagonal_eq_norm (γ : ℝ) (t : DerivationTree) :
    Cactus.leadingCovariance γ t t = (normMultiplicity t : ℝ) * (γ / 2) ^ t.cost := by
  simp only [Cactus.leadingCovariance,normMultiplicity,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem inverseNormWord_nonneg {u : ℕ} {f : DerivationTree →₀ ℝ}
    (w : Fin u → f.support) : 0 ≤ inverseNormWord w := by
  exact Finset.prod_nonneg (fun _ _ => by positivity)

private theorem diagonalWord_nonneg {u : ℕ} {f : DerivationTree →₀ ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) (w : Fin u → f.support) : 0 ≤ diagonalWord γ f w := by
  exact Finset.prod_nonneg (fun _ _ =>
    mul_nonneg (sq_nonneg _) (Cactus.leadingCovariance_nonneg hγ _ _))

theorem discountedWord_nonneg {u : ℕ} {f : DerivationTree →₀ ℝ}
    (η : ℝ) (w : Fin u → f.support) : 0 ≤ discountedWord η f w := by
  exact Finset.prod_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

theorem discountedWord_eq_cost_factor {u : ℕ} {f : DerivationTree →₀ ℝ}
    {η : ℝ} (hη : 0 ≤ η) (w : Fin u → f.support) :
    discountedWord η f w =
      (∏ i, |f (w i).val|) * Real.sqrt (η ^ (∑ i, ((w i).val).cost)) := by
  unfold discountedWord
  rw [Finset.prod_mul_distrib,
    ← Real.sqrt_prod Finset.univ (fun i _ => pow_nonneg hη ((w i).val).cost),
    Finset.prod_pow_eq_pow_sum]

/-- The actual regular-square counting factor is absorbed into the
aspect weight at the word's own cost, before replacing it by the budget. -/
theorem jointWord_eq_regular_factor_mul_aspect {u : ℕ} {f : DerivationTree →₀ ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) (w : Fin u → f.support) :
    discountedWord γ f w =
      Real.sqrt ((2 : ℝ) ^ (∑ i, ((w i).val).cost)) * discountedWord (γ / 2) f w := by
  rw [discountedWord_eq_cost_factor hγ w,
    discountedWord_eq_cost_factor (by linarith : 0 ≤ γ / 2) w]
  have hp : γ ^ (∑ i, ((w i).val).cost) =
      (2 : ℝ) ^ (∑ i, ((w i).val).cost) * (γ / 2) ^ (∑ i, ((w i).val).cost) := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hp,Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ (∑ i, ((w i).val).cost))]
  ring

/-- This is an exact factorization by the actual diagonal covariance,
including the graph automorphism and leaf-slot multiplicities. -/
theorem aspectWord_sq {u : ℕ} {f : DerivationTree →₀ ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) (w : Fin u → f.support) :
    discountedWord (γ / 2) f w ^ 2 = inverseNormWord w * diagonalWord γ f w := by
  have hpoint (t : DerivationTree) :
      (|f t| * Real.sqrt ((γ / 2) ^ t.cost)) ^ 2 =
        (1 / (normMultiplicity t : ℝ)) * ((f t) ^ 2 * Cactus.leadingCovariance γ t t) := by
    rw [mul_pow,sq_abs,Real.sq_sqrt (pow_nonneg (by linarith : 0 ≤ γ / 2) _),
      diagonal_eq_norm]
    have hn : (normMultiplicity t : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (normMultiplicity_pos t)
    field_simp [hn]
  unfold discountedWord inverseNormWord diagonalWord
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => hpoint (w i).val)

/-- The residual square factor and the aspect factor combine at the
actual word cost. There is no further leaf or Wick normalization here. -/
theorem jointWord_sq {u : ℕ} {f : DerivationTree →₀ ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) (w : Fin u → f.support) :
    discountedWord γ f w ^ 2 =
      (2 : ℝ) ^ (∑ i, ((w i).val).cost) * (inverseNormWord w * diagonalWord γ f w) := by
  have hpoint (t : DerivationTree) :
      (|f t| * Real.sqrt (γ ^ t.cost)) ^ 2 =
        (2 : ℝ) ^ t.cost * ((1 / (normMultiplicity t : ℝ)) *
          ((f t) ^ 2 * Cactus.leadingCovariance γ t t)) := by
    rw [mul_pow,sq_abs,Real.sq_sqrt (pow_nonneg hγ _),diagonal_eq_norm]
    have hp : γ ^ t.cost = (2 : ℝ) ^ t.cost * (γ / 2) ^ t.cost := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hp]
    have hn : (normMultiplicity t : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (normMultiplicity_pos t)
    field_simp [hn]
  unfold discountedWord inverseNormWord diagonalWord
  rw [← Finset.prod_pow]
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_mul_distrib]

/-- A cost restriction only removes nonnegative terms from the full
product expansion of the actual separated variance. -/
theorem diagonalWord_sum_le_variance (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ : 0 ≤ γ) (u R : ℕ) :
    (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R, diagonalWord γ f w) ≤
      leadingVariance γ f ^ u := by
  have hsingle : (∑ t : f.support, (f t.val) ^ 2 * Cactus.leadingCovariance γ t.val t.val) =
      leadingVariance γ f := by
    rw [variance_diagonal hf γ]
    exact Finset.sum_coe_sort f.support (fun t => (f t) ^ 2 * Cactus.leadingCovariance γ t t)
  calc
    _ ≤ ∑ w : Fin u → f.support, diagonalWord γ f w := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun w _ _ => diagonalWord_nonneg hγ w)
    _ = (∑ t : f.support, (f t.val) ^ 2 * Cactus.leadingCovariance γ t.val t.val) ^ u :=
      (Fintype.sum_pow (fun t : f.support =>
        (f t.val) ^ 2 * Cactus.leadingCovariance γ t.val t.val) u).symm
    _ = _ := congrArg (fun x : ℝ => x ^ u) hsingle

/-- Aspect is retained through Cauchy--Schwarz. This is the exact K=2
word mass input before the residual regular-square factor is multiplied in. -/
theorem supported_aspect_sum_sq_le (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ : 0 ≤ γ) (u R : ℕ) :
    (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R,
      discountedWord (γ / 2) f w) ^ 2 ≤
      ((R+1 : ℕ) : ℝ) * 2 ^ R * leadingVariance γ f ^ u := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (CostConstrainedWords.supportedWordsWithinCost f u R)
    (fun w _ => inverseNormWord_nonneg w)
    (fun w _ => diagonalWord_nonneg hγ w)
    (fun w _ => (aspectWord_sq hγ w).le)
  exact hc.trans (mul_le_mul
    (supported_within_cost_inverse_norm_sum_le hf u R)
    (diagonalWord_sum_le_variance f hf hγ u R)
    (Finset.sum_nonneg (fun w _ => diagonalWord_nonneg hγ w)) (by positivity))

/-- After including the residual regular-square factor, the squared
summed mass has exponential base four, hence base two before squaring. -/
theorem supported_joint_sum_sq_le_variance (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ : 0 ≤ γ) (u R : ℕ) :
    (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R,
      discountedWord γ f w) ^ 2 ≤
      ((R+1 : ℕ) : ℝ) * 4 ^ R * leadingVariance γ f ^ u := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (CostConstrainedWords.supportedWordsWithinCost f u R)
    (fun w _ => inverseNormWord_nonneg w)
    (fun w _ => mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ R) (diagonalWord_nonneg hγ w))
    (r := discountedWord γ f) (by
      intro w hw
      calc
        _ = (2 : ℝ) ^ (∑ i, ((w i).val).cost) *
            (inverseNormWord w * diagonalWord γ f w) := jointWord_sq hγ w
        _ ≤ (2 : ℝ) ^ R * (inverseNormWord w * diagonalWord γ f w) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_filter.mp hw).2)
            (mul_nonneg (inverseNormWord_nonneg w) (diagonalWord_nonneg hγ w))
        _ = inverseNormWord w * ((2 : ℝ) ^ R * diagonalWord γ f w) := by ring)
  have hg : (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R,
      (2 : ℝ) ^ R * diagonalWord γ f w) ≤ 2 ^ R * leadingVariance γ f ^ u := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (diagonalWord_sum_le_variance f hf hγ u R) (by positivity)
  calc
    _ ≤ _ := hc
    _ ≤ (((R+1 : ℕ) : ℝ) * 2 ^ R) * ((2 : ℝ) ^ R * leadingVariance γ f ^ u) :=
      mul_le_mul (supported_within_cost_inverse_norm_sum_le hf u R) hg
        (Finset.sum_nonneg (fun w _ =>
          mul_nonneg (by positivity) (diagonalWord_nonneg hγ w))) (by positivity)
    _ = ((R+1 : ℕ) : ℝ) * ((2 : ℝ) ^ R * 2 ^ R) * leadingVariance γ f ^ u := by ring
    _ = _ := by rw [← mul_pow]; norm_num

/-- The same actual joint mass is at most the ordinary absolute coefficient
mass when gamma is at most one; this is independent of variance size. -/
theorem supported_joint_sum_le_l1 (f : DerivationTree →₀ ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u R : ℕ) :
    (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R,
      discountedWord γ f w) ≤ finiteCoefficientL1 f ^ u := by
  apply le_trans _ (CostConstrainedWords.supportedWord_coefficient_sum_le_l1_pow f u R)
  apply Finset.sum_le_sum
  intro w hw
  apply Finset.prod_le_prod₀
  · intro i hi
    exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  · intro i hi
    have hs : Real.sqrt (γ ^ ((w i).val).cost) ≤ 1 :=
      Real.sqrt_le_one.mpr (pow_le_one₀ hγ0 hγ1)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (abs_nonneg (f (w i).val))

/-- Both sharp caps retain the exact variance exponent after clean pair
covariances are contracted, including zero and subunit variance. -/
theorem supported_joint_paired_sum_sq_le_min (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (p u R : ℕ) :
    (leadingVariance γ f ^ p *
      (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R, discountedWord γ f w)) ^ 2 ≤
      min (leadingVariance γ f ^ (2 * p) * finiteCoefficientL1 f ^ (2 * u))
        (((R+1 : ℕ) : ℝ) * 4 ^ R * leadingVariance γ f ^ (2 * p + u)) := by
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg hγ0 f
  have hfactor : (leadingVariance γ f ^ p *
      (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R, discountedWord γ f w)) ^ 2 =
      leadingVariance γ f ^ (2 * p) *
        (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R, discountedWord γ f w) ^ 2 := by
    rw [mul_pow,← pow_mul,Nat.mul_comm p 2]
  rw [hfactor]
  apply le_min
  · have hs := pow_le_pow_left₀
      (Finset.sum_nonneg (fun w _ => discountedWord_nonneg γ w))
      (supported_joint_sum_le_l1 f hγ0 hγ1 u R) 2
    rw [← pow_mul,Nat.mul_comm u 2] at hs
    exact mul_le_mul_of_nonneg_left hs (pow_nonneg hV _)
  · calc
      _ ≤ leadingVariance γ f ^ (2 * p) *
          (((R+1 : ℕ) : ℝ) * 4 ^ R * leadingVariance γ f ^ u) :=
        mul_le_mul_of_nonneg_left (supported_joint_sum_sq_le_variance f hf hγ0 u R)
          (pow_nonneg hV _)
      _ = _ := by rw [pow_add]; ring

end EllipsoidFitting.Graph.ProperOrbitCoefficientMass

end

/-! ## `orbit_radius_mass` -/

section

/-!
# The actual coefficient mass in homogeneous cost-two radius form

The two proved squared coefficient bounds give an unsquared minimum with
exact variance powers. The sole polynomial prefactor R+1 may be charged to
the deficit metadata; no lower bound on the variance is introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.ProperOrbitCoefficientMass
open Quantitative ProperRecursion NonnegativeMoments

theorem supported_joint_paired_sum_le_cost_two_min
    (f : DerivationTree →₀ ℝ) (hf : Separated f)
    {γ A : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hA : 0 ≤ A)
    (hL1 : finiteCoefficientL1 f ≤ A) (p u R : ℕ) :
    leadingVariance γ f ^ p *
      (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R, discountedWord γ f w) ≤
      (R + 1 : ℝ) *
        min (A ^ u * Real.sqrt (leadingVariance γ f) ^ (2 * p))
          ((2 : ℝ) ^ R * Real.sqrt (leadingVariance γ f) ^ (2 * p + u)) := by
  let V := leadingVariance γ f
  let x := Real.sqrt V
  let S := ∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R, discountedWord γ f w
  have hV : 0 ≤ V := leadingVariance_nonneg hγ0 f
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg (fun w _ => discountedWord_nonneg γ w)
  have hxpow (n : ℕ) : (x ^ n) ^ 2 = V ^ n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    exact congrArg (fun z : ℝ => z ^ n) (Real.sq_sqrt hV)
  have hclean : V ^ p = x ^ (2 * p) := by
    rw [pow_mul]
    exact (congrArg (fun z : ℝ => z ^ p) (Real.sq_sqrt hV)).symm
  have hleft : V ^ p * S ≤ A ^ u * x ^ (2 * p) := by
    calc
      _ ≤ V ^ p * finiteCoefficientL1 f ^ u :=
        mul_le_mul_of_nonneg_left (supported_joint_sum_le_l1 f hγ0 hγ1 u R) (pow_nonneg hV _)
      _ ≤ V ^ p * A ^ u :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (finiteCoefficientL1_nonneg f) hL1 u) (pow_nonneg hV _)
      _ = _ := by rw [hclean]; ring
  have hcount : (1 : ℝ) ≤ (R + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 R
  have hright : V ^ p * S ≤
      (R + 1 : ℝ) * ((2 : ℝ) ^ R * x ^ (2 * p + u)) := by
    have hsquare := (supported_joint_paired_sum_sq_le_min f hf hγ0 hγ1 p u R).trans
      (min_le_right _ _)
    change (V ^ p * S) ^ 2 ≤
      ((R+1 : ℕ) : ℝ) * (4 : ℝ) ^ R * V ^ (2*p+u) at hsquare
    have hbig : ((R+1 : ℕ) : ℝ) * (4 : ℝ) ^ R * V ^ (2*p+u) ≤
        ((R + 1 : ℝ) * ((2 : ℝ) ^ R * x ^ (2*p+u))) ^ 2 := by
      rw [mul_pow,mul_pow,hxpow,← pow_mul,show R * 2 = 2 * R by omega,pow_mul]
      norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
      push_cast
      have hc : (R + 1 : ℝ) ≤ (R + 1 : ℝ) ^ 2 := by nlinarith
      calc
        _ = (R + 1 : ℝ) * ((4 : ℝ) ^ R * V ^ (2*p+u)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (pow_nonneg hV _))
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq (hsquare.trans hbig) (by positivity))
  change V ^ p * S ≤ (R + 1 : ℝ) *
    min (A ^ u * x ^ (2*p)) ((2 : ℝ) ^ R * x ^ (2*p+u))
  by_cases hmin : A ^ u * x ^ (2*p) ≤ (2 : ℝ) ^ R * x ^ (2*p+u)
  · rw [min_eq_left hmin]
    exact hleft.trans (le_mul_of_one_le_left (by positivity) hcount)
  · rw [min_eq_right (le_of_not_ge hmin)]
    exact hright

end EllipsoidFitting.Graph.ProperOrbitCoefficientMass

end

/-! ## `orbit_deficit_allocation` -/

section

/-!
# Actual proper coefficient fibers fit the sharp deficit radius

This applies the exact orbit-weighted coefficient mass to the integer-power
allocation, retaining geometric slack for the full deficit sum. Only the
external decoder metadata mass H remains an input. This theorem does not
assert that the complete overlap expansion has already been encoded.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.ProperOrbitCoefficientMass
open Quantitative ProperRecursion NonnegativeMoments K2ScalarEnvelope

theorem actual_coefficient_fiber_le_geometric_radius
    (f : DerivationTree →₀ ℝ) (hf : Separated f)
    {γ A d h H E : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 f ≤ A)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hH0 : 0 ≤ H) (hmetadata : (4*h)^100 ≤ d)
    {T Dv p u δ R : ℕ} (hT : 3*T ≤ Dv) (hR : R ≤ 28*T*δ)
    (hH : H * (R+1 : ℝ) ≤ h^δ)
    (hnoise : (3 : ℝ)^(3*Dv) / Real.sqrt d ≤ E) :
    (H / d^δ) * (leadingVariance γ f ^ p *
      (∑ w ∈ CostConstrainedWords.supportedWordsWithinCost f u R, discountedWord γ f w)) ≤
      (1/4 : ℝ)^δ * (2 * Real.sqrt (leadingVariance γ f) + E*A)^(2*p+u) := by
  have hmass := supported_joint_paired_sum_le_cost_two_min f hf hγ0 hγ1 hA hL1 p u R
  have hcoef : 0 ≤ H / d^δ := div_nonneg hH0 (pow_nonneg (zero_le_one.trans hd) _)
  have hbound := homogeneous_cost_two_min_bound_geometric hd hh hmetadata hT
    (by omega : u ≤ 2*p+u) hR hA (Real.sqrt_nonneg (leadingVariance γ f)) hH hnoise
  have hexp : 2*p+u-u = 2*p := by omega
  rw [hexp] at hbound
  calc
    _ ≤ (H / d^δ) * ((R+1 : ℝ) *
        min (A^u * Real.sqrt (leadingVariance γ f)^(2*p))
          ((2 : ℝ)^R * Real.sqrt (leadingVariance γ f)^(2*p+u))) :=
      mul_le_mul_of_nonneg_left hmass hcoef
    _ = (H*(R+1 : ℝ) / d^δ) *
        min (A^u * Real.sqrt (leadingVariance γ f)^(2*p))
          ((2 : ℝ)^R * Real.sqrt (leadingVariance γ f)^(2*p+u)) := by ring
    _ ≤ _ := hbound

end EllipsoidFitting.Graph.ProperOrbitCoefficientMass

end
