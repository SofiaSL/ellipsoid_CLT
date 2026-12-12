import graph.polynomial.spectral_escape
import graph.reference.marked_polynomial_mass
import quantitative.polynomial
import graph.regular.component_partition
import graph.polynomial.collision.critical_fourth
import graph.critical.repeated_circle_completion
import graph.fixed.word
import graph.polynomial.horizontal.chain

/-!
# Chain pairs

This module collects the following parts, each in its own section:

- `log_budget`: Summing the horizontal fourth moment at a logarithmic individual tree cutoff
- `partner`: The common induced Fourier graph of two blocks in a surviving Wick term
- `chain_deficit`: Dimension deficit after gluing consecutive factors into horizontal chains
- `chain_layout`: Exceptional quotient incidences in the native four-copy horizontal layout
- `chain_pairs`: Exact matching of regular Fourier components of the eight horizontal graphs
-/

/-! ## `log_budget` -/

section

/-! # Summing the horizontal fourth moment at a logarithmic individual tree cutoff -/

open Filter Topology Asymptotics
open scoped BigOperators
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Maximum cost of an individual tree in the part controlled by the marked count. -/
noncomputable def horizontalLogCutoff (d : ℕ) : ℕ := ⌊Real.log (d:ℝ)/1024⌋₊

local notation "J" => polynomialEscapeLength polynomialDegree
local notation "T" => horizontalLogCutoff

/-- The per-deficit cost from all marks, word positions, and unmatched trees. -/
noncomputable def horizontalLogCountBase (d : ℕ) : ℝ :=
  referenceMarkedMassConstant * 3^17 * (3*(T d:ℝ)+2)^55 * ((J d:ℝ)+3)^23 *
    2^(28*T d)

theorem horizontal_log_budget : ∀ᶠ d : ℕ in atTop,
    horizontalLogCountBase d ≤ (d:ℝ)^(1/3:ℝ) ∧ (J d:ℝ)+3 ≤ (d:ℝ)^levelExponent := by
  let C := referenceMarkedMassConstant * 3^17
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/100000)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound (by norm_num : (0:ℝ)<1), hlarge.eventually_ge_atTop (max 500000 C),
    eventually_ge_atTop (1:ℕ)] with d hlogd hmax hd
  let x := (d:ℝ)^polynomialExponent
  let y := (d:ℝ)^(1/100000:ℝ)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ)< d := zero_lt_one.trans_le hd1
  have hL0 := Real.log_nonneg hd1
  have hL : Real.log (d:ℝ) ≤ y := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg hL0,
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _),one_mul] using hlogd
  have hC : C ≤ y := (le_max_right _ _).trans hmax
  have h1000 : 500000 ≤ y := (le_max_left _ _).trans hmax
  have hy : 1 ≤ y := by linarith
  have hx : 1 ≤ x := Real.one_le_rpow hd1 (by norm_num)
  have hlog' : Real.log ((d:ℝ)+1) ≤ 2*y := by
    have h := Real.log_le_log (by positivity : 0<(d:ℝ)+1) (show (d:ℝ)+1 ≤ 2*d by linarith)
    rw [Real.log_mul (by norm_num) hd0.ne'] at h
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hL,hy]
  have hk : (polynomialDegree d:ℝ) ≤ 2048*x := (polynomialDegree.bounds hd).2
  have hlog0 := Real.log_nonneg (show 1 ≤ (d:ℝ)+1 by linarith)
  have hJ : (J d:ℝ)+3 ≤ x*y*y := by
    have hu := mul_le_mul (show 12*(polynomialDegree d:ℝ)+2 ≤ 24578*x by linarith)
      (show 2+8*Real.log ((d:ℝ)+1) ≤ 18*y by linarith) (by linarith only [hlog0]) (by linarith only [hx])
    have hxy := one_le_mul_of_one_le_of_one_le hx hy
    nlinarith only [polynomialEscapeLength_le polynomialDegree d,hu,hxy,
      mul_le_mul_of_nonneg_left h1000 (zero_le_one.trans hxy)]
  have hJ' : (J d:ℝ)+3 ≤ (d:ℝ)^levelExponent := by
    apply hJ.trans_eq
    dsimp only [x,y]
    rw [←Real.rpow_add hd0, ←Real.rpow_add hd0]
    rfl
  refine ⟨?_,hJ'⟩
  have hT : (T d:ℝ) ≤ Real.log d/1024 := Nat.floor_le (by positivity)
  have hD : 3*(T d:ℝ)+2 ≤ y := by linarith
  have hexp : (2:ℝ)^(28*T d) ≤ (d:ℝ)^(1/24:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hd0 _)).mp
    rw [Real.log_pow,Real.log_rpow hd0]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) (T d)),hT,hL0]
  have h := mul_le_mul (mul_le_mul (mul_le_mul hC (pow_le_pow_left₀ (by positivity) hD 55)
    (by positivity) (by dsimp only [y]; positivity)) (pow_le_pow_left₀ (by positivity) hJ' 23)
    (by positivity) (by dsimp only [y]; positivity)) hexp (by positivity)
    (by dsimp only [y]; positivity)
  apply h.trans
  dsimp only [y]
  rw [←Real.rpow_natCast ((d:ℝ)^(1/100000:ℝ)),←Real.rpow_mul hd0.le,
    ←Real.rpow_natCast ((d:ℝ)^levelExponent),←Real.rpow_mul hd0.le,
    ←Real.rpow_add hd0,←Real.rpow_add hd0,←Real.rpow_add hd0]
  apply Real.rpow_le_rpow_of_exponent_le hd1
  norm_num [levelExponent, polynomialExponent, polynomialRoot]

/-- With the geometric penalty charged only to unpaired trees, all remaining
local vertex powers fit even at the original polynomial tree-size cutoff. -/
theorem horizontal_unpaired_budget : ∀ᶠ d : ℕ in atTop,
    referenceMarkedMassConstant * 3^17 * (3*(polynomialWitness.size d:ℝ)+2)^55 *
      ((J d:ℝ)+3)^23 * 2^(T d) ≤ (d:ℝ)^(2/5:ℝ) := by
  let C := referenceMarkedMassConstant*3^17
  let A := 6144*polynomialSizeCutoff+5
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/33000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [horizontal_log_budget,hlarge.eventually_ge_atTop (max A C),
    eventually_ge_atTop (1:ℕ)] with d hj hc hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ)< d := zero_lt_one.trans_le hd1
  have hA : A ≤ (d:ℝ)^(1/33000:ℝ) := (le_max_left _ _).trans hc
  have hC : C ≤ (d:ℝ)^(1/33000:ℝ) := (le_max_right _ _).trans hc
  have hS' := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (polynomialDegree d)).2
  change (polynomialWitness.size d:ℝ) ≤ polynomialSizeCutoff*(polynomialDegree d:ℝ)+1 at hS'
  have hp : 0 ≤ polynomialSizeCutoff := by norm_num [polynomialSizeCutoff]
  have hS : 3*(polynomialWitness.size d:ℝ)+2 ≤ (d:ℝ)^sizeExponent := by
    calc
      _ ≤ A*(d:ℝ)^polynomialExponent := by
        dsimp only [A]
        nlinarith only [hS', mul_le_mul_of_nonneg_left (polynomialDegree.bounds hd).2 hp,
          Real.one_le_rpow hd1 polynomialExponent_pos.le]
      _ ≤ (d:ℝ)^(1/33000:ℝ)*(d:ℝ)^polynomialExponent := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hdp.le _)
      _ = _ := by rw [←Real.rpow_add hdp]; rfl
  have hlog := Real.log_nonneg hd1
  have hT : (T d:ℝ) ≤ Real.log d/1024 := Nat.floor_le (by positivity)
  have htwo : (2:ℝ)^T d ≤ (d:ℝ)^(1/1024:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hdp _)).mp
    rw [Real.log_pow,Real.log_rpow hdp]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) (T d)),hT]
  have h := mul_le_mul (mul_le_mul (mul_le_mul hC (pow_le_pow_left₀ (by positivity) hS 55)
    (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hj.2 23)
    (by positivity) (by positivity)) htwo (by positivity) (by positivity)
  apply h.trans
  rw [←Real.rpow_natCast ((d:ℝ)^sizeExponent),←Real.rpow_mul hdp.le,
    ←Real.rpow_natCast ((d:ℝ)^levelExponent),←Real.rpow_mul hdp.le,
    ←Real.rpow_add hdp,←Real.rpow_add hdp,←Real.rpow_add hdp]
  apply Real.rpow_le_rpow_of_exponent_le hd1
  norm_num [sizeExponent, levelExponent, polynomialExponent, polynomialRoot]

/-- The marked counting bound decays geometrically beyond the mandatory
two-dimensional loss, uniformly in the number of trees and their local cutoff. -/
theorem horizontal_stratum_le_of_budget {a : ℝ} {d V n j t z u : ℕ} (hd : 0< d) (hz : 2≤ z) (hn : n≤ j) (hu : u≤ t*z)
    (hb : referenceMarkedMassConstant * 3^17 * ((V:ℝ)+1)^55 * ((j:ℝ)+3)^23 * 2^t ≤ (d:ℝ)^a)
    (hhalf : (d:ℝ)^(a-1) ≤ 1/2) :
    (d:ℝ)*referenceMarkedMassConstant^z*((V:ℝ)+1)^(55*z)*((n:ℝ)+3)^(23*z)*
      ((2:ℝ)+1)^(4*2+10*(z-2)+6)*2^u/(d:ℝ)^z ≤ (d:ℝ)^(2*a-1)*(1/2:ℝ)^(z-2) := by
  let B := referenceMarkedMassConstant * 3^17 * ((V:ℝ)+1)^55 * ((j:ℝ)+3)^23 * 2^t
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq : ((2:ℝ)+1)^(4*2+10*(z-2)+6) ≤ (3^17:ℝ)^z := by
    rw [←pow_mul]
    norm_num only
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hn' : (n:ℝ)+3 ≤ (j:ℝ)+3 := by exact_mod_cast Nat.add_le_add_right hn 3
  have hbase0 : 0 ≤ referenceMarkedMassConstant := zero_le_one.trans referenceMarkedMassConstant_one_le
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu
  have hr : B/(d:ℝ) ≤ (d:ℝ)^(a-1) := by
    apply (div_le_iff₀ hd0).mpr
    rw [←Real.rpow_add_one hd0.ne',sub_add_cancel]
    exact hb
  have hnon : 0 ≤ B/(d:ℝ) := by dsimp only [B]; positivity
  calc
    _ ≤ (d:ℝ)*referenceMarkedMassConstant^z*((V:ℝ)+1)^(55*z)*((j:ℝ)+3)^(23*z)*
        (3^17:ℝ)^z*2^(t*z)/(d:ℝ)^z := by gcongr
    _ = (d:ℝ)*(B/(d:ℝ))^z := by dsimp only [B]; simp only [div_pow,mul_pow,pow_mul]; ring
    _ ≤ (d:ℝ)*((d:ℝ)^(a-1))^z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hr z) hd0.le
    _ = (d:ℝ)^(2*a-1)*((d:ℝ)^(a-1))^(z-2) := by
      conv_lhs => rw [show z = 2+(z-2) by omega, pow_add, ←mul_assoc]
      congr 1
      rw [←Real.rpow_natCast, ←Real.rpow_mul hd0.le, mul_comm, ←Real.rpow_add_one hd0.ne']
      congr 1
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hd0.le _) hhalf _)
      (Real.rpow_nonneg hd0.le _)

theorem horizontal_stratum_le {d V n j t z u : ℕ} (hd : 0< d) (hz : 2≤ z) (hn : n≤ j) (hu : u≤ t*z)
    (hb : referenceMarkedMassConstant * 3^17 * ((V:ℝ)+1)^55 * ((j:ℝ)+3)^23 * 2^t ≤ (d:ℝ)^(1/3:ℝ))
    (hhalf : (d:ℝ)^(-(2/3):ℝ) ≤ 1/2) :
    (d:ℝ)*referenceMarkedMassConstant^z*((V:ℝ)+1)^(55*z)*((n:ℝ)+3)^(23*z)*
      ((2:ℝ)+1)^(4*2+10*(z-2)+6)*2^u/(d:ℝ)^z ≤ (d:ℝ)^(-(1/3):ℝ)*(1/2:ℝ)^(z-2) := by
  simpa only [show (1/3:ℝ)-1 = -(2/3) by norm_num,
    show 2*(1/3:ℝ)-1 = -(1/3) by norm_num] using
    horizontal_stratum_le_of_budget (a := 1/3) hd hz hn hu hb
      (by simpa only [show (1/3:ℝ)-1 = -(2/3) by norm_num] using hhalf)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `partner` -/

section

/-! # The common induced Fourier graph of two blocks in a surviving Wick term

The vertices shared exclusively by a fixed pair of blocks have canonical
coordinates given by their quotient classes. Hermite orthogonality identifies
the full index matrix on these coordinates. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative

private abbrev PairFiber {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (r : Setoid (Σ i, α i)) (i j : Fin k) :=
  {a : α i // appearanceBlocks r Sigma.fst (Quotient.mk r ⟨i,a⟩) = {i,j}}

/-- In either block each shared quotient class has a unique local representative. -/
private noncomputable def pairClassEquiv {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (r : Setoid (Σ i, α i)) (hinj : ∀ i, Function.Injective (fun a : α i => Quotient.mk r ⟨i,a⟩))
    (i j : Fin k) :
    PairFiber r i j ≃ {a : Quotient r // appearanceBlocks r Sigma.fst a = {i,j}} := by
  let g : PairFiber r i j → {a : Quotient r // appearanceBlocks r Sigma.fst a = {i,j}} :=
    fun a => ⟨Quotient.mk r ⟨i,a.val⟩,a.property⟩
  apply Equiv.ofBijective g
  constructor
  · intro a b hab
    exact Subtype.ext (hinj i (congrArg Subtype.val hab))
  · rintro ⟨a,ha⟩
    have hi : i ∈ appearanceBlocks r Sigma.fst a := by rw [ha]; simp
    obtain ⟨⟨b,x⟩,hb,hx⟩ := (mem_appearanceBlocks_iff _ _ _ _).mp hi
    change b=i at hb
    subst b
    exact ⟨⟨x,by rw [hx,ha]⟩, Subtype.ext hx⟩

private noncomputable def pairFiberEquiv {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (r : Setoid (Σ i, α i)) (hinj : ∀ i, Function.Injective (fun a : α i => Quotient.mk r ⟨i,a⟩))
    (i j : Fin k) : PairFiber r i j ≃ PairFiber r j i :=
  (pairClassEquiv r hinj i j).trans ((Equiv.subtypeEquivRight
    (fun a => by rw [Finset.pair_comm i j])).trans (pairClassEquiv r hinj j i).symm)

private theorem pairFiberEquiv_class {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (r : Setoid (Σ i, α i)) (hinj : ∀ i, Function.Injective (fun a : α i => Quotient.mk r ⟨i,a⟩))
    (i j : Fin k) (a : PairFiber r i j) :
    Quotient.mk r ⟨j,(pairFiberEquiv r hinj i j a).val⟩ = Quotient.mk r ⟨i,a.val⟩ := by
  let e := pairClassEquiv r hinj j i
  let q : {a : Quotient r // appearanceBlocks r Sigma.fst a = {j,i}} :=
    ⟨Quotient.mk r ⟨i,a.val⟩,by rw [a.property,Finset.pair_comm]⟩
  exact congrArg Subtype.val (e.apply_symm_apply q)

variable {k : ℕ} {τ : Fin k → BipartiteShape}

/-- Rows and columns whose only two appearances are in the specified blocks. -/
abbrev PairRows (p : TraceOverlapPattern τ) (i j : Fin k) := PairFiber p.square i j

abbrev PairColumns (p : TraceOverlapPattern τ) (i j : Fin k) := PairFiber p.circle i j

/-- The shared row and column fibers in opposite block order are isomorphic
as weighted bipartite graphs, entry by entry. -/
theorem induced_pair_graph_iso (d : ℕ) (p : TraceOverlapPattern τ)
    (hind : ∀ b a c, (τ b).index a c ≤ 2) (hm : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j) :
    ∃ (rows : PairRows p i j ≃ PairRows p j i) (cols : PairColumns p i j ≃ PairColumns p j i),
      (∀ a, Quotient.mk p.square ⟨j,(rows a).val⟩ = Quotient.mk p.square ⟨i,a.val⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j,(cols c).val⟩ = Quotient.mk p.circle ⟨i,c.val⟩) ∧
      ∀ a c, (τ i).index a.val c.val = (τ j).index (rows a).val (cols c).val := by
  have hs (b : Fin k) : Function.Injective (fun a : Fin (τ b).squares => Quotient.mk p.square ⟨b,a⟩) :=
    fun _ _ h => p.square_injective b _ _ (Quotient.exact h)
  have hc (b : Fin k) : Function.Injective (fun c : Fin (τ b).circles => Quotient.mk p.circle ⟨b,c⟩) :=
    fun _ _ h => p.circle_injective b _ _ (Quotient.exact h)
  let R := pairFiberEquiv p.square hs i j
  let C := pairFiberEquiv p.circle hc i j
  have hR := pairFiberEquiv_class p.square hs i j
  have hC := pairFiberEquiv_class p.circle hc i j
  exact ⟨R,C,hR,hC,fun a c => twoBlock_coordinate_index_eq d p hind hm i j hij _ _ _ _ (hR a) (hC c)
    (fun b row _ he _ => square_class_exclusive_of_appearance_pair p i j a.val a.property b row he)⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `chain_deficit` -/

section

/-! # Dimension deficit after gluing consecutive factors into horizontal chains

Each group owns one occurrence of each square or circle label it uses.
At a trace boundary inside a group the right circle has an existing
representative at the following left circle. Thus the number of distinct
circle incidences loses the entire interior trace-length term. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative CorePhysical

variable {O Q G : Type} [Fintype O] [Fintype Q] [Fintype G]

/-- Groups that contain the given quotient vertex. -/
noncomputable def vertexGroups (q : O → Q) (g : O → G) (z : Q) : Finset G :=
  (Finset.univ.filter (fun x => q x = z)).image g

omit [Fintype Q] [Fintype G] in
theorem mem_vertexGroups (q : O → Q) (g : O → G) (z : Q) (a : G) :
    a ∈ vertexGroups q g z ↔ ∃ x, q x = z ∧ g x = a := by simp [vertexGroups]

omit [Fintype G] in
private theorem groupCount_le_cover (q : O → Q) (g : O → G) (s : Finset O)
    (hc : ∀ x, ∃ y ∈ s, q y = q x ∧ g y = g x) :
    ∑ z, (vertexGroups q g z).card ≤ s.card := by
  let V := Σ z, vertexGroups q g z
  let f : s → V := fun x => ⟨q x, g x, (mem_vertexGroups ..).mpr ⟨x,rfl,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨z,a,ha⟩
    obtain ⟨x,rfl,rfl⟩ := (mem_vertexGroups ..).mp ha
    obtain ⟨y,hy,hq,hg⟩ := hc x
    exact ⟨⟨y,hy⟩,Sigma.ext hq (by
      exact Subtype.heq_iff_coe_eq (by
        change ∀ t, t ∈ vertexGroups q g (q y) ↔ t ∈ vertexGroups q g (q x)
        simp only [hq,iff_self,implies_true]) |>.2 hg)⟩
  simpa only [V,Fintype.card_sigma,Fintype.card_coe] using Fintype.card_le_of_surjective f hf

/-- Count incidences with vertices present in at least three distinct groups. -/
noncomputable def exceptionalGroupCount (q : O → Q) (g : O → G) : ℕ :=
  ∑ z, if 3 ≤ (vertexGroups q g z).card then (vertexGroups q g z).card else 0

omit [Fintype G] in
private theorem exceptionalGroupCount_budget (q : O → Q) (g : O → G)
    (hr : ∀ z, 2 ≤ (vertexGroups q g z).card) :
    exceptionalGroupCount q g + 6*Fintype.card Q ≤ 3*(∑ z, (vertexGroups q g z).card) := by
  unfold exceptionalGroupCount
  rw [←show (∑ _z : Q, 6) = 6*Fintype.card Q by simp [Nat.mul_comm],
    ←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => by split_ifs <;> have := hr z <;> omega

variable {k : ℕ} {ts : Fin k → DerivationTree}

noncomputable def groupChanges {A : Type} (g : Fin k → A) : Finset (Fin k) :=
  Finset.univ.filter (fun i => g i ≠ g (nextIndex i))

private theorem circleCount_le_groupChanges {A : Type} [Fintype A] (g : Fin k → A)
    (p : TraceOverlapPattern (Shapes ts)) :
    ∑ z, (vertexGroups (Quotient.mk p.circle) (fun x => g x.1) z).card ≤
      2*(∑ i, (ts i).cost) + (groupChanges g).card := by
  let keep := Finset.univ.filter (fun x : CircleOccurrence (Shapes ts) =>
    x.2 ≠ (Shapes ts x.1).right ∨ x.1 ∈ groupChanges g)
  have h := groupCount_le_cover (Quotient.mk p.circle) (fun x => g x.1) keep (by
    rintro ⟨i,c⟩
    by_cases h : c ≠ (Shapes ts i).right ∨ i ∈ groupChanges g
    · exact ⟨⟨i,c⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl,rfl⟩
    · obtain ⟨hR,hg⟩ := not_or.mp h
      have he := of_not_not hR
      subst c
      refine ⟨⟨nextIndex i,(Shapes ts (nextIndex i)).left⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Or.inl ?_⟩,(Quotient.sound (p.trace_boundary i)).symm,?_⟩
      · intro hbad
        have he : (0:ℕ) = 1 := congrArg Fin.val hbad
        omega
      · by_contra hne
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hne⟩))
  apply h.trans
  have hcard : keep.card =
      ∑ i, ((Finset.univ : Finset (Fin (Shapes ts i).circles)).filter
        (fun v => v ≠ (Shapes ts i).right ∨ i ∈ groupChanges g)).card := by
    simp only [keep,Finset.card_filter,Fintype.sum_sigma]
  rw [hcard]
  have point (i : Fin k) : ((Finset.univ : Finset (Fin (Shapes ts i).circles)).filter
        (fun v => v ≠ (Shapes ts i).right ∨ i ∈ groupChanges g)).card =
      2*(ts i).cost + (if i ∈ groupChanges g then 1 else 0) := by
    by_cases hi : i ∈ groupChanges g
    · simp only [hi,or_true,Finset.filter_true,Finset.card_univ,Fintype.card_fin,ite_true]
      exact Cactus.encode_circles (ts i)
    · simp only [hi,or_false,ite_false,Nat.add_zero]
      rw [Finset.filter_ne',Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [Finset.card_univ,Fintype.card_fin]
      change (Cactus.encode (ts i)).toShape.circles-1 = _
      rw [Cactus.encode_circles]
      omega
  simp_rw [point]
  simp [Finset.sum_add_distrib,Finset.mul_sum]

/-- A nonzero Wick coordinate must leave any group that is injective on rows. -/
theorem two_group_appearances {A : Type} [Fintype A] (g : Fin k → A)
    (p : TraceOverlapPattern (Shapes ts)) (d : ℕ) (hm : overlapMoment d p ≠ 0)
    (hrow : ∀ (x y : SquareOccurrence (Shapes ts)), g x.1 = g y.1 → p.square.r x y → x=y) :
    (∀ z, 2 ≤ (vertexGroups (Quotient.mk p.square) (fun x => g x.1) z).card) ∧
    (∀ z, 2 ≤ (vertexGroups (Quotient.mk p.circle) (fun x => g x.1) z).card) := by
  have hg (i : Fin k) (a : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
      (ha : 0 < (Shapes ts i).index a c) :
      ∃ j, g j ≠ g i ∧ (g j ∈ vertexGroups (Quotient.mk p.square) (fun x => g x.1) (Quotient.mk _ ⟨i,a⟩)) ∧
        g j ∈ vertexGroups (Quotient.mk p.circle) (fun x => g x.1) (Quotient.mk _ ⟨i,c⟩) := by
    obtain ⟨j,hj,b,v,_,hs,hc⟩ := active_coordinate_repeats d p (fun t => Cactus.encode_index_le_two (ts t)) hm i a c ha
    exact ⟨j,fun he => hj (congrArg Sigma.fst (hrow _ _ he (Quotient.exact hs))),
      (mem_vertexGroups ..).mpr ⟨⟨j,b⟩,hs,rfl⟩,(mem_vertexGroups ..).mpr ⟨⟨j,v⟩,hc,rfl⟩⟩
  constructor
  · intro z
    induction z using Quotient.inductionOn with
    | _ x =>
      obtain ⟨i,a⟩ := x
      have hb : (∑ c, (Shapes ts i).index a c) = 4 := Cactus.encode_row_sum (ts i) a
      obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ c, (Shapes ts i).index a c) ≠ 0 by omega)
      obtain ⟨j,hj,hs,_⟩ := hg i a c (Nat.pos_of_ne_zero hc)
      exact two_le_card_of_mem_ne hs ((mem_vertexGroups ..).mpr ⟨⟨i,a⟩,rfl,rfl⟩) hj
  · intro z
    induction z using Quotient.inductionOn with
    | _ x =>
      obtain ⟨i,c⟩ := x
      have hb := encoded_circle_column_sum ts i c
      have hn : (∑ a, (Shapes ts i).index a c) ≠ 0 := by rw [hb]; split_ifs <;> decide
      obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      obtain ⟨j,hj,_,hc⟩ := hg i a c (Nat.pos_of_ne_zero ha)
      exact two_le_card_of_mem_ne hc ((mem_vertexGroups ..).mpr ⟨⟨i,c⟩,rfl,rfl⟩) hj

/-- Every occurrence in a triple-or-larger group class is paid at once.
Only boundaries between different groups enter the cost. -/
theorem chain_group_deficit {A : Type} [Fintype A] (g : Fin k → A)
    (p : TraceOverlapPattern (Shapes ts)) (d : ℕ) (hm : overlapMoment d p ≠ 0)
    (hrow : ∀ (x y : SquareOccurrence (Shapes ts)), g x.1 = g y.1 → p.square.r x y → x=y) :
    (2*(exceptionalGroupCount (Quotient.mk p.square) (fun x => g x.1) : ℤ) +
      exceptionalGroupCount (Quotient.mk p.circle) (fun x => g x.1)) ≤
      3*(2*dimensionDeficit ts p + (groupChanges g).card - 2) := by
  obtain ⟨hs,hc⟩ := two_group_appearances g p d hm hrow
  have h₁ := exceptionalGroupCount_budget _ _ hs
  have h₂ := exceptionalGroupCount_budget _ _ hc
  have hR := groupCount_le_cover (Quotient.mk p.square) (fun x => g x.1) Finset.univ
    (fun x => ⟨x,Finset.mem_univ _,rfl,rfl⟩)
  rw [Finset.card_univ,←Nat.card_eq_fintype_card,square_occurrence_card_eq_total_cost] at hR
  have hC := circleCount_le_groupChanges g p
  simp only [←Nat.card_eq_fintype_card] at h₁ h₂
  unfold dimensionDeficit
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `chain_layout` -/

section

/-! # Exceptional quotient incidences in the native four-copy horizontal layout

The chronological word changes between a source and its full tail at most
twice per copy. Row injectivity and the dimension deficit therefore bound all
exceptional incidences independently of the number and sizes of the trees. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
theorem successor_in_copy {c n : ℕ} (i : Fin c) (j : Fin (n+2)) (hj : j.val+1< n+2) :
    nextIndex (finProdFinEquiv (i,j)) = finProdFinEquiv (i,(⟨j.val+1,hj⟩ : Fin (n+2))) := by
  apply Fin.ext
  change (j.val+(n+2)*i.val+1)%(c*(n+2)) = j.val+1+(n+2)*i.val
  rw [Nat.mod_eq_of_lt]
  · omega
  · have hi := Nat.mul_le_mul_right (n+2) i.isLt
    rw [Nat.succ_mul] at hi
    rw [Nat.mul_comm (n+2) i.val]
    omega

/-- At most two chronological transitions occur in each copy, including
its boundary with the next copy and the unique interior source-tail interface. -/
theorem horizontalChainGroup_changes {c n : ℕ} (flip : Fin c → Bool) :
    (groupChanges (horizontalChainGroup (n:=n) flip)).card ≤ 2*c := by
  let edge (x : Fin c × Bool) : Fin (c*(n+2)) :=
    finProdFinEquiv (x.1,
      if x.2 then Fin.last (n+1) else if flip x.1 then ⟨n,by omega⟩ else 0)
  have hsub : groupChanges (horizontalChainGroup (n:=n) flip) ⊆ Finset.univ.image edge := by
    intro a ha
    have hh : horizontalChainGroup flip a ≠ horizontalChainGroup flip (nextIndex a) := by
      simpa only [groupChanges,Finset.mem_filter,Finset.mem_univ,true_and] using ha
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    by_cases hlast : j.val = n+1
    · refine Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,?_⟩
      have he : j=Fin.last (n+1) := Fin.ext hlast
      simp [edge,he]
    have hj : j.val+1 < n+2 := by have := j.isLt; omega
    let z : Fin (n+2) := ⟨j.val+1,hj⟩
    rw [successor_in_copy i j hj] at hh
    unfold horizontalChainGroup at hh
    simp only [Equiv.symm_apply_apply] at hh
    refine Finset.mem_image.mpr ⟨(i,false),Finset.mem_univ _,?_⟩
    change finProdFinEquiv (i, if flip i then ⟨n,by omega⟩ else 0) = finProdFinEquiv (i,j)
    congr 2
    cases hflip : flip i
    · simp only [hflip,Bool.false_eq_true,ite_false] at hh ⊢
      by_contra he
      have hz : z ≠ 0 := fun h => by have := congrArg Fin.val h; change j.val+1=0 at this; omega
      exact hh (by simp [Ne.symm he, show (⟨j.val+1,hj⟩ : Fin (n+2)) ≠ 0 from hz])
    · simp only [hflip,ite_true] at hh ⊢
      apply Fin.ext
      by_contra he
      change n ≠ j.val at he
      have hkeep : j.rev ≠ 0 := fun h => by
        have hh := congrArg Fin.val h; change n+2-(j.val+1)=0 at hh; omega
      have hnext : z.rev ≠ 0 := fun h => by
        have hh := congrArg Fin.val h; change n+2-(j.val+1+1)=0 at hh; omega
      exact hh (by simp [hkeep,show (⟨j.val+1,hj⟩ : Fin (n+2)).rev ≠ 0 from hnext])
  calc
    _ ≤ (Finset.univ.image edge).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin c × Bool)).card := Finset.card_image_le
    _ = 2*c := by simp [Nat.mul_comm]


namespace CorePhysical
open Quantitative ActualMixedCollision _root_.EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments

/-- In a nonzero native horizontal fourth-moment summand, all square and
circle incidences shared by three or more source/tail groups consume at
most six times the dimension deficit plus eighteen. -/
theorem collisionFourthTerm_exceptional_group_bound {n d m : ℕ} (hd : 0< d) {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (h : collisionFourthTerm d m C X ≠ 0) :
    let g := horizontalChainGroup (n:=n) (alternatingFlip 2)
    (2*(exceptionalGroupCount (Quotient.mk X.pattern.square) (fun x => g x.1) : ℤ) +
      exceptionalGroupCount (Quotient.mk X.pattern.circle) (fun x => g x.1)) ≤
      6*dimensionDeficit X.trees X.pattern + 18 := by
  intro g
  dsimp only [collisionFourthTerm] at h
  split_ifs at h with hs
  · have he := chain_group_deficit (ts:=X.trees) g X.pattern d (overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness)
      (fun x y hg hr => recoveredPatternSector_chain_row hs.1 x y hg (Quotient.sound hr))
    have hchanges : (groupChanges g).card ≤ 8 := horizontalChainGroup_changes (alternatingFlip 2)
    apply he.trans
    omega
  · exact False.elim (h rfl)

end CorePhysical
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `chain_pairs` -/

section

/-! # Exact matching of regular Fourier components of the eight horizontal graphs

In any surviving sector, a Wick mate has a different source-or-tail group.
The two appearances of a regular row or column therefore determine the other
group along every incident slot. After the exceptional vertices are cut, all
vertices of a connected component have the same pair of groups. Their
Fourier multiplicities agree at every coordinate in the two groups. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision

variable {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree} {flip centered : Fin c → Bool}
variable {p : TraceOverlapPattern (CorePhysical.Shapes ts)}

abbrev ChainVertex (p : TraceOverlapPattern (CorePhysical.Shapes ts)) :=
  Quotient p.square ⊕ Quotient p.circle

abbrev chainRow (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :=
  Quotient.mk p.square ⟨a.1.1,a.1.2.1⟩
abbrev chainColumn (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :=
  Quotient.mk p.circle ⟨a.1.1,a.1.2.2⟩

noncomputable def chainVertexGroups (flip : Fin c → Bool) :
    ChainVertex p → Finset (Fin c × Bool)
  | .inl s => vertexGroups (Quotient.mk p.square) (fun a => horizontalChainGroup flip a.1) s
  | .inr t => vertexGroups (Quotient.mk p.circle) (fun a => horizontalChainGroup flip a.1) t

abbrev chainSlotGroup (flip : Fin c → Bool) (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :=
  horizontalChainGroup flip a.1.1

private theorem slot_groups (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :
    chainSlotGroup flip a ∈ chainVertexGroups flip (.inl (chainRow (p:=p) a)) ∧
      chainSlotGroup flip a ∈ chainVertexGroups flip (.inr (chainColumn (p:=p) a)) :=
  ⟨(mem_vertexGroups ..).mpr ⟨_,rfl,rfl⟩,(mem_vertexGroups ..).mpr ⟨_,rfl,rfl⟩⟩

/-- Either regular endpoint determines the partner of the entire slot. -/
theorem chainSlot_regular_groups (h : recoveredPatternSector ts centered flip p)
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (CorePhysical.Shapes ts))
    (v : ChainVertex p) (hv : v = .inl (chainRow a) ∨ v = .inr (chainColumn a))
    (hreg : (chainVertexGroups flip v).card ≤ 2) :
    chainVertexGroups flip v = {chainSlotGroup flip a, chainSlotGroup flip (W.mate a)} := by
  have hm := recoveredPatternSector_mate_group_ne h W a
  have hp := slot_groups (p:=p) (flip:=flip) a
  have hp' := slot_groups (p:=p) (flip:=flip) (W.mate a)
  have hs : chainRow (p:=p) (W.mate a) = chainRow a := W.mate_square_class a
  have hc : chainColumn (p:=p) (W.mate a) = chainColumn a := W.mate_circle_class a
  rw [hs,hc] at hp'
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · rcases hv with rfl | rfl
    · exact Finset.insert_subset hp.1 (Finset.singleton_subset_iff.mpr hp'.1)
    · exact Finset.insert_subset hp.2 (Finset.singleton_subset_iff.mpr hp'.2)
  · simpa only [Finset.card_pair (Ne.symm hm)] using hreg

/-- An active edge of the quotient graph away from exceptional vertices. -/
def ChainRegularStep (flip : Fin c → Bool) (x y : ChainVertex p) : Prop :=
  (chainVertexGroups flip x).card ≤ 2 ∧ (chainVertexGroups flip y).card ≤ 2 ∧
    ∃ a : FourierSlotOccurrence (CorePhysical.Shapes ts),
      (x = .inl (chainRow a) ∧ y = .inr (chainColumn a)) ∨
      (y = .inl (chainRow a) ∧ x = .inr (chainColumn a))

/-- Every vertex of a regular connected component belongs to the same groups.
This includes paths through the internal trace joins of an entire tail. -/
theorem chain_component_same_groups (h : recoveredPatternSector ts centered flip p)
    (W : OverlapWickWitness p) {x y : ChainVertex p}
    (hxy : Relation.ReflTransGen (ChainRegularStep flip) x y) :
    chainVertexGroups flip x = chainVertexGroups flip y := by
  induction hxy with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨hx,hy,a, h | h⟩ := hstep
    · exact ih.trans ((chainSlot_regular_groups ‹recoveredPatternSector ..› W a _ (Or.inl h.1) hx).trans
        (chainSlot_regular_groups ‹recoveredPatternSector ..› W a _ (Or.inr h.2) hy).symm)
    · exact ih.trans ((chainSlot_regular_groups ‹recoveredPatternSector ..› W a _ (Or.inr h.2) hx).trans
        (chainSlot_regular_groups ‹recoveredPatternSector ..› W a _ (Or.inl h.1) hy).symm)

/-- Actual Hermite slots over a fixed coordinate in a single source or complete tail. -/
abbrev ChainCoordinateSlots (flip : Fin c → Bool) (u : Fin c × Bool)
    (s : Quotient p.square) (t : Quotient p.circle) :=
  {a : FourierSlotOccurrence (CorePhysical.Shapes ts) //
    chainSlotGroup flip a = u ∧ chainRow (p:=p) a = s ∧ chainColumn (p:=p) a = t}

/-- The Wick matching itself gives the equivalence of multiplicities. A
regular row suffices even when the column belongs to more than two groups. -/
noncomputable def chain_coordinate_slot_equiv (h : recoveredPatternSector ts centered flip p)
    (W : OverlapWickWitness p) (u v : Fin c × Bool)
    (s : Quotient p.square) (t : Quotient p.circle)
    (hs : chainVertexGroups flip (.inl s : ChainVertex p) = {u,v}) :
    ChainCoordinateSlots flip u s t ≃ ChainCoordinateSlots flip v s t := by
  let send (a b : Fin c × Bool) (hs : chainVertexGroups flip (.inl s : ChainVertex p) = {a,b})
      (x : ChainCoordinateSlots flip a s t) : ChainCoordinateSlots flip b s t := by
    have hrow : chainRow (p:=p) (W.mate x.val) = s := (W.mate_square_class x.val).trans x.property.2.1
    have hcol : chainColumn (p:=p) (W.mate x.val) = t := (W.mate_circle_class x.val).trans x.property.2.2
    have hm := (slot_groups (p:=p) (flip:=flip) (W.mate x.val)).1
    rw [hrow,hs] at hm
    have hne : chainSlotGroup flip (W.mate x.val) ≠ a := by
      exact fun he => recoveredPatternSector_mate_group_ne h W x.val (he.trans x.property.1.symm)
    exact ⟨W.mate x.val, (Finset.mem_insert.mp hm).resolve_left hne |> Finset.mem_singleton.mp,hrow,hcol⟩
  have hs' : chainVertexGroups flip (.inl s : ChainVertex p) = {v,u} := hs.trans (Finset.pair_comm u v)
  exact ⟨send u v hs, send v u hs', fun x => Subtype.ext (W.mate_involutive x.val),
    fun x => Subtype.ext (W.mate_involutive x.val)⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
