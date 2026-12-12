import roadmap.critical_matrix_interface_fixed
import roadmap.identity_levels_low
import graph.middle.tail_envelope
import proof.geometric.word_combination

/-! # The second-chaos operator at separated exterior indices -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators NNReal ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T from roadmap.critical_nonback_geometry
open private Marks mkCount mkMode mkCoeff contractionCoeff labeled_wick_expansion from roadmap.critical_diagonal_two_columns
open private occupiedMask from roadmap.critical_occupied
open private naturals from roadmap.critical_occupied_leading_energy
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open private boundary_unit from roadmap.critical_single_column
open private TreeShape fixed_tree from roadmap.critical_interface_tree_mass
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep
open private rowAction from roadmap.critical_glue_row_structure_average
open private columnAction from roadmap.critical_glue_block_projection
open private left_row_perm from roadmap.critical_glue_row_structure_average
open private right_row_perm from roadmap.critical_glue_row_structure_average
open private permute_left from roadmap.critical_glue_fiber_unit_tail
open private permute_right from roadmap.critical_glue_fiber_unit_tail
open private permute_nonback from roadmap.critical_glue_fiber_unit_tail
open private permute_contacts from roadmap.critical_glue_fiber_unit_tail
open private row_perm_nonback from roadmap.critical_glue_row_structure_average
open EllipsoidFitting.Graph.CompressedLiftGram
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

noncomputable def matrixContractionSector (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (keep : PairRecord f d m → (Fin m → Fin d → ℕ) → Prop)
    (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑w∈Finset.univ.filter (fun w : PairRecord f d m × Marks m d =>
    ((P w.1 ∧ w.1.source=i ∧ w.1.target=j) ∧ ValidCellContractions w.1 (mkCount w.2)) ∧ keep w.1 (mkCount w.2)),
    a w.1.1 w.1.2.1*mkCoeff w.1 w.2*basis (naturals (mkMode w.1 w.2)) v

theorem matrixContractionSector_poly (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (keep : PairRecord f d m → (Fin m → Fin d → ℕ) → Prop) (i j : Fin d) :
    IsPolyFn (fun v => matrixContractionSector f a P keep v i j) :=
  IsPolyFn.sum _ (fun w _ => (basis_poly _).smul _)

/-- Complementary physical site conditions reconstruct the original matrix entry. -/
theorem matrixContractionSector_partition (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (keep : PairRecord f d m → (Fin m → Fin d → ℕ) → Prop) (v) (i j : Fin d) :
    pairSector f a P v i j=matrixContractionSector f a P keep v i j+
      matrixContractionSector f a P (fun z K => ¬keep z K) v i j := by
  simp only [matrixContractionSector,Finset.sum_filter,Fintype.sum_prod_type,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : P z ∧ z.source=i ∧ z.target=j
  · rw [ite_eq_left h,labeled_wick_expansion,Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : ValidCellContractions z (mkCount k) <;> by_cases he : keep z (mkCount k) <;> simp [h,hk,he,mul_assoc]
  · simp [h]

/-- The second-chaos mode at one sample row and two distinct exterior coordinates. -/
noncomputable def exteriorQuadraticMode (s : Fin m) (i j : Fin d) (r : Fin m) (c : Fin d) : Fin 5 :=
  if r=s ∧ (c=i ∨ c=j) then 1 else 0

private theorem product_two_entries {α : Type*} [Fintype α] [DecidableEq α] {M : Type*} [CommMonoid M]
    {i j : α} (hn : i≠j) (f : α→ M) (other : ∀c,c≠i → c≠j → f c=1) : ∏c,f c=f i*f j := by
  rw [←Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_eq_single j (fun c hc hj => other c (Finset.mem_erase.mp hc).1 hj)
    (fun h => False.elim (h (Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_univ _⟩)))

theorem exterior_quadratic_mode_basis (s : Fin m) {i j : Fin d} (hn : i≠j) (v : Fin m → Fin d → ℝ) :
    basis (naturals (exteriorQuadraticMode s i j)) v=v s i*v s j := by
  unfold basis
  rw [Finset.prod_eq_single s]
  · rw [product_two_entries hn _ (by intro c hi hj;simp [exteriorQuadraticMode,naturals,hi,hj,sampleHermite])]
    simp [exteriorQuadraticMode,naturals,sampleHermite]
  · intro r _ hr; simp [exteriorQuadraticMode,naturals,hr,sampleHermite]
  · simp

theorem exterior_quadratic_mode_mass (s : Fin m) {i j : Fin d} (hn : i≠j) :
    mass (naturals (exteriorQuadraticMode s i j))=(d:ℝ)⁻¹^2 := by
  unfold mass
  rw [Finset.prod_eq_single s]
  · rw [product_two_entries hn _ (by intro c hi hj;simp [exteriorQuadraticMode,naturals,hi,hj,weight])]
    simp [exteriorQuadraticMode,naturals,weight,pow_two]
  · intro r _ hr;simp [exteriorQuadraticMode,naturals,hr,weight]
  · simp

private theorem quadratic_mode_row_unique {s r : Fin m} {i j : Fin d}
    (h : exteriorQuadraticMode s i j=exteriorQuadraticMode r i j) : s=r := by
  by_contra hn
  have := congrFun (congrFun h s) i
  simp [exteriorQuadraticMode,hn] at this

private theorem rooted_single_row_mass {d m : ℕ} (hd : 0< d) (hm : 0< m) (γ : ℝ) (hg : 0≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (e : (t : f.support) → Fin (TreeShape t.val).circles) (i : Fin d) (s : Fin m) :
    rootedPinMass f e i {s} ∅≤ FiniteForcing.costMoment γ f/(m:ℝ) := by
  let A (t : f.support) := γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2/(m:ℝ)
  have each (t : f.support) : (∑L : (TreeShape t.val).Labeling d m,
      if L.2 (e t)=i ∧ (∀r∈({s}:Finset _),r∈Set.range L.1) ∧ (∀j∈(∅:Finset _),j∈Set.range L.2) then
        fourierWeight ((TreeShape t.val).placedIndex (Cactus.encode_index_le_two t.val) L.1 L.2)*(f t.val)^2/orbitPrice t.val else 0)≤ A t := by
    have bound := fixed_tree hd γ hg hcal t.val (le_refl _) (f t.val) (e t) i {s} ∅ (by simp)
    simp only [Finset.card_empty,Finset.card_singleton,Nat.sub_zero,Nat.descFactorial_one,
      Nat.descFactorial_zero,Nat.cast_one,div_self (show (d:ℝ)≠0 from (Nat.cast_pos.mpr hd).ne'),one_mul,div_one,mul_one] at bound
    have hc : (1:ℝ)≤ t.val.cost := by exact_mod_cast t.val.cost_pos
    have hq : 0≤ γ^t.val.cost*(f t.val)^2 := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
    apply bound.trans
    change (t.val.cost:ℝ)/m*(γ^t.val.cost*(f t.val)^2)≤_
    calc _=(γ^t.val.cost*(f t.val)^2)*(t.val.cost:ℝ)/m := by ring
         _ ≤ A t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg (α:=ℝ) t.val.cost)] : (t.val.cost:ℝ)≤(t.val.cost:ℝ)^2) hq) (Nat.cast_nonneg _)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun t _ => each t)).trans_eq
  simp only [A,←Finset.sum_div]
  congr 1
  exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)

def separatedExteriors (z : PairRecord f d m) : Prop :=
  z.source∉Set.range z.2.2.rightCircle ∧ z.target∉Set.range z.2.2.leftCircle

private def quadraticRealization (s : Fin m) (i j : Fin d) (o : MarkedPair f d m) : Prop :=
  occupiedMask o.1 ∧ separatedExteriors o.1 ∧ o.1.source=i ∧ o.1.target=j ∧ ValidCellContractions o.1 (mkCount o.2) ∧
    mkMode o.1 o.2=exteriorQuadraticMode s i j

private theorem quadratic_realizes_interface {s : Fin m} {i j : Fin d} {o : MarkedPair f d m} (hit : quadraticRealization s i j o) :
    EndpointInterface o i j (exteriorQuadraticMode s i j) {s} ∅ := by
  obtain ⟨_,⟨noR,noL⟩,le,ri,ok,mode⟩ := hit
  let z := o.1
  let K := mkCount o.2
  change remainingOccupiedIndex z K=exteriorQuadraticMode s i j at mode
  have outL : ∀r,leftF z r j=0 := fun r => (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ (ri ▸ noL)
  have outR : ∀r,rightF z r i=0 := fun r => (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ (le ▸ noR)
  have left : leftF z s i≠0 := by
    intro zero
    have h := occupied_cell_balance z ok s i
    change (remainingOccupiedIndex z K s i).val+2*K s i=(leftF z s i).val+(rightF z s i).val at h
    simp [mode,exteriorQuadraticMode,zero,outR] at h
  have right : rightF z s j≠0 := by
    intro zero
    have h := occupied_cell_balance z ok s j
    change (remainingOccupiedIndex z K s j).val+2*K s j=(leftF z s j).val+(rightF z s j).val at h
    simp [mode,exteriorQuadraticMode,zero,outL] at h
  refine ⟨le,ri,ok,mode,?_,?_⟩
  · ext r
    constructor
    · intro hr
      obtain ⟨c,hc,_⟩ := (Finset.mem_filter.mp hr).2.1
      by_contra hn
      have neq : r≠s := by simpa using hn
      exact hc (by rw [mode];simp [exteriorQuadraticMode,neq])
    · intro hr
      have eq : r=s := Finset.mem_singleton.mp hr
      subst r
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,by rw [mode];simp [exteriorQuadraticMode],left⟩,
        j,by rw [mode];simp [exteriorQuadraticMode],right⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    rcases Finset.mem_union.mp hc with inner|ext
    · obtain ⟨notJ,more⟩ := Finset.mem_erase.mp inner
      obtain ⟨notI,_,⟨r,nz,_⟩,_⟩ := (Finset.mem_filter.mp more).2
      have hI : c≠i := le ▸ notI
      have hJ : c≠j := ri ▸ notJ
      exact nz (by rw [mode];simp [exteriorQuadraticMode,hI,hJ])
    · obtain ⟨boundary,shared⟩ := Finset.mem_inter.mp ext
      have both := (mem_shared z c).mp shared
      simp only [Finset.mem_insert,Finset.mem_singleton] at boundary
      rcases boundary with he|he
      · exact noR (he ▸ both.2)
      · exact noL (he ▸ both.1)

private noncomputable def quadraticCoefficient (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (s : Fin m) (i j : Fin d) : ℝ :=
  ∑o∈Finset.univ.filter (quadraticRealization (f:=f) s i j),a o.1.1 o.1.2.1*mkCoeff o.1 o.2

private theorem quadratic_coefficient_price {d m : ℕ} (hd : 0< d) (hm : 0< m) (γ : ℝ) (hg : 0≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (a : f.support → f.support → ℝ) (ha : ∀t u,(a t u)^2≤(f t.val*f u.val)^2) (s : Fin m) {i j : Fin d} (hn : i≠j) :
    |quadraticCoefficient f a s i j|≤9^280*(d:ℝ)*FiniteForcing.costMoment γ f/m := by
  let E := Finset.univ.filter (quadraticRealization (f:=f) s i j)
  let F := exteriorQuadraticMode s i j
  let A (o : MarkedPair f d m) := a o.1.1 o.1.2.1
  let M := FiniteForcing.costMoment γ f/(m:ℝ)
  have good (o) (ho : o∈E) := quadratic_realizes_interface (Finset.mem_filter.mp ho).2
  have mask o (_ : o∈E) : |A o|≤|f o.1.1.val| * |f o.1.2.1.val| := by rw [←abs_mul,←sq_le_sq];exact ha ..
  have bound := fixed_endpoint_second f hf i j {s} ∅ E A mask (fun o ho => (good o ho).mode ▸ good o ho)
  have one := Finset.single_le_sum (f:=fun H => (∑o∈E.filter (fun x => mkMode x.1 x.2=H),A o*mkCoeff o.1 o.2)^2*mass (naturals H))
    (fun H _ => mul_nonneg (sq_nonneg _) (by dsimp [mass,weight];positivity)) (Finset.mem_univ F)
  have same : E.filter (fun x => mkMode x.1 x.2=F)=E := Finset.filter_true_of_mem (fun o ho => (good o ho).mode)
  rw [same,exterior_quadratic_mode_mass s hn] at one
  simp only [Finset.card_singleton,Finset.card_empty] at bound
  have l := rooted_single_row_mass hd hm γ hg hcal f (fun t => (T t.val).left) i s
  have r := rooted_single_row_mass hd hm γ hg hcal f (fun t => (T t.val).right) j s
  have hM : 0≤ M := div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _)
  have C0 : 0≤(9:ℝ)^(280*(1+1+0)) := pow_nonneg (by norm_num) _
  have h := (one.trans bound).trans (mul_le_mul (mul_le_mul_of_nonneg_left l C0) r (rootedPinMass_nonneg ..) (mul_nonneg C0 hM))
  change (quadraticCoefficient f a s i j)^2*(d:ℝ)⁻¹^2≤(9:ℝ)^(280*(1+1+0))*M*M at h
  have sq : (quadraticCoefficient f a s i j/(d:ℝ))^2≤((9:ℝ)^280*M)^2 := by
    rw [div_eq_mul_inv,mul_pow]
    exact h.trans_eq (by rw [mul_pow,←pow_mul];ring)
  have absolute := (sq_le_sq.mp sq)
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤9) 280) hM)] at absolute
  apply ((div_le_iff₀ (Nat.cast_pos.mpr hd : (0:ℝ)< d)).mp absolute).trans_eq
  dsimp [M];ring

private noncomputable def jointMarkedAction (r : Equiv.Perm (Fin m)) (c : Equiv.Perm (Fin d)) : Equiv.Perm (MarkedPair f d m) :=
  ((rowAction r).trans (columnAction c)).prodCongr ((r.prodCongr c).arrowCongr (Equiv.refl _))

private theorem quadratic_record_rename (r : Equiv.Perm (Fin m)) (c : Equiv.Perm (Fin d)) (o : MarkedPair f d m) :
    let w := jointMarkedAction r c o
    (∀a b,leftF w.1 (r a) (c b)=leftF o.1 a b) ∧
    (∀a b,rightF w.1 (r a) (c b)=rightF o.1 a b) ∧
    (∀a b,w.2 (r a,c b)=o.2 (a,b)) := by
  intro w
  refine ⟨fun a b => (permute_left c (permuteGlueRows r o.1) (r a) b).trans (left_row_perm r o.1 a b),
    fun a b => (permute_right c (permuteGlueRows r o.1) (r a) b).trans (right_row_perm r o.1 a b),?_⟩
  intro a b
  change o.2 (r.symm (r a),c.symm (c b))=_
  simp

private theorem quadratic_relabel_coeff (r : Equiv.Perm (Fin m)) (c : Equiv.Perm (Fin d)) (o : MarkedPair f d m) :
    let w := jointMarkedAction r c o
    mkCoeff w.1 w.2=mkCoeff o.1 o.2 := by
  intro w
  have shape : (∀a b,leftF w.1 (r a) (c b)=leftF o.1 a b) ∧
      (∀a b,rightF w.1 (r a) (c b)=rightF o.1 a b) ∧ (∀a b,w.2 (r a,c b)=o.2 (a,b)) := quadratic_record_rename r c o
  obtain ⟨l,h,k⟩ := shape
  symm
  apply Fintype.prod_equiv (r.prodCongr c)
  intro p
  change contractionCoeff d (leftF o.1 p.1 p.2) (rightF o.1 p.1 p.2) (o.2 p)=
    contractionCoeff d (leftF w.1 (r p.1) (c p.2)) (rightF w.1 (r p.1) (c p.2)) (w.2 (r p.1,c p.2))
  rw [l,h,k]

private theorem quadratic_realization_rename (r : Equiv.Perm (Fin m)) (c : Equiv.Perm (Fin d)) (s : Fin m) (i j : Fin d)
    (o : MarkedPair f d m) : quadraticRealization (r s) (c i) (c j) (jointMarkedAction r c o) ↔ quadraticRealization s i j o := by
  let w := jointMarkedAction r c o
  have shape : (∀a b,leftF w.1 (r a) (c b)=leftF o.1 a b) ∧
      (∀a b,rightF w.1 (r a) (c b)=rightF o.1 a b) ∧ (∀a b,w.2 (r a,c b)=o.2 (a,b)) := quadratic_record_rename r c o
  obtain ⟨l,h,k⟩ := shape
  have ends : w.1.source=c o.1.source ∧ w.1.target=c o.1.target := ⟨rfl,rfl⟩
  have val (a b) : (mkMode w.1 w.2 (r a) (c b)).val=(mkMode o.1 o.2 a b).val := by
    simp only [mkMode,remainingOccupiedIndex,occupiedLeadingIndex,mkCount,l,h,k]
  have inputs : cellsDisjoint w.1.2.2 ↔ cellsDisjoint o.1.2.2 := by
    change (∀a b,leftF w.1 a b=0 ∨ rightF w.1 a b=0) ↔ ∀a b,leftF o.1 a b=0 ∨ rightF o.1 a b=0
    constructor
    · intro g a b;simpa only [l,h] using g (r a) (c b)
    · intro g a' b'
      obtain ⟨a,rfl⟩ := r.surjective a'
      obtain ⟨b,rfl⟩ := c.surjective b'
      simpa only [l,h] using g a b
  have mask : occupiedMask w.1 ↔ occupiedMask o.1 := by
    have nb := (permute_nonback c (permuteGlueRows r o.1)).trans (row_perm_nonback r o.1)
    have col := permute_contacts c (permuteGlueRows r o.1)
    change circleRepeats w.1.2.2=circleRepeats o.1.2.2 at col
    exact and_congr nb (and_congr (not_congr inputs) (col ▸ Iff.rfl))
  have lift {n : ℕ} (q : Fin n ↪ Fin d) (b : Fin d) : c b∈Set.range (q.trans c.toEmbedding) ↔ b∈Set.range q := by
    constructor
    · rintro ⟨x,e⟩;exact ⟨x,c.injective e⟩
    · rintro ⟨x,rfl⟩;exact ⟨x,rfl⟩
  have sep : separatedExteriors w.1 ↔ separatedExteriors o.1 :=
    and_congr (not_congr (lift o.1.2.2.rightCircle o.1.source)) (not_congr (lift o.1.2.2.leftCircle o.1.target))
  have valid : ValidCellContractions w.1 (mkCount w.2) ↔ ValidCellContractions o.1 (mkCount o.2) := by
    constructor
    · intro hw a b
      have g := hw (r a) (c b)
      simpa only [mkCount,k,l,h] using g
    · intro ho a' b'
      obtain ⟨a,rfl⟩ := r.surjective a'
      obtain ⟨b,rfl⟩ := c.surjective b'
      simpa only [mkCount,k,l,h] using ho a b
  have mode : mkMode w.1 w.2=exteriorQuadraticMode (r s) (c i) (c j) ↔ mkMode o.1 o.2=exteriorQuadraticMode s i j := by
    have mapped (a b) : exteriorQuadraticMode (r s) (c i) (c j) (r a) (c b)=exteriorQuadraticMode s i j a b := by
      simp [exteriorQuadraticMode]
    constructor
    · intro eq;funext a b
      exact (Fin.ext (val a b)).symm.trans ((congrFun (congrFun eq _) _).trans (mapped ..))
    · intro eq;funext a' b'
      obtain ⟨a,rfl⟩ := r.surjective a'
      obtain ⟨b,rfl⟩ := c.surjective b'
      exact (Fin.ext (val a b)).trans ((congrFun (congrFun eq _) _).trans (mapped ..).symm)
  change occupiedMask w.1 ∧ separatedExteriors w.1 ∧ w.1.source=c i ∧ w.1.target=c j ∧
    ValidCellContractions w.1 (mkCount w.2) ∧ mkMode w.1 w.2=exteriorQuadraticMode (r s) (c i) (c j) ↔ _
  simp only [mask,sep,ends.1,ends.2,c.injective.eq_iff,valid,mode,quadraticRealization]

private theorem quadratic_coefficient_rename (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (r : Equiv.Perm (Fin m)) (c : Equiv.Perm (Fin d)) (s : Fin m) (i j : Fin d) :
    quadraticCoefficient f a (r s) (c i) (c j)=quadraticCoefficient f a s i j := by
  simp only [quadraticCoefficient,Finset.sum_filter]
  symm
  apply Fintype.sum_equiv (jointMarkedAction r c)
  intro o
  rw [quadratic_realization_rename,quadratic_relabel_coeff]
  rfl

private theorem quadratic_uniform_coefficient (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (s₀ s : Fin m) {i₀ j₀ i j : Fin d} (hn₀ : i₀≠j₀) (hn : i≠j) :
    quadraticCoefficient f a s i j=quadraticCoefficient f a s₀ i₀ j₀ := by
  let b := Equiv.swap i₀ i
  have bi : b i₀=i := Equiv.swap_apply_left _ _
  have diff : b j₀≠i := fun h => hn₀ (b.injective (bi.trans h.symm))
  let c := b.trans (Equiv.swap (b j₀) j)
  have ci : c i₀=i := by change Equiv.swap (b j₀) j (b i₀)=i;rw [bi,Equiv.swap_apply_of_ne_of_ne diff.symm hn]
  have cj : c j₀=j := Equiv.swap_apply_left _ _
  simpa only [Equiv.swap_apply_left,ci,cj] using quadratic_coefficient_rename f a (Equiv.swap s₀ s) c s₀ i₀ j₀

private theorem two_cells_totalling_two {α : Type*} [Fintype α] [DecidableEq α] (F : α → ℕ)
    {p q : α} (neq : p≠q) (hp : 0< F p) (hq : 0< F q) (total : ∑a,F a=2) :
    ∀a,F a=if a=p ∨ a=q then 1 else 0 := by
  let G (a : α) : ℕ := if a=p ∨ a=q then 1 else 0
  have point a : G a≤ F a := by
    by_cases e : a=p ∨ a=q
    · rcases e with rfl|rfl <;> simpa [G] using (by first | exact hp | exact hq : 1≤ F _)
    · simp [G,e]
  have sumG : ∑a,G a=2 := by
    have eq (a) : G a=(if a=p then 1 else 0)+(if a=q then 1 else 0) := by
      by_cases ep : a=p <;> by_cases eq : a=q <;> simp_all [G]
    simp_rw [eq,Finset.sum_add_distrib];simp
  have zero : ∑a,(F a-G a)=0 := by rw [Finset.sum_tsub_distrib Finset.univ (fun a _ => point a),total,sumG]
  intro a
  have h := Finset.single_le_sum (f:=fun a => F a-G a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [zero] at h
  exact le_antisymm (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero h)) (point a)

/-- At two exterior coordinates which do not occur on the opposite tree,
every Wick output of total degree two consists of the two exterior unit
cells on the same physical sample row. -/
theorem separated_degree_two_mode (z : PairRecord f d m) {K} (hK : ValidCellContractions z K)
    (sep : separatedExteriors z) (neq : z.source≠z.target)
    (degree : (∑r,∑c,(remainingOccupiedIndex z K r c).val)=2) :
    ∃s,remainingOccupiedIndex z K=exteriorQuadraticMode s z.source z.target := by
  let s := z.2.2.leftSquare (glueRoot z.1.val)
  let u := z.2.2.rightSquare (glueRoot z.2.1.val)
  let F := remainingOccupiedIndex z K
  have l : leftF z s z.source=1 := (boundary_unit _ _ _ _ (Or.inl rfl) _).trans (by simp [s])
  have r : rightF z u z.target=1 := (boundary_unit _ _ _ _ (Or.inr rfl) _).trans (by simp [u])
  have r0 : rightF z s z.source=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ sep.1
  have l0 : leftF z u z.target=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ sep.2
  have pos₁ : 0<(F s z.source).val := by
    have bound := (hK s z.source).2
    rw [r0] at bound
    have bal := occupied_cell_balance z hK s z.source
    change (F s z.source).val+2*K s z.source=(leftF z s z.source).val+(rightF z s z.source).val at bal
    simp only [l,r0,Fin.val_one,Fin.val_zero] at bal bound
    omega
  have pos₂ : 0<(F u z.target).val := by
    have bound := (hK u z.target).1
    rw [l0] at bound
    have bal := occupied_cell_balance z hK u z.target
    change (F u z.target).val+2*K u z.target=(leftF z u z.target).val+(rightF z u z.target).val at bal
    simp only [r,l0,Fin.val_one,Fin.val_zero] at bal bound
    omega
  have cell := two_cells_totalling_two (fun p : Fin m × Fin d => (F p.1 p.2).val)
    (p:=(s,z.source)) (q:=(u,z.target)) (fun eq => neq (congrArg Prod.snd eq)) pos₁ pos₂ (by rw [Fintype.sum_prod_type];exact degree)
  have eq : s=u := by
    by_contra he
    have row : ∀c,(F s c).val=if c=z.source then 1 else 0 := by intro c;simpa [he] using cell (s,c)
    have bal := Finset.sum_congr (s₁:=Finset.univ) rfl (fun c _ => occupied_cell_balance z hK s c)
    change (∑c,((F s c).val+2*K s c))=(∑c,((leftF z s c).val+(rightF z s c).val)) at bal
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,row] at bal
    have L := placed_row_degree z.1.val z.2.2.leftSquare z.2.2.leftCircle s
    have R := placed_row_degree z.2.1.val z.2.2.rightSquare z.2.2.rightCircle s
    change (∑c,(leftF z s c).val)=_ at L
    change (∑c,(rightF z s c).val)=_ at R
    rw [L,R] at bal
    simp at bal
    split_ifs at bal <;> omega
  refine ⟨s,?_⟩
  funext a b
  apply Fin.ext
  have H := cell (a,b)
  by_cases same : a=s <;> by_cases a₁ : b=z.source <;> by_cases a₂ : b=z.target <;>
    simpa [exteriorQuadraticMode,F,←eq,same,a₁,a₂] using H

/-- The quadratic Gaussian modes at two disjoint exterior coordinates of the
actual occupied first collision. Every input-tree cost remains in the sum. -/
noncomputable def firstQuadraticOccupied (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  matrixContractionSector f (terminalAmplitude (d:=d) ε f) occupiedMask
    (fun z K => z.source≠z.target ∧ separatedExteriors z ∧
      ∃s,remainingOccupiedIndex z K=exteriorQuadraticMode s z.source z.target) v

private theorem quadratic_matrix_entry (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) :
    matrixContractionSector f a occupiedMask (fun z K => z.source≠z.target ∧ separatedExteriors z ∧
      ∃s,remainingOccupiedIndex z K=exteriorQuadraticMode s z.source z.target) v i j=
      if i=j then 0 else ∑s,quadraticCoefficient f a s i j*(v s i*v s j) := by
  classical
  by_cases h : i=j
  · subst j
    simp only [ite_true,matrixContractionSector,Finset.sum_filter]
    apply Finset.sum_eq_zero
    intro o _
    apply ite_eq_right
    rintro ⟨⟨⟨_,e₁,e₂⟩,_⟩,ne,_⟩
    exact ne (e₁.trans e₂.symm)
  rw [ite_eq_right h]
  simp only [matrixContractionSector,quadraticCoefficient,Finset.sum_filter,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  let common := occupiedMask o.1 ∧ o.1.source=i ∧ o.1.target=j ∧ ValidCellContractions o.1 (mkCount o.2) ∧ separatedExteriors o.1
  by_cases co : common
  · obtain ⟨mask,ei,ej,valid,sep⟩ := co
    have distinct : o.1.source≠o.1.target := fun eq => h (ei.symm.trans (eq.trans ej))
    have inn : ∀s,quadraticRealization s i j o ↔ mkMode o.1 o.2=exteriorQuadraticMode s i j := by
      intro s
      simp [quadraticRealization,mask,sep,ei,ej,valid]
    change (if _ then _ else _) = _
    simp only [mask,ei,ej,valid,sep,show (i≠j)↔True from iff_true_intro h,not_false_eq_true,inn,true_and,and_true]
    by_cases occurs : ∃s,mkMode o.1 o.2=exteriorQuadraticMode s i j
    · obtain ⟨s,hm⟩ := occurs
      have H : ∃u,remainingOccupiedIndex o.1 (mkCount o.2)=exteriorQuadraticMode u i j := ⟨s,hm⟩
      rw [ite_eq_left H,Finset.sum_eq_single s,ite_eq_left hm,hm,exterior_quadratic_mode_basis s h]
      · intro r _ ne
        have no : mkMode o.1 o.2≠exteriorQuadraticMode r i j := fun eq => ne (quadratic_mode_row_unique (eq.symm.trans hm))
        simp [no]
      · simp
    · have none (s) : mkMode o.1 o.2≠exteriorQuadraticMode s i j := fun yes => occurs ⟨s,yes⟩
      change ¬∃s,remainingOccupiedIndex o.1 (mkCount o.2)=exteriorQuadraticMode s i j at occurs
      simp [occurs,none]
  · have lhs : ¬(((occupiedMask o.1 ∧ o.1.source=i ∧ o.1.target=j) ∧ ValidCellContractions o.1 (mkCount o.2)) ∧
        o.1.source≠o.1.target ∧ separatedExteriors o.1 ∧ ∃s,remainingOccupiedIndex o.1 (mkCount o.2)=exteriorQuadraticMode s o.1.source o.1.target) :=
      fun ⟨⟨⟨p,ei,ej⟩,v⟩,_,b,_⟩ => co ⟨p,ei,ej,v,b⟩
    have rhs (s) : ¬quadraticRealization s i j o := fun ⟨p,b,ei,ej,v,_⟩ => co ⟨p,ei,ej,v,b⟩
    simp [lhs,rhs]

private theorem quadratic_wishart_representation {d m : ℕ} (hd : 2≤ d) (hm : 0< m) (ε : ℝ)
    (f : DerivationTree →₀ ℝ) :
    ∃c : ℝ, (∀v : Fin m → Fin d → ℝ,firstQuadraticOccupied ε f v=c • offdiagProjection d (wishartMat v)) ∧
      ∀s : Fin m,∀i j : Fin d,i≠j → c=quadraticCoefficient f (terminalAmplitude (d:=d) ε f) s i j := by
  let s : Fin m := ⟨0,hm⟩
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let a := terminalAmplitude (d:=d) ε f
  let c := quadraticCoefficient f a s i j
  have ne : i≠j := fun hh => by have e := congrArg Fin.val hh;change 0=1 at e;omega
  have all (q : Fin m) (x y : Fin d) (nx : x≠y) : quadraticCoefficient f a q x y=c := quadratic_uniform_coefficient f a s q ne nx
  refine ⟨c,?_,fun q x y h => (all q x y h).symm⟩
  intro v
  ext x y
  rw [firstQuadraticOccupied,quadratic_matrix_entry]
  by_cases he : x=y
  · subst y;simp [offdiagProjection_apply,SeedAlgebra.seedOffDiag]
  · rw [ite_eq_right he]
    have const (q : Fin m) : quadraticCoefficient f (terminalAmplitude (d:=d) ε f) q x y = c := all q x y he
    simp only [const,←Finset.mul_sum,Matrix.smul_apply,smul_eq_mul,offdiagProjection_apply,SeedAlgebra.seedOffDiag,he,ite_false]
    congr 1
    simp [wishartMat,liftMap_apply,he,Matrix.one_apply,vecMulVec_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

private theorem quadratic_wishart_tail {η L B : ℝ} (hη : 0< η) (hL : 0< L) (hB : 0≤ B) :
    ∀ᶠ d : ℕ in atTop,∀m : ℕ,(d:ℝ)^2/8≤ m → (m:ℝ)≤(d:ℝ)^2/2 →
      ∀c : ℝ,|c|≤ B/(d:ℝ) → gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/L<‖c • offdiagProjection d (wishartMat v)‖}≤
        ENNReal.ofReal ((d:ℝ)^(-2:ℝ)) := by
  let δ := min (η/2) (1/4)
  have hp : 0< δ := lt_min (by positivity) (by norm_num)
  have hdif : 0< η-δ := by have h := min_le_left (η/2) (1/4:ℝ);dsimp [δ];linarith
  have hδ : δ<1/2 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  filter_upwards [termW_le hp,GeometricWord.eventually_const_le_rpow 4 (b:=1/2-δ) (by linarith),
    GeometricWord.eventually_const_le_rpow (8*B*L) (b:=η-δ) hdif,eventually_ge_atTop 2] with d scale large absorb hd2 m low top c hc
  have hd : 0< d := by omega
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hm0 : (0:ℝ)< m := lt_of_lt_of_le (by positivity) low
  have hm : 0< m := Nat.cast_pos.mp hm0
  let a := (d:ℝ)^((1:ℝ)/2+δ)
  let t := (d:ℝ)^((3:ℝ)/2+δ)
  have a0 : 0< a := Real.rpow_pos_of_pos hd0 _
  have t0 : 0< t := Real.rpow_pos_of_pos hd0 _
  have ht : t=d*a := by dsimp [t,a];rw [←Real.rpow_one_add' hd0.le (by linarith : 1+((1:ℝ)/2+δ)≠0)];congr 1;ring
  have bound : t≤2*m := by
    have hmul : (d:ℝ)*a*(d:ℝ)^((1:ℝ)/2-δ)=(d:ℝ)^2 := by dsimp [a];rw [mul_assoc,←Real.rpow_add hd0,show ((1:ℝ)/2+δ)+(1/2-δ)=1 by ring,Real.rpow_one];ring
    rw [ht]; nlinarith only [hmul,low,mul_le_mul_of_nonneg_left large (mul_nonneg hd0.le a0.le)]
  apply ((measure_mono ?_).trans (wishartMat_qfBound hm hd t t0.le bound)).trans
  · exact (ENNReal.ofReal_le_ofReal (scale m hm top)).trans (ENNReal.ofReal_le_ofReal (by linarith only [Real.rpow_nonneg hd0.le (-2:ℝ)]))
  intro v exceed hw
  have op := MiddleTailSourceVariance.norm_le_of_qfBound (qfBound_offdiag hw) (by positivity)
  have largeEnough : B/(d:ℝ)*(4*t/d+4*t/d)≤(d:ℝ)^(-(1/2:ℝ)+η)/L := by
    have id : (d:ℝ)^(-(1/2:ℝ)+η)=(d:ℝ)^((1:ℝ)/2+δ)*(d:ℝ)^(η-δ)/(d:ℝ) := by
      rw [←Real.rpow_add hd0,←Real.rpow_sub_one hd0.ne'];congr 1;ring
    rw [ht,id]
    apply (le_div_iff₀ hL).mpr
    calc _ = (8*B*L)*a/d := by field_simp;ring
         _ ≤ _ := div_le_div_of_nonneg_right (by simpa [a,mul_comm] using mul_le_mul_of_nonneg_right absorb a0.le) hd0.le
  have hnorm : ‖c • offdiagProjection d (wishartMat v)‖ ≤ B/(d:ℝ)*(4*t/d+4*t/d) :=
    (norm_smul c _).le.trans (mul_le_mul hc op (norm_nonneg _) (div_nonneg hB hd0.le))
  exact (not_lt_of_ge (hnorm.trans largeEnough)) exceed

theorem calibrated_quadratic_occupied_tail {ε : ℝ} (hε : 0< ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ→ ℕ} {b : ℕ→ ℕ→ ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) {η L : ℝ} (hη : 0< η) (hL : 0< L) :
    ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L<‖firstQuadraticOccupied ε f v‖}≤ ENNReal.ofReal ((d:ℝ)^(-2:ℝ)) := by
  let B : ℝ := 8*9^280*300000000
  have had : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_contact_sample_lower hε hu fam,had.aspect_range,eventually_ge_atTop 2,
    quadratic_wishart_tail hη hL (by dsimp [B];positivity : 0≤ B)] with d ⟨hd,hm,hb,_,_,mom⟩ low upper hd2 edge f
  let γ := aspect d (m d)
  have hdr : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hm0 := hd.trans_le hm
  have top : (m d:ℝ)≤(d:ℝ)^2/2 := by
    have hh := (div_le_iff₀ (sq_pos_of_pos hdr)).mp upper.2
    nlinarith only [hh,sq_nonneg (d:ℝ)]
  obtain ⟨c,repr,coef⟩ := quadratic_wishart_representation hd2 hm0 ε f
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let s : Fin (m d) := ⟨0,hm0⟩
  have ne : i≠j := fun e => by have h := congrArg Fin.val e;change 0=1 at h;omega
  have h := quadratic_coefficient_price hd hm0 γ (by dsimp [γ,aspect];positivity) (by dsimp [γ,aspect];ring) f
    (retained_support_proper _ _ _ _ hb) (terminalAmplitude (d:=d) ε f) (terminalAmplitude_sq (d:=d) ε f) s ne
  have hc : |c|≤ B/d := by
    rw [coef s i j ne]
    apply h.trans
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hm0 : (0:ℝ)< m d) hdr).mpr
    change FiniteForcing.costMoment γ f≤300000000 at mom
    calc _ = (9:ℝ)^280*(d:ℝ)^2*FiniteForcing.costMoment γ f := by ring
         _ ≤ (9:ℝ)^280*(8*(m d:ℝ))*300000000 := mul_le_mul
           (mul_le_mul_of_nonneg_left (by linarith only [low]) (by positivity)) mom (Finset.sum_nonneg (fun t _ => by dsimp [γ,aspect];positivity)) (by positivity)
         _ = _ := by dsimp [B];ring
  simpa only [repr] using edge (m d) low top c hc

end EllipsoidFitting.Roadmap.FirstFluctuation
