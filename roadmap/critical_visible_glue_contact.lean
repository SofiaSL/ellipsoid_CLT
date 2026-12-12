import roadmap.critical_quadratic_occupied
import roadmap.critical_linear_clipped

/-! # A surviving joining coordinate in the one-shared-row collision -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators NNReal ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T from roadmap.critical_nonback_geometry
open private mkCount mkMode mkCoeff visibleRows visible_card from roadmap.critical_diagonal_two_columns
open private naturals from roadmap.critical_occupied_leading_energy
open private singleSideArray from roadmap.critical_visible_interface
open private inputMass_nonneg sum_distinct_visible_charts completionPair modalChart inputRootPin coloredRoot from roadmap.critical_interface_bin
open private original_endpoint_inputs compatible_endpoint_output from roadmap.critical_matrix_interface_fixed
open private sourceRows_card_four neighborColumns_card_eight from roadmap.critical_matrix_interface
open private TreeShape fixed_tree from roadmap.critical_interface_tree_mass
open private marked_pair_parseval from roadmap.critical_linear_clipped
open private occupiedMask from roadmap.critical_occupied
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private abbrev LabeledInput (f : DerivationTree →₀ ℝ) (d m : ℕ) := Σ t : f.support,(T t.val).Labeling d m

private noncomputable def maskedInputMass (f : DerivationTree →₀ ℝ) (M : LabeledInput f d m → ℝ)
    (x : LabeledInput f d m) : ℝ := (M x)^2*inputMass f x

private theorem maskedInputMass_nonneg (f : DerivationTree →₀ ℝ) (M : LabeledInput f d m → ℝ)
    (x : LabeledInput f d m) : 0 ≤ maskedInputMass f M x :=
  mul_nonneg (sq_nonneg _) (inputMass_nonneg f x)

private noncomputable def maskedAmplitude (f : DerivationTree →₀ ℝ) (M : LabeledInput f d m → ℝ)
    (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) (Q : Finset (Fin d)) : SingleTreeAmplitude f d m :=
  fun t L => M ⟨t,L⟩*interfaceAmplitude f F P Q t L

noncomputable def constrainedRootMass (f : DerivationTree →₀ ℝ) (M : LabeledInput f d m → ℝ)
    (b : Bool) (i : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) : ℝ :=
  ∑ x, if inputRootPin b i P Q x then maskedInputMass f M x else 0

private theorem constrainedRootMass_nonneg (f : DerivationTree →₀ ℝ) (M : LabeledInput f d m → ℝ)
    (b : Bool) (i : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) : 0 ≤ constrainedRootMass f M b i P Q :=
  Finset.sum_nonneg fun x _ => by split_ifs;exact maskedInputMass_nonneg ..;exact le_rfl
private theorem total_masked_one_tree (f : DerivationTree →₀ ℝ) (M : LabeledInput f d m → ℝ) (b : Bool) (i : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (U : FourierIndex d m) (zero : ∀s c,F s c=0 → U s c=0) :
    (∑j,restrictedMass (invisibleCells F)ᶜ U*oneTreeInteriorMass f (if b then j else i) (if b then i else j)
      (invisibleCells F) U (maskedAmplitude f M F P Q))=
    ∑X : Σ t : f.support,(T t.val).Labeling d m, if compatibleInput b i F P Q X U then maskedInputMass f M X else 0 := by
  classical
  simp_rw [oneTreeInteriorMass_unfold]
  rw [Fintype.sum_sigma,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  let X : Σ v : f.support,(T v.val).Labeling d m := ⟨t,L⟩
  let G := inputArray X
  have ext : (∀p∈(invisibleCells F)ᶜ,G p.1 p.2=U p.1 p.2) ↔ outsideInput F G=U := by
    constructor
    · intro he
      funext s c
      by_cases hn : F s c=0
      · simp [outsideInput,hn,zero s c hn]
      · simpa [outsideInput,hn] using he (s,c) (by simp [invisibleCells,hn])
    · intro he p hp
      have h : F p.1 p.2≠0 := by simpa [invisibleCells] using hp
      simpa [outsideInput,h] using congrFun (congrFun he p.1) p.2
  change (∑j,if L.2 (T t.val).left=(if b then j else i) ∧ L.2 (T t.val).right=(if b then i else j) ∧ (∀p∈(invisibleCells F)ᶜ,G p.1 p.2=U p.1 p.2)
      then fourierWeight G*(maskedAmplitude f M F P Q t L)^2/orbitPrice t.val else 0)=
    if compatibleInput b i F P Q X U then maskedInputMass f M X else 0
  simp_rw [ext]
  cases b <;> by_cases good : interfaceInput t.val L F P Q <;> by_cases hmatch : outsideInput F G=U <;>
    by_cases hl : L.2 (T t.val).left=i <;> by_cases hr : L.2 (T t.val).right=i <;>
    simp [compatibleInput,maskedInputMass,maskedAmplitude,interfaceAmplitude,rootedEnd,inputMass,good,hmatch,hl,hr,Finset.sum_ite_eq,X,G] <;> simp only [inputArray] <;> ring <;>
    split_ifs with h <;> simp [h,Finset.sum_ite_eq]

private theorem compressed_endpoint_masks (f : DerivationTree →₀ ℝ) (mask : Bool → LabeledInput f d m → ℝ) (i jEnd : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d))
    (E : Finset (MarkedPair f d m)) (good : ∀o∈E,EndpointInterface o i jEnd (mkMode o.1 o.2) P Q) :
    (∑F,∑p∈modalChart f E F,
      (∑x,if compatibleInput false i F P Q x p.1 then maskedInputMass f (mask false) x else 0)*
      (∑y,if compatibleInput true jEnd F P Q y p.2 then maskedInputMass f (mask true) y else 0)) ≤
    ((2:ℝ)^(1+4*P.card+2*Q.card))^2*5^(4*P.card)*
    constrainedRootMass f (mask false) false i P Q*constrainedRootMass f (mask true) true jEnd P Q := by
  classical
  let V := Σ t : f.support,(T t.val).Labeling d m
  let B := (2^(1+4*P.card+2*Q.card))^2*5^(4*P.card)
  let O (x y : V) := Finset.univ.filter (fun F => coloredRoot false i F P Q x ∧ coloredRoot true jEnd F P Q y ∧
    (outsideInput F (inputArray x),outsideInput F (inputArray y))∈modalChart f E F)
  have count (x y : V) : (O x y).card≤ B := by
    apply independent_completion_outputs_le x.1.val y.1.val x.2.1 x.2.2 y.2.1 y.2.2 P Q
    · intro F h
      obtain ⟨l,r,_⟩ := (Finset.mem_filter.mp h).2
      exact ⟨l.2.2.2,r.2.2.2⟩
    · intro a₀ b₀ F h
      obtain ⟨_,_,c⟩ := (Finset.mem_filter.mp h).2
      obtain ⟨o,ho,eq⟩ := Finset.mem_image.mp c
      obtain ⟨ho,mode⟩ := Finset.mem_filter.mp ho
      have g : EndpointInterface o i jEnd F P Q := mode ▸ good o ho
      exact compatible_endpoint_output o g (inputArray x) (inputArray y) (congrArg Prod.fst eq).symm (congrArg Prod.snd eq).symm
  let wt (b : Bool) (x : V) := if inputRootPin b (if b then jEnd else i) P Q x then maskedInputMass f (mask b) x else 0
  have pos (b : Bool) (x : V) : 0≤ wt b x := by
    by_cases hit : inputRootPin b (if b then jEnd else i) P Q x
    · simpa only [wt,hit,ite_true] using maskedInputMass_nonneg f (mask b) x
    · simp only [wt,hit,ite_false,le_refl]
  have each (x y : V) : ((O x y).card:ℝ)*(maskedInputMass f (mask false) x*maskedInputMass f (mask true) y)≤(B:ℝ)*(wt false x*wt true y) := by
    by_cases ne : (O x y).Nonempty
    · obtain ⟨F,hF⟩ := ne
      have ⟨l,r,_⟩ := (Finset.mem_filter.mp hF).2
      have hl : inputRootPin false i P Q x := ⟨l.1,l.2.1,l.2.2.1⟩
      have hr : inputRootPin true jEnd P Q y := ⟨r.1,r.2.1,r.2.2.1⟩
      simp only [wt,Bool.false_eq_true,ite_false,ite_true,hl,hr,if_true]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count x y) (mul_nonneg (maskedInputMass_nonneg ..) (maskedInputMass_nonneg ..))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pos ..) (pos ..))
  have applySum := sum_distinct_visible_charts (modalChart f E) (fun F (x : V) => outsideInput F (inputArray x))
    (fun F (x : V) => outsideInput F (inputArray x)) (fun F => coloredRoot false i F P Q) (fun F => coloredRoot true jEnd F P Q) (maskedInputMass f (mask false)) (maskedInputMass f (mask true))
  have matchEq (b : Bool) (endpoint : Fin d) (F : Fin m → Fin d → Fin 5) (x : V) (U : FourierIndex d m) :
      compatibleInput b endpoint F P Q x U ↔ coloredRoot b endpoint F P Q x ∧ outsideInput F (inputArray x)=U := and_assoc.symm
  simp_rw [matchEq]
  rw [applySum]
  change (∑x : V,∑y : V,((O x y).card:ℝ)*(maskedInputMass f (mask false) x*maskedInputMass f (mask true) y))≤_
  apply (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => each x y))).trans_eq
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  have massEq (b : Bool) : (∑x : V,wt b x)=constrainedRootMass f (mask b) b (if b then jEnd else i) P Q := rfl
  rw [massEq false,massEq true]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  push_cast [B]
  ring

private theorem masked_endpoint_chart (f : DerivationTree →₀ ℝ) (mask : Bool → LabeledInput f d m → ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i jEnd : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ)
    (ha : ∀ o∈E, |a o| ≤
      |mask false ⟨o.1.1,(o.1.2.2.leftSquare,o.1.2.2.leftCircle)⟩*f o.1.1.val| *
      |mask true ⟨o.1.2.1,(o.1.2.2.rightSquare,o.1.2.2.rightCircle)⟩*f o.1.2.1.val|)
    (good : ∀o∈E,EndpointInterface o i jEnd (mkMode o.1 o.2) P Q) (F : Fin m → Fin d → Fin 5) :
    (∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F)≤
      (9:ℝ)^(264*(1+P.card+Q.card))*8^(4*P.card)*
      ∑p∈modalChart f E F,
        (∑x,if compatibleInput false i F P Q x p.1 then maskedInputMass f (mask false) x else 0)*
        (∑y,if compatibleInput true jEnd F P Q y p.2 then maskedInputMass f (mask true) y else 0) := by
  classical
  let S := E.filter (fun o => mkMode o.1 o.2=F)
  let G := modalChart f E F
  let W (b : Bool) := maskedAmplitude f (mask b) F P Q
  let part (p : FourierIndex d m × FourierIndex d m) := S.filter (fun o => completionPair f F o=p)
  let A p := ∑o∈part p,a o*mkCoeff o.1 o.2
  let B (p : FourierIndex d m × FourierIndex d m) := (∑x,if compatibleInput false i F P Q x p.1 then maskedInputMass f (mask false) x else 0)*
        (∑y,if compatibleInput true jEnd F P Q y p.2 then maskedInputMass f (mask true) y else 0)
  have nice (o) (hs : o∈S) : EndpointInterface o i jEnd F P Q := (Finset.mem_filter.mp hs).2 ▸ good o (Finset.mem_filter.mp hs).1
  have count : (G.card:ℝ)≤(9:ℝ)^(264*(1+P.card+Q.card)) := by exact_mod_cast endpoint_pairs_card_le S i jEnd F P Q nice
  have cost (p) (hp : p∈G) : (A p)^2*mass (naturals F)≤8^(4*P.card)*B p := by
    have chart (o) (ho : o∈part p) : EndpointInterface o i jEnd F P Q ∧
        outsideInput F (leftF o.1)=p.1 ∧ outsideInput F (rightF o.1)=p.2 := by
      have ⟨he,hp⟩ := Finset.mem_filter.mp ho
      exact ⟨nice o he,congrArg Prod.fst hp,congrArg Prod.snd hp⟩
    have bound (o) (ho : o∈part p) : |a o|≤|W false o.1.1 (o.1.2.2.leftSquare,o.1.2.2.leftCircle)| * |W true o.1.2.1 (o.1.2.2.rightSquare,o.1.2.2.rightCircle)| := by
      have ok := original_endpoint_inputs o (chart o ho).1
      have mem := (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).1
      simpa only [W,maskedAmplitude,interfaceAmplitude,ok.1,ok.2,if_true] using ha o mem
    have Z := coherent_endpoint_chart f hf i jEnd F P Q p.1 p.2 (part p) a (W false) (W true) bound chart
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hp
    have zeros (V U : FourierIndex d m) (he : outsideInput F V=U) :
        ∀s c,F s c=0 → U s c=0 := by
      intro s c h
      rw [←he]
      simp [outsideInput,h]
    have l := total_masked_one_tree f (mask false) false i F P Q p.1 (zeros (leftF w.1) _ (congrArg Prod.fst e))
    have r := total_masked_one_tree f (mask true) true jEnd F P Q p.2 (zeros (rightF w.1) _ (congrArg Prod.snd e))
    simp only [Bool.false_eq_true,if_false,if_true] at l r
    simpa only [A,W,←l,←r,B,mul_assoc] using Z
  have pos (p) : 0≤ B p := mul_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs;exact maskedInputMass_nonneg ..;exact le_rfl))
    (Finset.sum_nonneg (fun _ _ => by split_ifs;exact maskedInputMass_nonneg ..;exact le_rfl))
  have sum := Finset.sum_fiberwise_of_maps_to (s:=S) (t:=G) (g:=completionPair f F) (fun _ hs => Finset.mem_image_of_mem _ hs) (fun o => a o*mkCoeff o.1 o.2)
  change (∑p∈G,A p)=_ at sum
  rw [←sum]
  let M := mass (naturals F)
  have hm : 0≤ M := by dsimp [M,mass,weight];positivity
  have cauchy := mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq (s:=G) (f:=A)) hm
  change _≤(G.card:ℝ)*(∑p∈G,(A p)^2)*M at cauchy
  rw [mul_assoc,Finset.sum_mul] at cauchy
  have total := (Finset.sum_le_sum cost).trans_eq (Finset.mul_sum ..).symm
  exact cauchy.trans ((mul_le_mul count total (Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) hm)) (by positivity)).trans_eq (by ring))

/-- The signed squared Fourier coefficient sum at prescribed physical
visible row and column sets. All hidden sample and coordinate labels and all
glued labels have been integrated. -/
theorem constrained_endpoint_second (f : DerivationTree →₀ ℝ) (mask : Bool → LabeledInput f d m → ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i jEnd : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ)
    (ha : ∀ o∈E, |a o| ≤
      |mask false ⟨o.1.1,(o.1.2.2.leftSquare,o.1.2.2.leftCircle)⟩*f o.1.1.val| *
      |mask true ⟨o.1.2.1,(o.1.2.2.rightSquare,o.1.2.2.rightCircle)⟩*f o.1.2.1.val|)
    (good : ∀o∈E,EndpointInterface o i jEnd (mkMode o.1 o.2) P Q) :
    (∑F,(∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F))≤
      (9:ℝ)^(280*(1+P.card+Q.card))*constrainedRootMass f (mask false) false i P Q*constrainedRootMass f (mask true) true jEnd P Q := by
  let L := constrainedRootMass f (mask false) false i P Q
  let R := constrainedRootMass f (mask true) true jEnd P Q
  have a₀ : 0≤ L := constrainedRootMass_nonneg ..
  have b₀ : 0≤ R := constrainedRootMass_nonneg ..
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun F _ => masked_endpoint_chart f mask hf i jEnd P Q E a ha good F)
  rw [←Finset.mul_sum] at g
  have hh := g.trans (mul_le_mul_of_nonneg_left (compressed_endpoint_masks f mask i jEnd P Q E good) (by positivity))
  let h := P.card
  let k := Q.card
  have power : (9:ℝ)^(264*(1+h+k))*8^(4*h)*((2^(1+4*h+2*k))^2*5^(4*h))≤9^(280*(1+h+k)) := by
    have x := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) (by norm_num : (8:ℝ)≤9) (4*h)
    have y := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤9) (1+4*h+2*k)
    have z := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) (by norm_num : (5:ℝ)≤9) (4*h)
    calc (9:ℝ)^(264*(1+h+k))*8^(4*h)*((2^(1+4*h+2*k))^2*5^(4*h))≤(9:ℝ)^(264*(1+h+k))*9^(4*h)*((9^(1+4*h+2*k))^2*9^(4*h)) := by gcongr
         _=(9:ℝ)^(264*(1+h+k)+4*h+(1+4*h+2*k)*2+4*h) := by simp [pow_add,pow_mul];ring
         _≤(9:ℝ)^(280*(1+h+k)) := pow_le_pow_right₀ (by norm_num) (by omega)
  apply hh.trans
  change _*( _ * L*R)≤_*L*R
  calc _=((9:ℝ)^(264*(1+h+k))*8^(4*h)*((2^(1+4*h+2*k))^2*5^(4*h)))*L*R := by ring
       _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right power a₀) b₀

private theorem second_coordinate_count {v d : ℕ} {e e' : Fin v} (hne : e ≠ e') (i g : Fin d) :
    ((d:ℝ)-1)*(∑ L : Fin v ↪ Fin d, if L e=i ∧ L e'=g then (1:ℝ) else 0) ≤
      ∑ L : Fin v ↪ Fin d, if L e=i then (1:ℝ) else 0 := by
  classical
  by_cases same : i=g
  · subst g
    have no (L : Fin v ↪ Fin d) : ¬(L e=i ∧ L e'=i) := fun h => hne (L.injective (h.1.trans h.2.symm))
    simp only [no,ite_false,Finset.sum_const_zero,mul_zero]
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  let A (c : Fin d) := ∑ L : Fin v ↪ Fin d, if L e=i ∧ L e'=c then (1:ℝ) else 0
  let V := (Finset.univ : Finset (Fin d)).erase i
  have h (c : Fin d) (hc : c∈V) : A g=A c := by
    let τ := Equiv.swap g c
    let perm := Equiv.embeddingCongr (Equiv.refl (Fin v)) τ
    have ieq : τ i=i := Equiv.swap_apply_of_ne_of_ne same (Ne.symm (Finset.mem_erase.mp hc).1)
    apply Fintype.sum_equiv perm
    intro L
    have left : L e=i ↔ perm L e=i := by
      change _ ↔ τ (L e)=i
      constructor
      · intro h;exact (congrArg τ h).trans ieq
      · intro h;exact τ.injective (h.trans ieq.symm)
    have right : L e'=g ↔ perm L e'=c := by
      change _ ↔ τ (L e')=c
      constructor
      · intro h;exact (congrArg τ h).trans (Equiv.swap_apply_left g c)
      · intro h;exact τ.injective (h.trans (Equiv.swap_apply_left g c).symm)
    simp only [←left,←right]
  have card : (V.card:ℝ)=(d:ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by have hh:=i.isLt;omega : 1≤ d),Nat.cast_one]
  have each (L : Fin v ↪ Fin d) : (∑ c∈V,if L e=i ∧ L e'=c then (1:ℝ) else 0) ≤ if L e=i then 1 else 0 := by
    by_cases ei : L e=i
    · simp only [ei,true_and,ite_true]
      by_cases mem : L e'∈V <;> simp [Finset.sum_ite_eq,mem]
    · simp [ei]
  calc ((d:ℝ)-1)*A g = ∑ c∈V, A g := by simp [card]
       _ = ∑ c∈V,A c := Finset.sum_congr rfl h
       _ = ∑ L : Fin v ↪ Fin d, ∑ c∈V,if L e=i ∧ L e'=c then (1:ℝ) else 0 := Finset.sum_comm
       _ ≤ _ := Finset.sum_le_sum (fun L _ => each L)

private theorem constant_indicator_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (w : ℝ) :
    (∑ x, if P x then w else 0)=(∑ x, if P x then (1:ℝ) else 0)*w := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)

private theorem two_boundary_mass_le {d m : ℕ} (τ : BipartiteShape) {e e' : Fin τ.circles} (hne : e ≠ e')
    (s : Fin m) (i g : Fin d) (w : ℝ) (hw : 0 ≤ w) :
    ((d:ℝ)-1)*(∑ L : τ.Labeling d m, if L.2 e=i ∧ s∈Set.range L.1 ∧ L.2 e'=g then w else 0) ≤
    ∑ L : τ.Labeling d m, if L.2 e=i ∧ s∈Set.range L.1 then w else 0 := by
  classical
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : s∈Set.range x
  · simp only [hx,true_and,and_true]
    rw [←Finset.mul_sum,constant_indicator_sum (fun y : Fin τ.circles ↪ Fin d => y e=i ∧ y e'=g) w,
      constant_indicator_sum (fun y : Fin τ.circles ↪ Fin d => y e=i) w,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (second_coordinate_count hne i g) hw
  · simp [hx]

private noncomputable def glueCostWeight (f : DerivationTree →₀ ℝ) (b : Bool) (g : Fin d) (x : LabeledInput f d m) : ℝ :=
  if x.2.2 (rootedEnd (!b) x.1.val)=g then Real.sqrt ((if b then 1 else 2)*(x.1.val.cost:ℝ)) else 0

/-- One prescribed row in the tree, both boundary coordinates prescribed,
and one cost weight leave a single second moment of that tree. -/
private theorem weighted_glue_root_mass {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (γ : ℝ) (hg : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (b : Bool) (s : Fin m) (i g : Fin d) :
    constrainedRootMass f (glueCostWeight f b g) b i {s} ∅ ≤
      (if b then 1 else 2)*FiniteForcing.costMoment γ f/((m:ℝ)*((d:ℝ)-1)) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  let B : ℝ := if b then 1 else 2
  have B0 : 0 ≤ B := by cases b <;> norm_num [B]
  let A (t : f.support) := B*(γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2)/((m:ℝ)*((d:ℝ)-1))
  have one (t : f.support) : (∑ L : (T t.val).Labeling d m,
      if inputRootPin b i {s} ∅ ⟨t,L⟩ then maskedInputMass f (glueCostWeight f b g) ⟨t,L⟩ else 0) ≤ A t := by
    let τ := T t.val
    let e := rootedEnd b t.val
    let e' := rootedEnd (!b) t.val
    let w := τ.hermiteNorm d*(f t.val)^2/orbitPrice t.val
    have w0 : 0 ≤ w := div_nonneg (mul_nonneg (τ.hermiteNorm_nonneg _) (sq_nonneg _)) (orbitPrice_pos _).le
    have eq : e≠e' := by
      cases b <;> intro h <;> have hh := congrArg Fin.val h <;> first | exact (by decide : (1:ℕ)≠0) hh | exact (by decide : (0:ℕ)≠1) hh
    let U := ∑ L : τ.Labeling d m, if L.2 e=i ∧ s∈Set.range L.1 ∧ L.2 e'=g then w else 0
    let V := ∑ L : τ.Labeling d m, if L.2 e=i ∧ s∈Set.range L.1 then w else 0
    have cond : ((d:ℝ)-1)*U ≤ V := two_boundary_mass_le τ eq s i g w w0
    have orig := fixed_tree hd0 γ hg hcal t.val (le_refl _) (f t.val) e i {s} ∅ (by simp)
    simp only [fourierWeight_placedIndex,Finset.mem_singleton,forall_eq,Finset.notMem_empty,IsEmpty.forall_iff,
      implies_true,forall_const,and_true,Finset.card_empty,Finset.card_singleton,Nat.sub_zero,Nat.descFactorial_one,
      Nat.descFactorial_zero,Nat.cast_one,div_self (show (d:ℝ)≠0 from (Nat.cast_pos.mpr hd0).ne'),one_mul,div_one,mul_one] at orig
    have vbound : V ≤ (t.val.cost:ℝ)/m*(γ^t.val.cost*(f t.val)^2) := by
      simpa only [V,w,e,BipartiteShape.Labeling] using orig
    have mul_eq : (∑ L : τ.Labeling d m,if inputRootPin b i {s} ∅ ⟨t,L⟩ then maskedInputMass f (glueCostWeight f b g) ⟨t,L⟩ else 0)=(B*(t.val.cost:ℝ))*U := by
      dsimp only [U]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro L _
      have e0 : rootedEnd b t.val=e := rfl
      have e1 : rootedEnd (!b) t.val=e' := rfl
      have B1 : (if b then (1:ℝ) else 2)=B := rfl
      by_cases hr : s∈Set.range L.1 <;> by_cases hi : L.2 e=i <;> by_cases hgl : L.2 e'=g <;>
        simp only [inputRootPin,maskedInputMass,glueCostWeight,inputMass,e0,e1,B1,fourierWeight_placedIndex,
          Finset.mem_singleton,forall_eq,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true,true_and,hi,hr,hgl,
          ite_true,ite_false,and_false,false_and,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,mul_zero,
          Real.sq_sqrt (mul_nonneg B0 (Nat.cast_nonneg _)),w,τ] <;> simp [w,τ]
    rw [mul_eq]
    have cb : U ≤ ((t.val.cost:ℝ)/m*(γ^t.val.cost*(f t.val)^2))/((d:ℝ)-1) :=
      (le_div_iff₀ hd1).mpr ((mul_comm U _).le.trans (cond.trans vbound))
    exact (mul_le_mul_of_nonneg_left cb (mul_nonneg B0 (Nat.cast_nonneg _))).trans_eq (by dsimp [A];rw [div_mul_eq_div_div];ring)
  unfold constrainedRootMass
  rw [Fintype.sum_sigma]
  apply (Finset.sum_le_sum (fun t _ => one t)).trans_eq
  simp only [A,←Finset.sum_div,←Finset.mul_sum]
  rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)]
  rfl

private noncomputable def sharedRowName (o : MarkedPair f d m) : Fin m :=
  if h : ∃ s, visibleSharedRows o.1 (mkCount o.2)={s} then Classical.choose h
  else o.1.2.2.leftSquare (glueRoot o.1.1.val)

private theorem sharedRowName_spec (o : MarkedPair f d m) (h : (visibleSharedRows o.1 (mkCount o.2)).card=1) :
    visibleSharedRows o.1 (mkCount o.2)={sharedRowName o} := by
  have hh := Finset.card_eq_one.mp h
  simpa only [sharedRowName,dif_pos hh] using Classical.choose_spec hh

private theorem neighbor_site_budget (z : PairRecord f d m) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    (i j : Fin d) (s : Fin m) :
    let F := remainingOccupiedIndex z K
    (neighborColumns F (endpointRows i j F {s})).card ≤ 72 := by
  intro F
  have x := sourceRows_card_four z hK i
  have y := sourceRows_card_four z hK j
  have ab := Finset.card_union_le ({s} : Finset _) (sourceRows i F)
  have bc := Finset.card_union_le ({s} ∪ sourceRows i F) (sourceRows j F)
  simp only [Finset.card_singleton] at ab
  have n := neighborColumns_card_eight z hK (endpointRows i j F {s})
  change (sourceRows i F).card ≤ 4 at x
  change (sourceRows j F).card ≤ 4 at y
  change (neighborColumns F (endpointRows i j F {s})).card ≤ 8*(({s}∪sourceRows i F)∪sourceRows j F).card at n
  omega

set_option maxHeartbeats 1000000 in
/-- At one already visible shared row one can keep the name of the common
glue through the squared Fourier sum. A pair with nonzero glue incidence
charges at most 72 alternatives per visible output row. -/
private theorem row_glue_tag_count (E : Finset (MarkedPair f d m)) (i j : Fin d) (F : Fin m → Fin d → Fin 5)
    (good : ∀ o∈E, o.1.source=i ∧ o.1.target=j ∧ ValidCellContractions o.1 (mkCount o.2) ∧
      (visibleSharedRows o.1 (mkCount o.2)).card=1 ∧ mkMode o.1 o.2=F ∧ (∃s,F s o.1.glue≠0)) :
    (E.image (fun o => (sharedRowName o,o.1.glue))).card ≤ 72*(visibleRows F).card := by
  classical
  by_cases n : E.Nonempty
  · obtain ⟨o,ho⟩ := n
    let R := visibleRows F
    let J (s : Fin m) := neighborColumns F (endpointRows i j F {s})
    let B (s : Fin m) := ({s} : Finset _) ×ˢ J s
    have bound (s : Fin m) : (B s).card ≤ 72 := by
      have HH := good o ho
      have name : remainingOccupiedIndex o.1 (mkCount o.2)=F := HH.2.2.2.2.1
      simpa only [B,J,Finset.card_product,Finset.card_singleton,one_mul,←name] using
        (show (neighborColumns (remainingOccupiedIndex o.1 (mkCount o.2))
          (endpointRows i j (remainingOccupiedIndex o.1 (mkCount o.2)) {s})).card ≤ 72 from neighbor_site_budget o.1 HH.2.2.1 i j s)
    have sub : E.image (fun o => (sharedRowName o,o.1.glue)) ⊆ R.biUnion B := by
      rintro _ hh
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨si,tj,valid,one,mode,s,hg⟩ := good x hx
      have nm := sharedRowName_spec x one
      have md : remainingOccupiedIndex x.1 (mkCount x.2)=F := mode
      have pin : sharedRowName x∈visibleSharedRows x.1 (mkCount x.2) := by rw [nm];exact Finset.mem_singleton_self _
      obtain ⟨c,vis,_⟩ := (Finset.mem_filter.mp pin).2.1
      have keep : sharedRowName x∈R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,by rw [←md];exact vis⟩
      refine Finset.mem_biUnion.mpr ⟨sharedRowName x,keep,?_⟩
      change (sharedRowName x,x.1.glue)∈({sharedRowName x} : Finset _) ×ˢ J (sharedRowName x)
      refine Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,?_⟩
      have hg' : remainingOccupiedIndex x.1 (mkCount x.2) s x.1.glue≠0 := by rw [md];exact hg
      have glue := two_endpoint_visible_glue x.1 valid (s:=s) hg'
      change x.1.glue∈neighborColumns (remainingOccupiedIndex x.1 (mkCount x.2))
        (endpointRows x.1.source x.1.target (remainingOccupiedIndex x.1 (mkCount x.2)) (visibleSharedRows x.1 (mkCount x.2))) at glue
      simpa only [J,si,tj,nm,md] using glue
    calc _ ≤ (R.biUnion B).card := Finset.card_le_card sub
         _ ≤ ∑ s∈R,(B s).card := Finset.card_biUnion_le
         _ ≤ ∑ _∈R,72 := Finset.sum_le_sum (fun s _ => bound s)
         _ = _ := by simp [R,Nat.mul_comm]
  · simp [Finset.not_nonempty_iff_eq_empty.mp n]

private theorem sqrt_visible_rows_le (o : MarkedPair f d m) :
    Real.sqrt ((visibleRows (mkMode o.1 o.2)).card:ℝ) ≤ Real.sqrt (2*(o.1.1.val.cost:ℝ))*Real.sqrt (o.1.2.1.val.cost:ℝ) := by
  rw [←Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h := visible_card o.1 o.2
  have l := o.1.1.val.cost_pos
  have r := o.1.2.1.val.cost_pos
  have a := Nat.mul_le_mul_left o.1.1.val.cost r
  have b := Nat.mul_le_mul_right o.1.2.1.val.cost l
  exact_mod_cast (show (visibleRows (mkMode o.1 o.2)).card ≤ 2*o.1.1.val.cost*o.1.2.1.val.cost by
    rw [show 2*o.1.1.val.cost*o.1.2.1.val.cost=2*(o.1.1.val.cost*o.1.2.1.val.cost) by ring]
    simp only [Nat.mul_one,Nat.one_mul] at a b
    omega)

private theorem sparse_modal_squares {α φ κ : Type*} [Fintype φ] [Fintype κ] [DecidableEq φ] [DecidableEq κ]
    (E : Finset α) (mode : α → φ) (tag : α → κ) (x : α → ℝ) (M K : φ → ℝ)
    (mpos : ∀ F, 0 ≤ M F) (kpos : ∀ F, 0 ≤ K F) (B : ℝ) (b0 : 0 ≤ B)
    (sparse : ∀ F, (((E.filter (fun o => mode o=F)).image tag).card:ℝ) ≤ B*K F) :
    (∑ F,(∑ o ∈ E.filter (fun o => mode o=F),x o)^2*M F) ≤
      B*∑ p : κ, ∑ F, (∑ o ∈ (E.filter (fun o => tag o=p)).filter (fun o => mode o=F),
        Real.sqrt (K (mode o))*x o)^2*M F := by
  classical
  let S (F) := E.filter (fun o => mode o=F)
  let T (F) := (S F).image tag
  let A (F) (p : κ) := ∑ o ∈ (S F).filter (fun o => tag o=p), x o
  let W (F) (p : κ) := (∑ o ∈ (E.filter (fun o => tag o=p)).filter (fun o => mode o=F),
        Real.sqrt (K (mode o))*x o)^2*M F
  have entry (F p) : W F p=K F*((A F p)^2*M F) := by
    have eq : (E.filter (fun o => tag o=p)).filter (fun o => mode o=F)=(S F).filter (fun o => tag o=p) := by
      ext o;simp only [S,Finset.mem_filter];tauto
    dsimp only [A,W]
    rw [eq,show (∑ o∈(S F).filter (fun o => tag o=p),Real.sqrt (K (mode o))*x o)=
      Real.sqrt (K F)*∑ o∈(S F).filter (fun o => tag o=p),x o by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o h => by rw [(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2],
      mul_pow,Real.sq_sqrt (kpos F)]
    ring
  have pm (F) : (∑ o∈S F, x o)^2*M F ≤ B*∑ p : κ, W F p := by
    have eq : ∑ p∈T F,A F p=∑ o∈S F,x o :=
      Finset.sum_fiberwise_of_maps_to (fun o h => Finset.mem_image_of_mem _ h) _
    rw [←eq]
    have sq := sq_sum_le_card_mul_sum_sq (s:=T F) (f:=A F)
    have inc := mul_le_mul_of_nonneg_right (sparse F) (Finset.sum_nonneg (s:=T F) (fun p _ => sq_nonneg (A F p)))
    have h := mul_le_mul_of_nonneg_right (sq.trans inc) (mpos F)
    have vv : ∑ p∈T F,W F p ≤ ∑ p : κ,W F p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => mul_nonneg (sq_nonneg _) (mpos F))
    apply h.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left vv b0)
    simp_rw [entry,←Finset.mul_sum,←Finset.sum_mul]
    ring_nf
    exact le_rfl
  apply (Finset.sum_le_sum (s:=Finset.univ) fun F _ => pm F).trans_eq
  rw [←Finset.mul_sum,Finset.sum_comm]

/-- For every order of the Hermite expansion, a single visibly shared row
and a visible common boundary give a full factor of the coordinate
dimension in the entry second moment. Both tree signs are retained. -/
theorem visible_glue_one_row_second {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (γ : ℝ) (hg : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (i j : Fin d) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ)
    (ha : ∀ o∈E, |a o| ≤ |f o.1.1.val| * |f o.1.2.1.val|)
    (good : ∀ o∈E, EndpointInterface o i j (mkMode o.1 o.2) {sharedRowName o} ∅ ∧
      ∃ r, mkMode o.1 o.2 r o.1.glue ≠ 0) :
    (∑ F, (∑ o∈E.filter (fun o => mkMode o.1 o.2=F), a o*mkCoeff o.1 o.2)^2*mass (naturals F)) ≤
      (144*(9:ℝ)^560)*(d:ℝ)*(m:ℝ)*(FiniteForcing.costMoment γ f / ((m:ℝ)*((d:ℝ)-1)))^2 := by
  classical
  let Z (o : MarkedPair f d m) := mkMode o.1 o.2
  let tag (o : MarkedPair f d m) := (sharedRowName o,o.1.glue)
  let M (F : Fin m → Fin d → Fin 5) := mass (naturals F)
  let K (F : Fin m → Fin d → Fin 5) := ((visibleRows F).card:ℝ)
  let U := FiniteForcing.costMoment γ f / ((m:ℝ)*((d:ℝ)-1))
  have hd1 : 0 ≤ (d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤ d by omega))
  have u0 : 0 ≤ U := div_nonneg (Finset.sum_nonneg (fun t _ => mul_nonneg (mul_nonneg (pow_nonneg hg _) (sq_nonneg _)) (sq_nonneg _))) (mul_nonneg (Nat.cast_nonneg _) hd1)
  have sparse (F) : (((E.filter (fun o => Z o=F)).image tag).card:ℝ) ≤ 72*K F := by
    have h := row_glue_tag_count (E.filter (fun o => Z o=F)) i j F (fun o hh => by
      obtain ⟨he,eq⟩ := Finset.mem_filter.mp hh
      obtain ⟨ok,r,hg'⟩ := good o he
      exact ⟨ok.source,ok.target,ok.valid,by rw [ok.rows];simp,eq,r,eq ▸ hg'⟩)
    dsimp only [tag,K]
    exact_mod_cast h
  let D (p : Fin m × Fin d) := E.filter (fun o => tag o=p)
  let A (o : MarkedPair f d m) := Real.sqrt (K (Z o))*a o
  have fixed (p : Fin m × Fin d) :
      (∑ F,(∑ o∈(D p).filter (fun o => Z o=F),A o*mkCoeff o.1 o.2)^2*M F) ≤
        (9:ℝ)^560*(2*U)*U := by
    let W (b : Bool) := glueCostWeight (m:=m) f b p.2
    have witness (o) (hh : o∈D p) : sharedRowName o=p.1 ∧ o.1.glue=p.2 :=
      ⟨congrArg Prod.fst (Finset.mem_filter.mp hh).2,congrArg Prod.snd (Finset.mem_filter.mp hh).2⟩
    have price (o) (hh : o∈D p) : |A o| ≤
        |W false ⟨o.1.1,(o.1.2.2.leftSquare,o.1.2.2.leftCircle)⟩*f o.1.1.val| *
        |W true ⟨o.1.2.1,(o.1.2.2.rightSquare,o.1.2.2.rightCircle)⟩*f o.1.2.1.val| := by
      have gl := (witness o hh).2
      have glL : o.1.2.2.leftCircle (rootedEnd (!false) o.1.1.val)=p.2 := gl
      have glR : o.1.2.2.rightCircle (rootedEnd (!true) o.1.2.1.val)=p.2 := o.1.2.2.glue.symm.trans gl
      dsimp only [A]
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply (mul_le_mul (sqrt_visible_rows_le o) (ha _ (Finset.mem_filter.mp hh).1) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq
      simp only [W,glueCostWeight,glL,glR,ite_true,Bool.false_eq_true,ite_false,one_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      ring
    have fixed' := constrained_endpoint_second f W hf i j {p.1} ∅ (D p) A price (fun o ho => (witness o ho).1 ▸ (good o (Finset.mem_filter.mp ho).1).1)
    have l := weighted_glue_root_mass hd hm γ hg hcal f false p.1 i p.2
    have r := weighted_glue_root_mass hd hm γ hg hcal f true p.1 j p.2
    have l' : constrainedRootMass f (W false) false i {p.1} ∅ ≤ 2*U := l.trans_eq (by dsimp [U];ring)
    have r' : constrainedRootMass f (W true) true j {p.1} ∅ ≤ U := r.trans_eq (by dsimp [U];ring)
    have c0 : (0:ℝ) ≤ 9^560 := pow_nonneg (by norm_num) _
    apply fixed'.trans
    simp only [Finset.card_singleton,Finset.card_empty]
    exact mul_le_mul (mul_le_mul_of_nonneg_left l' c0) r' (constrainedRootMass_nonneg ..) (mul_nonneg c0 (mul_nonneg (by norm_num) u0))
  have start := sparse_modal_squares E Z tag (fun o => a o*mkCoeff o.1 o.2) M K (fun F => by dsimp [M,mass,weight];positivity)
    (fun F => Nat.cast_nonneg _) 72 (by norm_num) sparse
  simp only [←mul_assoc] at start
  apply start.trans
  have each := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => fixed p)
  apply (mul_le_mul_of_nonneg_left each (by norm_num : (0:ℝ)≤72)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  dsimp [U]
  ring

/-- The first occupied-contact field with one visibly shared sample row,
no pinned interior or exterior intersection, and a surviving common
boundary coordinate. The retained multiplier uses its original sign. -/
noncomputable def firstVisibleGlueContact (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  matrixContractionSector f (terminalAmplitude (d:=d) ε f) occupiedMask (fun z K =>
    (visibleSharedRows z K).card=1 ∧ pinnedInterfaceColumns z K=∅ ∧ ∃s,remainingOccupiedIndex z K s z.glue≠0) v

/-- The stated component of the native calibrated matrix already satisfies
the critical radius in squared Frobenius norm. -/
theorem calibrated_visible_glue_second {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let A := firstVisibleGlueContact (d:=d) (m:=m d) ε f
      (∫ v,frobInner (A v) (A v) ∂gaussianSample d (m d)) ≤
        (32*(144*(9:ℝ)^560)*300000000^2)/d := by
  classical
  filter_upwards [eventually_ge_atTop (2:ℕ),calibrated_backtrack_inputs hε hu hs fam,
    witness_contact_sample_lower hε hu fam] with d hd ⟨hD,hcover,hb,_,_,moment⟩ low f A
  let γ := aspect d (m d)
  let C : ℝ := 144*(9:ℝ)^560
  have C0 : 0 ≤ C := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  have hg : 0 ≤ γ := by dsimp [γ,aspect];positivity
  have cal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect];ring
  have proper : ∀t∈f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hb
  let a := terminalAmplitude (d:=d) ε f
  let B := FiniteForcing.costMoment γ f / ((m d:ℝ)*((d:ℝ)-1))
  have entry (i j : Fin d) : (∫ v,(A v i j)^2 ∂gaussianSample d (m d)) ≤ C*d*(m d:ℝ)*B^2 := by
    let E := Finset.univ.filter (fun o : MarkedPair f d (m d) =>
      (((occupiedMask o.1 ∧ o.1.source=i ∧ o.1.target=j) ∧ ValidCellContractions o.1 (mkCount o.2)) ∧
        (visibleSharedRows o.1 (mkCount o.2)).card=1 ∧ pinnedInterfaceColumns o.1 (mkCount o.2)=∅ ∧ ∃s,mkMode o.1 o.2 s o.1.glue≠0))
    let w (o : MarkedPair f d (m d)) := a o.1.1 o.1.2.1
    have price (o) (_ : o∈E) : |w o| ≤ |f o.1.1.val| * |f o.1.2.1.val| := by
      rw [←abs_mul,←sq_le_sq]
      exact terminalAmplitude_sq ε f _ _
    have shape (o) (ho : o∈E) : EndpointInterface o i j (mkMode o.1 o.2) {sharedRowName o} ∅ ∧ ∃ r,mkMode o.1 o.2 r o.1.glue≠0 := by
      have ⟨⟨⟨_,ei,ej⟩,v⟩,one,pin,nz⟩ := (Finset.mem_filter.mp ho).2
      exact ⟨⟨ei,ej,v,rfl,sharedRowName_spec o one,pin⟩,nz⟩
    have ident v : A v i j=∑ o∈E,w o*mkCoeff o.1 o.2*basis (naturals (mkMode o.1 o.2)) v := by
      dsimp only [A,firstVisibleGlueContact,matrixContractionSector,E,w,a]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      exact @Finset.filter_congr_decidable _ _ _ _ _
    simp_rw [ident]
    exact (marked_pair_parseval E w).le.trans (visible_glue_one_row_second hd (hD.trans_le hcover) γ hg cal f proper i j E w price shape)
  have iI (i j) : Integrable (fun v => (A v i j)^2) (gaussianSample d (m d)) := ((matrixContractionSector_poly f a occupiedMask _ i j).pow 2).integrable
  simp only [frobInner_eq_sum,←sq]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => iI i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => iI _ j)]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => entry i j))).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have x : (0:ℝ)< d := Nat.cast_pos.mpr hD
  have y : (0:ℝ)< m d := Nat.cast_pos.mpr (hD.trans_le hcover)
  have z : 0<(d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1< d by omega))
  have M0 : 0≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg (fun t _ => mul_nonneg (mul_nonneg (pow_nonneg hg _) (sq_nonneg _)) (sq_nonneg _))
  have D2 : (d:ℝ) ≤ 2*((d:ℝ)-1) := by
    have : (2:ℝ)≤ d := by exact_mod_cast hd
    linarith
  have d_square := pow_le_pow_left₀ x.le D2 2
  have m_square := pow_le_pow_left₀ M0 moment 2
  have price : ((d:ℝ)^2)^2 ≤ (8*(m d:ℝ))*(4*((d:ℝ)-1)^2) := by
    rw [pow_two ((d:ℝ)^2)]
    apply mul_le_mul (by linarith only [low]) (by nlinarith only [d_square]) (sq_nonneg _) (by positivity)
  apply (le_div_iff₀ x).2
  dsimp [B]
  calc _ = C*(((d:ℝ)^2)^2*(FiniteForcing.costMoment γ f)^2/((m d:ℝ)*((d:ℝ)-1)^2)) := by field_simp <;> ring
       _ ≤ C*(32*300000000^2) := mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos y (sq_pos_of_pos z))).mpr
         ((mul_le_mul price m_square (sq_nonneg _) (by positivity)).trans_eq (by ring))) C0
       _ = _ := by dsimp [C];ring

/-- A surviving joining coordinate meets every fixed positive exponent
slack at the original first-collision radius, with failure at most d⁻η. -/
theorem calibrated_visible_glue_tail {ε η L : ℝ} (hε : 0< ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0< η) (hL : 0< L) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L < ‖firstVisibleGlueContact ε f v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^η) := by
  let C := 32*(144*(9:ℝ)^560)*300000000^2
  have large := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_visible_glue_second hε hu hs fam,large.eventually_ge_atTop (C*L^2),eventually_ge_atTop (1:ℕ)] with d hbound absorb hd f
  let A := firstVisibleGlueContact (d:=d) (m:=m d) ε f
  have poly (i j) : IsPolyFn (fun v => A v i j) := matrixContractionSector_poly .. 
  have iF : Integrable (fun v => frobInner (A v) (A v)) (gaussianSample d (m d)) := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ((poly i j).pow 2).integrable))
  have hM : Measurable A := Measurable.of_eval (fun i => Measurable.of_eval (fun j => (poly i j).continuous.measurable))
  have iA : Integrable (fun v => ‖A v‖^2) (gaussianSample d (m d)) := iF.mono' ((hM.norm.pow_const 2).aestronglyMeasurable)
    (.of_forall fun v => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using ShortTrees.opNorm_sq_le_frobInner (A v))
  have hb := (integral_mono iA iF (fun v => ShortTrees.opNorm_sq_le_frobInner (A v))).trans hbound
  let rad := (d:ℝ)^(-(1/2:ℝ)+η)
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have scale : (d:ℝ)*rad^2=((d:ℝ)^η)^2 := by
    dsimp only [rad]
    rw [←Real.rpow_mul_natCast dp.le,←Real.rpow_mul_natCast dp.le]
    calc _=(d:ℝ)^((1:ℝ)+(-(1/2:ℝ)+η)*(2:ℕ)) := by rw [Real.rpow_add dp,Real.rpow_one]
         _=_ := by congr 1;push_cast;ring
  apply (GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d)) (fun v => ‖A v‖)
    (fun _ => norm_nonneg _) 2 iA (rad/L) (C/(d:ℝ)) (by dsimp [rad];positivity) hb).trans
  apply ENNReal.ofReal_le_ofReal
  have p : 0<(d:ℝ)^η := Real.rpow_pos_of_pos dp _
  calc _=(C*L^2)/((d:ℝ)*rad^2) := by rw [div_pow,div_div_eq_mul_div];ring
       _≤(d:ℝ)^η/((d:ℝ)^η)^2 := by rw [scale];exact div_le_div_of_nonneg_right absorb (sq_nonneg _)
       _=_ := by field_simp

end EllipsoidFitting.Roadmap.FirstFluctuation
