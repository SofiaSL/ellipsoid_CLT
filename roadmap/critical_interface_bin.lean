import roadmap.critical_visible_interface
import roadmap.critical_interface_tree_mass

/-! # Second moments at fixed visible-interface size

For each Gaussian mode, group labeled pairs by their visible shared
physical labels and their two exterior arrays. Sum the common invisible
Hermite part and the glued label before squaring. Reordering the two
squared single-tree sums then charges every actual output to its two
independently completed rooted trees. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T from roadmap.critical_nonback_geometry
open private Marks mkCount mkMode mkCoeff visibleRows visible_card from roadmap.critical_diagonal_two_columns
open private naturals from roadmap.critical_occupied_leading_energy
open private singleSideArray from roadmap.critical_visible_interface
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem pair_projection_injective (E : Finset (MarkedPair f d m)) (F : Fin m → Fin d → Fin 5)
    (good : ∀o∈E,mkMode o.1 o.2=F ∧ ValidCellContractions o.1 (mkCount o.2)) :
    Set.InjOn Prod.fst (↑E : Set (MarkedPair f d m)) := by
  intro a ha b hb h
  rcases a with ⟨z,k⟩
  rcases b with ⟨w,l⟩
  change z=w at h
  subst w
  have eq : k=l := by
    funext p
    have ⟨ck,hk⟩ := good _ ha
    have ⟨cl,hl⟩ := good _ hb
    have x := occupied_cell_balance z hk p.1 p.2
    have y := occupied_cell_balance z hl p.1 p.2
    change (mkMode z k p.1 p.2).val+2*(k p).val=_ at x
    change (mkMode z l p.1 p.2).val+2*(l p).val=_ at y
    rw [ck] at x
    rw [cl] at y
    exact Fin.ext (by omega)
  rw [eq]

private theorem pinned_marked_chart (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i j : Fin d) (F : Fin m → Fin d → Fin 5) (L U : FourierIndex d m) (E : Finset (MarkedPair f d m))
    (a : MarkedPair f d m → ℝ) (bₗ bᵣ : SingleTreeAmplitude f d m)
    (ha : ∀o∈E,|a o|≤|bₗ o.1.1 (o.1.2.2.leftSquare,o.1.2.2.leftCircle)| * |bᵣ o.1.2.1 (o.1.2.2.rightSquare,o.1.2.2.rightCircle)|)
    (hE : ∀o∈E,o.1.source=i ∧ o.1.glue=j ∧ o.1.target=i ∧ mkMode o.1 o.2=F ∧
      (∀s c,F s c≠0 → leftF o.1 s c=L s c) ∧ (∀s c,F s c≠0 → rightF o.1 s c=U s c) ∧ ValidCellContractions o.1 (mkCount o.2)) :
    let I := invisibleCells F
    (∑o∈E,a o*mkCoeff o.1 o.2)^2*mass (naturals F)≤
      8^(Iᶜ.filter (fun p => L p.1 p.2≠0 ∧ U p.1 p.2≠0)).card*
      (restrictedMass Iᶜ L*oneTreeInteriorMass f i j I L bₗ)*(restrictedMass Iᶜ U*oneTreeInteriorMass f j i I U bᵣ) := by
  classical
  intro I
  let el := E.image Prod.fst
  let k (z : PairRecord f d m) : Fin m × Fin d → Fin 3 :=
    if h : ∃k,(z,k)∈E then Classical.choose h else 0
  have pick {z} (hz : z∈el) : (z,k z)∈E := by
    obtain ⟨⟨w,l⟩,he,rfl⟩ := Finset.mem_image.mp hz
    have h : ∃a,(w,a)∈E := ⟨l,he⟩
    simpa only [k,dif_pos h] using Classical.choose_spec h
  have inj := pair_projection_injective E F (fun o ho => ⟨(hE o ho).2.2.2.1,(hE o ho).2.2.2.2.2.2⟩)
  have sum : (∑o∈E,a o*mkCoeff o.1 o.2)=∑z∈el,a (z,k z)*mkCoeff z (k z) := by
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro o ho
    have haveo : (o.1,k o.1)=o := inj (pick (Finset.mem_image_of_mem _ ho)) ho rfl
    have ek : k o.1=o.2 := congrArg Prod.snd haveo
    rw [haveo,ek]
  rw [sum]
  apply physical_invisible_contraction_sq_le f hf i j i F L U el _ bₗ bᵣ k (fun z hz => ha _ (pick hz))
  · intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hE _ (pick hz)
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  · exact fun z hz => (hE _ (pick hz)).2.2.2.2.2.2

/-- The glue name is shared before squaring. Summing it by Cauchy–Schwarz
leaves independent completed tree masses pinned only at the source. -/
theorem coherent_visible_chart (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i : Fin d) (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) (Q : Finset (Fin d)) (L U : FourierIndex d m)
    (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ) (bₗ bᵣ : SingleTreeAmplitude f d m)
    (ha : ∀o∈E,|a o|≤|bₗ o.1.1 (o.1.2.2.leftSquare,o.1.2.2.leftCircle)| * |bᵣ o.1.2.1 (o.1.2.2.rightSquare,o.1.2.2.rightCircle)|)
    (hE : ∀o∈E,RealizesVisibleInterface o i F P Q ∧ outsideInput F (leftF o.1)=L ∧ outsideInput F (rightF o.1)=U) :
    let I := invisibleCells F
    (∑o∈E,a o*mkCoeff o.1 o.2)^2*mass (naturals F)≤8^(4*P.card)*
      (∑j,restrictedMass Iᶜ L*oneTreeInteriorMass f i j I L bₗ)*(∑j,restrictedMass Iᶜ U*oneTreeInteriorMass f j i I U bᵣ) := by
  classical
  intro I
  let B := fun j => E.filter (fun o => o.1.glue=j)
  let Wl := fun j => restrictedMass Iᶜ L*oneTreeInteriorMass f i j I L bₗ
  let Wr := fun j => restrictedMass Iᶜ U*oneTreeInteriorMass f j i I U bᵣ
  let v := fun j => ∑o∈B j,a o*mkCoeff o.1 o.2
  let M := mass (naturals F)
  have Mpos : 0≤ M := by dsimp [M,mass,weight];positivity
  have Wpos (A : FourierIndex d m) (i j) (b : SingleTreeAmplitude f d m) : 0≤ restrictedMass Iᶜ A*oneTreeInteriorMass f i j I A b := by
    apply mul_nonneg (by dsimp [restrictedMass,weight];positivity)
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (by dsimp [commonCellWeight];positivity)
      (Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (orbitPrice_pos _).le)))
  have term (j) : (Real.sqrt M*v j)^2≤(8^(4*P.card)*Wl j)*Wr j := by
    rw [mul_pow,Real.sq_sqrt Mpos,mul_comm M]
    by_cases hn : (B j).Nonempty
    · obtain ⟨o,ho⟩ := hn
      have e (w) (hw : w∈B j) := hE w (Finset.mem_filter.mp hw).1
      have actual {w} (hw : w∈B j) (s c) (hv : F s c≠0) : leftF w.1 s c=L s c ∧ rightF w.1 s c=U s c := by
        simpa only [outsideInput,hv,ite_false] using And.intro
          (congrFun (congrFun (e w hw).2.1 s) c) (congrFun (congrFun (e w hw).2.2 s) c)
      have massBound := pinned_marked_chart f hf i j F L U (B j) a bₗ bᵣ (fun w hw => ha w (Finset.mem_filter.mp hw).1) (fun w hw => by
        have g := (e w hw).1
        exact ⟨g.source,(Finset.mem_filter.mp hw).2,g.diagonal.symm.trans g.source,g.mode,fun s c hv => (actual hw s c hv).1,fun s c hv => (actual hw s c hv).2,g.valid⟩)
      have z := (e o ho).1
      have ov : (Iᶜ.filter (fun p => L p.1 p.2≠0 ∧ U p.1 p.2≠0))=
          Finset.univ.filter (fun p : Fin m × Fin d => remainingOccupiedIndex o.1 (mkCount o.2) p.1 p.2≠0 ∧ leftF o.1 p.1 p.2≠0 ∧ rightF o.1 p.1 p.2≠0) := by
        ext p
        have ee : remainingOccupiedIndex o.1 (mkCount o.2)=F := z.mode
        by_cases h : F p.1 p.2=0
        · simp [I,invisibleCells,ee,h]
        · simp [I,invisibleCells,ee,h,(actual ho p.1 p.2 h).1,(actual ho p.1 p.2 h).2]
      have oc := visible_shared_coefficient_bound o.1 z.valid
      rw [←ov,z.rows] at oc
      exact massBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤8) oc) (Wpos ..)) (Wpos ..))
    · simp only [v,Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty,zero_pow (by decide : 2≠0),zero_mul]
      exact mul_nonneg (mul_nonneg (by positivity) (Wpos ..)) (Wpos ..)
  have all := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin d))
    (fun j _ => mul_nonneg (by positivity : 0≤(8:ℝ)^(4*P.card)) (Wpos L i j bₗ))
    (fun j _ => Wpos U j i bᵣ) (fun j _ => term j)
  have regroup : (∑j,v j)=∑o∈E,a o*mkCoeff o.1 o.2 := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [←Finset.mul_sum,←Finset.mul_sum,mul_pow,Real.sq_sqrt Mpos,regroup] at all
  simpa [M,Wl,Wr,mul_comm M] using all


/-- A labeled input that can be completed in a given visible interface. -/
def interfaceInput (t : DerivationTree) (L : (T t).Labeling d m)
    (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) (Q : Finset (Fin d)) : Prop :=
  (∀s∈P,s∈Set.range L.1) ∧ (∀c∈Q,c∈Set.range L.2) ∧
  ColoredAtPins t (pulledBackRows L.1 P) (pulledBackRows L.2 Q) (invisibleCactusCells t L.1 L.2 F)

noncomputable def interfaceAmplitude (f : DerivationTree →₀ ℝ) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) : SingleTreeAmplitude f d m :=
  fun t L => if interfaceInput t.val L F P Q then f t.val else 0

private theorem original_interface_inputs (o : MarkedPair f d m) {i F P Q} (g : RealizesVisibleInterface o i F P Q) :
    interfaceInput o.1.1.val (o.1.2.2.leftSquare,o.1.2.2.leftCircle) F P Q ∧
    interfaceInput o.1.2.1.val (o.1.2.2.rightSquare,o.1.2.2.rightCircle) F P Q := by
  let z := o.1
  have mode : remainingOccupiedIndex z (mkCount o.2)=F := g.mode
  have row (s) (hs : s∈P) : s∈Set.range z.2.2.leftSquare ∧ s∈Set.range z.2.2.rightSquare := by
    rw [←g.rows] at hs
    obtain ⟨⟨a,_,ha⟩,b,_,hb⟩ := (Finset.mem_filter.mp hs).2
    constructor
    · by_contra hn
      exact ha ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn _)
    · by_contra hn
      exact hb ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn _)
  have col (c) (hc : c∈Q) : c∈Set.range z.2.2.leftCircle ∧ c∈Set.range z.2.2.rightCircle := by
    rw [←g.cols] at hc
    obtain ⟨_,_,⟨a,_,ha⟩,b,_,hb⟩ := (Finset.mem_filter.mp hc).2
    constructor
    · by_contra hn
      exact ha ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn)
    · by_contra hn
      exact hb ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn)
  have left := actual_invisible_coloring o.1 g.diagonal g.valid _ o.1.2.2.leftSquare o.1.2.2.leftCircle (Or.inl rfl)
  have right := actual_invisible_coloring o.1 g.diagonal g.valid _ o.1.2.2.rightSquare o.1.2.2.rightCircle (Or.inr rfl)
  change remainingOccupiedIndex o.1 (mkCount o.2)=F at mode
  rw [g.rows,g.cols,mode] at left right
  exact ⟨⟨fun _ hs => (row _ hs).1,fun _ hc => (col _ hc).1,left⟩,
    fun _ hs => (row _ hs).2,fun _ hc => (col _ hc).2,right⟩

/-- The positive coefficient mass of one fully specified labeled input. -/
noncomputable def inputMass (f : DerivationTree →₀ ℝ) (X : Σ t : f.support,(T t.val).Labeling d m) : ℝ :=
  fourierWeight ((T X.1.val).placedIndex (Cactus.encode_index_le_two _) X.2.1 X.2.2)*(f X.1.val)^2/orbitPrice X.1.val

private theorem inputMass_nonneg (f : DerivationTree →₀ ℝ) (X : Σ t : f.support,(T t.val).Labeling d m) : 0≤ inputMass f X := by
  apply div_nonneg _ (orbitPrice_pos _).le
  exact mul_nonneg (by dsimp [fourierWeight];positivity) (sq_nonneg _)

noncomputable def inputArray (X : Σ t : f.support,(T t.val).Labeling d m) : FourierIndex d m :=
  (T X.1.val).placedIndex (Cactus.encode_index_le_two X.1.val) X.2.1 X.2.2

noncomputable def rootedEnd (b : Bool) (t : DerivationTree) := if b then (T t).right else (T t).left

noncomputable def compatibleInput (b : Bool) (i : Fin d) (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) (Q : Finset (Fin d))
    (X : Σ t : f.support,(T t.val).Labeling d m) (G : FourierIndex d m) : Prop :=
  X.2.2 (rootedEnd b X.1.val)=i ∧ interfaceInput X.1.val X.2 F P Q ∧ outsideInput F (inputArray X)=G

/-- Every chart is reconstructed in its two squared norms from
independently completed input trees. The glue label is determined by each
completed input separately and carries no dimension factor. -/
theorem total_visible_one_tree (f : DerivationTree →₀ ℝ) (b : Bool) (i : Fin d) (F : Fin m → Fin d → Fin 5)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (U : FourierIndex d m) (zero : ∀s c,F s c=0 → U s c=0) :
    (∑j,restrictedMass (invisibleCells F)ᶜ U*oneTreeInteriorMass f (if b then j else i) (if b then i else j)
      (invisibleCells F) U (interfaceAmplitude f F P Q))=
    ∑X : Σ t : f.support,(T t.val).Labeling d m, if compatibleInput b i F P Q X U then inputMass f X else 0 := by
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
      then fourierWeight G*(interfaceAmplitude f F P Q t L)^2/orbitPrice t.val else 0)=
    if compatibleInput b i F P Q X U then inputMass f X else 0
  simp_rw [ext]
  have sumLeft (a c : Fin d) (w : ℝ) :
      (∑j, if a=i ∧ c=j then w else 0)=if a=i then w else 0 := by
    by_cases h : a=i <;> simp [h]
  have sumRight (a c : Fin d) (w : ℝ) :
      (∑j, if a=j ∧ c=i then w else 0)=if c=i then w else 0 := by
    by_cases h : c=i <;> simp [h]
  cases b <;> by_cases good : interfaceInput t.val L F P Q <;> by_cases hmatch : outsideInput F G=U <;>
    simp [compatibleInput,interfaceAmplitude,rootedEnd,inputMass,X,G,good,hmatch] <;>
    first | exact sumLeft _ _ _ | exact sumRight _ _ _ | rfl


/-- Summing all exterior charts retains precisely the output modes compatible
with each pair of labeled completions. Each pair of exterior arrays is counted
once for a given mode. -/
private theorem sum_distinct_visible_charts {X Y Φ α β : Type*} [Fintype X] [Fintype Y] [Fintype Φ]
    [DecidableEq α] [DecidableEq β]
    (C : Φ → Finset (α × β)) (L : Φ → X → α) (R : Φ → Y → β)
    (l : Φ → X → Prop) (r : Φ → Y → Prop) [∀F,DecidablePred (l F)] [∀F,DecidablePred (r F)]
    (a : X → ℝ) (b : Y → ℝ) :
    (∑F,∑p∈C F,
      (∑x,if l F x ∧ L F x=p.1 then a x else 0)*(∑y,if r F y ∧ R F y=p.2 then b y else 0)) =
    ∑x,∑y,((Finset.univ.filter (fun F => l F x ∧ r F y ∧ (L F x,R F y)∈C F)).card:ℝ)*(a x*b y) := by
  classical
  let g := fun (F : Φ) (p : α × β) (x : X) (y : Y) => (if l F x ∧ L F x=p.1 then a x else 0)*(if r F y ∧ R F y=p.2 then b y else 0)
  have fixed (F x y) : (∑p∈C F,g F p x y)=if l F x ∧ r F y ∧ (L F x,R F y)∈C F then a x*b y else 0 := by
    by_cases hl : l F x <;> by_cases hr : r F y
    · have each (p : α × β) : g F p x y=if (L F x,R F y)=p then a x*b y else 0 := by
        by_cases h₁ : L F x=p.1 <;> by_cases h₂ : R F y=p.2 <;> simp [g,hl,hr,Prod.ext_iff,h₁,h₂]
      simp_rw [each]
      simp [hl,hr,Finset.sum_ite_eq]
    · simp [g,hl,hr]
    · simp [g,hl,hr]
    · simp [g,hl,hr]
  have switch (F) : (∑p∈C F,(∑x,if l F x ∧ L F x=p.1 then a x else 0)*(∑y,if r F y ∧ R F y=p.2 then b y else 0))=
      ∑x,∑y,if l F x ∧ r F y ∧ (L F x,R F y)∈C F then a x*b y else 0 := by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    change (∑p∈C F,∑x,∑y,g F p x y)=_
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun y _ => fixed F x y)
  simp_rw [switch]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

/-- Placed arrays from a pair of independent completions matching a
physical chart have a unique visible output away from cells of the
left constituent on a shared row. -/
private theorem compatible_input_output (o : MarkedPair f d m) {i F P Q} (g : RealizesVisibleInterface o i F P Q)
    (A B : FourierIndex d m) (left : outsideInput F A=outsideInput F (leftF o.1)) (right : outsideInput F B=outsideInput F (rightF o.1)) :
    ∀s c,F s c≠0 → (A s c≠0 ∨ B s c≠0) ∧ ((s∉P ∨ A s c=0) → (F s c).val=(A s c).val+(B s c).val) := by
  intro s c hf
  have eL : A s c=leftF o.1 s c := by simpa [outsideInput,hf] using congrFun (congrFun left s) c
  have eR : B s c=rightF o.1 s c := by simpa [outsideInput,hf] using congrFun (congrFun right s) c
  have mode : remainingOccupiedIndex o.1 (mkCount o.2)=F := g.mode
  have bal := occupied_cell_balance o.1 g.valid s c
  have ⟨h₁,h₂⟩ := g.valid s c
  change (remainingOccupiedIndex o.1 (mkCount o.2) s c).val+2*mkCount o.2 s c=(leftF o.1 s c).val+(rightF o.1 s c).val at bal
  rw [mode,←eL,←eR] at bal
  rw [←eL] at h₁
  rw [←eR] at h₂
  have nz : (F s c).val≠0 := fun he => hf (Fin.ext he)
  constructor
  · by_contra! he
    simp only [he.1,he.2,Fin.val_zero,Nat.zero_add] at bal
    omega
  · intro excl
    have k0 : mkCount o.2 s c=0 := by
      by_contra hn
      have l : A s c≠0 := fun he => by rw [he] at h₁;exact hn (Nat.eq_zero_of_le_zero h₁)
      have r : B s c≠0 := fun he => by rw [he] at h₂;exact hn (Nat.eq_zero_of_le_zero h₂)
      have inside : s∈P := by
        rw [←g.rows]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,mode ▸ hf,eL ▸ l⟩,c,mode ▸ hf,eR ▸ r⟩
      exact excl.elim (fun hh => hh inside) l
    simpa only [k0,mul_zero,add_zero] using bal


private noncomputable def completionPair (f : DerivationTree →₀ ℝ) (F : Fin m → Fin d → Fin 5) (o : MarkedPair f d m) :=
  (outsideInput F (leftF o.1),outsideInput F (rightF o.1))

private noncomputable def modalChart (f : DerivationTree →₀ ℝ) (E : Finset (MarkedPair f d m)) (F : Fin m → Fin d → Fin 5) :=
  (E.filter (fun o => mkMode o.1 o.2=F)).image (completionPair f F)

private def inputRootPin (b : Bool) (i : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d))
    (X : Σ t : f.support,(T t.val).Labeling d m) : Prop :=
  X.2.2 (rootedEnd b X.1.val)=i ∧ (∀s∈P,s∈Set.range X.2.1) ∧ (∀c∈Q,c∈Set.range X.2.2)

private noncomputable def coloredRoot (b : Bool) (i : Fin d) (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) (Q : Finset (Fin d))
    (X : Σ t : f.support,(T t.val).Labeling d m) : Prop := X.2.2 (rootedEnd b X.1.val)=i ∧ interfaceInput X.1.val X.2 F P Q

private theorem compressed_chart_output_mass (f : DerivationTree →₀ ℝ) (i : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d))
    (E : Finset (MarkedPair f d m)) (good : ∀o∈E,RealizesVisibleInterface o i (mkMode o.1 o.2) P Q) :
    (∑F,∑p∈modalChart f E F,
      (∑x,if compatibleInput false i F P Q x p.1 then inputMass f x else 0)*
      (∑y,if compatibleInput true i F P Q y p.2 then inputMass f y else 0)) ≤
    ((2:ℝ)^(1+4*P.card+2*Q.card))^2*5^(4*P.card)*
    rootedPinMass f (fun t => (T t.val).left) i P Q*rootedPinMass f (fun t => (T t.val).right) i P Q := by
  classical
  let V := Σ t : f.support,(T t.val).Labeling d m
  let B := (2^(1+4*P.card+2*Q.card))^2*5^(4*P.card)
  let O (x y : V) := Finset.univ.filter (fun F => coloredRoot false i F P Q x ∧ coloredRoot true i F P Q y ∧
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
      have g : RealizesVisibleInterface o i F P Q := mode ▸ good o ho
      exact compatible_input_output o g (inputArray x) (inputArray y) (congrArg Prod.fst eq).symm (congrArg Prod.snd eq).symm
  let wt (b : Bool) (x : V) := if inputRootPin b i P Q x then inputMass f x else 0
  have pos (b : Bool) (x : V) : 0≤ wt b x := by dsimp [wt];split_ifs;exact inputMass_nonneg ..;exact le_rfl
  have each (x y : V) : ((O x y).card:ℝ)*(inputMass f x*inputMass f y)≤(B:ℝ)*(wt false x*wt true y) := by
    by_cases ne : (O x y).Nonempty
    · obtain ⟨F,hF⟩ := ne
      have ⟨l,r,_⟩ := (Finset.mem_filter.mp hF).2
      have hl : inputRootPin false i P Q x := ⟨l.1,l.2.1,l.2.2.1⟩
      have hr : inputRootPin true i P Q y := ⟨r.1,r.2.1,r.2.2.1⟩
      simp only [wt,hl,hr,if_true]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count x y) (mul_nonneg (inputMass_nonneg ..) (inputMass_nonneg ..))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pos ..) (pos ..))
  have applySum := sum_distinct_visible_charts (modalChart f E) (fun F (x : V) => outsideInput F (inputArray x))
    (fun F (x : V) => outsideInput F (inputArray x)) (fun F => coloredRoot false i F P Q) (fun F => coloredRoot true i F P Q) (inputMass f) (inputMass f)
  have matchEq (b : Bool) (F : Fin m → Fin d → Fin 5) (x : V) (U : FourierIndex d m) :
      compatibleInput b i F P Q x U ↔ coloredRoot b i F P Q x ∧ outsideInput F (inputArray x)=U := and_assoc.symm
  simp_rw [matchEq]
  rw [applySum]
  change (∑x : V,∑y : V,((O x y).card:ℝ)*(inputMass f x*inputMass f y))≤_
  apply (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => each x y))).trans_eq
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  have massEq (b : Bool) : (∑x : V,wt b x)=rootedPinMass f (fun t => rootedEnd b t.val) i P Q := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro L _
    by_cases h : L.2 (rootedEnd b t.val)=i ∧ (∀s∈P,s∈Set.range L.1) ∧ (∀c∈Q,c∈Set.range L.2)
    · simp only [wt,inputRootPin,inputMass,h,ite_true]
    · simp only [wt,inputRootPin,inputMass,h,ite_false]
  have left := massEq false
  have right := massEq true
  rw [left,right]
  simp only [rootedEnd,Bool.false_eq_true,ite_false,ite_true]
  push_cast [B]
  ring


private theorem chart_at_mode (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ)
    (ha : ∀o∈E,|a o|≤|f o.1.1.val| * |f o.1.2.1.val|)
    (good : ∀o∈E,RealizesVisibleInterface o i (mkMode o.1 o.2) P Q) (F : Fin m → Fin d → Fin 5) :
    (∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F)≤
      (9:ℝ)^(68*(1+P.card+Q.card))*8^(4*P.card)*
      ∑p∈modalChart f E F,
        (∑x,if compatibleInput false i F P Q x p.1 then inputMass f x else 0)*
        (∑y,if compatibleInput true i F P Q y p.2 then inputMass f y else 0) := by
  classical
  let S := E.filter (fun o => mkMode o.1 o.2=F)
  let G := modalChart f E F
  let W := interfaceAmplitude f F P Q
  let part (p : FourierIndex d m × FourierIndex d m) := S.filter (fun o => completionPair f F o=p)
  let A p := ∑o∈part p,a o*mkCoeff o.1 o.2
  let B (p : FourierIndex d m × FourierIndex d m) := (∑x,if compatibleInput false i F P Q x p.1 then inputMass f x else 0)*
        (∑y,if compatibleInput true i F P Q y p.2 then inputMass f y else 0)
  have nice (o) (hs : o∈S) : RealizesVisibleInterface o i F P Q := (Finset.mem_filter.mp hs).2 ▸ good o (Finset.mem_filter.mp hs).1
  have count : (G.card:ℝ)≤(9:ℝ)^(68*(1+P.card+Q.card)) := by exact_mod_cast exterior_pairs_card_le S i F P Q nice
  have cost (p) (hp : p∈G) : (A p)^2*mass (naturals F)≤8^(4*P.card)*B p := by
    have chart (o) (ho : o∈part p) : RealizesVisibleInterface o i F P Q ∧
        outsideInput F (leftF o.1)=p.1 ∧ outsideInput F (rightF o.1)=p.2 := by
      have ⟨he,hp⟩ := Finset.mem_filter.mp ho
      exact ⟨nice o he,congrArg Prod.fst hp,congrArg Prod.snd hp⟩
    have mask (o) (ho : o∈part p) : |a o|≤|W o.1.1 (o.1.2.2.leftSquare,o.1.2.2.leftCircle)| * |W o.1.2.1 (o.1.2.2.rightSquare,o.1.2.2.rightCircle)| := by
      have ok := original_interface_inputs o (chart o ho).1
      simpa only [W,interfaceAmplitude,ok.1,ok.2,if_true] using ha o (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).1
    have Z := coherent_visible_chart f hf i F P Q p.1 p.2 (part p) a W W mask chart
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hp
    have zeros (b : Bool) (U : FourierIndex d m) (he : outsideInput F (singleSideArray w.1 b)=U) :
        ∀s c,F s c=0 → U s c=0 := by
      intro s c h
      rw [←he]
      simp [outsideInput,h]
    have l := total_visible_one_tree f false i F P Q p.1 (zeros false _ (congrArg Prod.fst e))
    have r := total_visible_one_tree f true i F P Q p.2 (zeros true _ (congrArg Prod.snd e))
    simp only [Bool.false_eq_true,if_false,if_true] at l r
    simpa only [A,W,←l,←r,B,mul_assoc] using Z
  have pos (p) : 0≤ B p := mul_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs;exact inputMass_nonneg ..;exact le_rfl))
    (Finset.sum_nonneg (fun _ _ => by split_ifs;exact inputMass_nonneg ..;exact le_rfl))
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
theorem fixed_interface_second (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ)
    (ha : ∀o∈E,|a o|≤|f o.1.1.val| * |f o.1.2.1.val|)
    (good : ∀o∈E,RealizesVisibleInterface o i (mkMode o.1 o.2) P Q) :
    (∑F,(∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F))≤
      (9:ℝ)^(84*(1+P.card+Q.card))*rootedPinMass f (fun t => (T t.val).left) i P Q*rootedPinMass f (fun t => (T t.val).right) i P Q := by
  let L := rootedPinMass f (fun t => (T t.val).left) i P Q
  let R := rootedPinMass f (fun t => (T t.val).right) i P Q
  have a₀ : 0≤ L := rootedPinMass_nonneg ..
  have b₀ : 0≤ R := rootedPinMass_nonneg ..
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun F _ => chart_at_mode f hf i P Q E a ha good F)
  rw [←Finset.mul_sum] at g
  have hh := g.trans (mul_le_mul_of_nonneg_left (compressed_chart_output_mass f i P Q E good) (by positivity))
  let h := P.card
  let k := Q.card
  have power : (9:ℝ)^(68*(1+h+k))*8^(4*h)*((2^(1+4*h+2*k))^2*5^(4*h))≤9^(84*(1+h+k)) := by
    have x := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) (by norm_num : (8:ℝ)≤9) (4*h)
    have y := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤9) (1+4*h+2*k)
    have z := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) (by norm_num : (5:ℝ)≤9) (4*h)
    calc (9:ℝ)^(68*(1+h+k))*8^(4*h)*((2^(1+4*h+2*k))^2*5^(4*h))≤(9:ℝ)^(68*(1+h+k))*9^(4*h)*((9^(1+4*h+2*k))^2*9^(4*h)) := by gcongr
         _=(9:ℝ)^(68*(1+h+k)+4*h+(1+4*h+2*k)*2+4*h) := by simp [pow_add,pow_mul];ring
         _≤(9:ℝ)^(84*(1+h+k)) := pow_le_pow_right₀ (by norm_num) (by omega)
  apply hh.trans
  change _*( _ * L*R)≤_*L*R
  calc _=((9:ℝ)^(68*(1+h+k))*8^(4*h)*((2^(1+4*h+2*k))^2*5^(4*h)))*L*R := by ring
       _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right power a₀) b₀


private noncomputable def interfaceTag (o : MarkedPair f d m) :=
  (visibleSharedRows o.1 (mkCount o.2),visibleSharedInternalColumns o.1 (mkCount o.2))

private noncomputable def outputColumns (F : Fin m → Fin d → Fin 5) := Finset.univ.filter (fun c => ∃s,F s c≠0)

private theorem visible_names_at_mode (f : DerivationTree →₀ ℝ) {S : ℕ} (cut : ∀t∈f.support,t.cost≤ S)
    (o : MarkedPair f d m) :
    (visibleRows (mkMode o.1 o.2)).card≤2*S ∧ (outputColumns (mkMode o.1 o.2)).card≤4*S+2 := by
  have h₁ := cut o.1.1.val o.1.1.property
  have h₂ := cut o.1.2.1.val o.1.2.1.property
  refine ⟨(visible_card o.1 o.2).trans (by omega),?_⟩
  let L := Finset.univ.image o.1.2.2.leftCircle
  let R := Finset.univ.image o.1.2.2.rightCircle
  have sub : outputColumns (mkMode o.1 o.2)⊆L∪R := by
    intro c hc
    obtain ⟨s,hs⟩ := (Finset.mem_filter.mp hc).2
    by_contra hn
    have l : c∉Set.range o.1.2.2.leftCircle := by rintro ⟨x,rfl⟩;exact hn (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have r : c∉Set.range o.1.2.2.rightCircle := by rintro ⟨x,rfl⟩;exact hn (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hl : leftF o.1 s c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ l
    have hr : rightF o.1 s c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ r
    exact hs (Fin.ext (by simp [mkMode,remainingOccupiedIndex,occupiedLeadingIndex,hl,hr]))
  have bd := (Finset.card_le_card sub).trans (Finset.card_union_le L R)
  simp only [L,R,Finset.card_image_of_injective _ o.1.2.2.leftCircle.injective,Finset.card_image_of_injective _ o.1.2.2.rightCircle.injective,
    Finset.card_univ,Fintype.card_fin,Cactus.encode_circles] at bd
  omega

/-- The choice of the shared physical labels at a fixed output costs only
one tree-size factor per row and coordinate when applying Cauchy–Schwarz. -/
private theorem interface_tags_card (f : DerivationTree →₀ ℝ) {S : ℕ} (cut : ∀t∈f.support,t.cost≤ S)
    (E : Finset (MarkedPair f d m)) {h k : ℕ} (F : Fin m → Fin d → Fin 5)
    (good : ∀o∈E,mkMode o.1 o.2=F ∧ (interfaceTag o).1.card=h ∧ (interfaceTag o).2.card=k) :
    (E.image interfaceTag).card≤(4*S+2)^(h+k) := by
  classical
  by_cases he : E.Nonempty
  · obtain ⟨o,ho⟩ := he
    let R := (visibleRows F).powersetCard h
    let C := (outputColumns F).powersetCard k
    have sub : E.image interfaceTag⊆R×ˢC := by
      rintro p hp
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hf,hr,hc⟩ := good w hw
      have eq : remainingOccupiedIndex w.1 (mkCount w.2)=F := hf
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        refine ⟨fun r h => ?_,hr⟩
        obtain ⟨j,hp,_⟩ := (Finset.mem_filter.mp h).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,eq ▸ hp⟩
      · apply Finset.mem_powersetCard.mpr
        refine ⟨fun c h => ?_,hc⟩
        obtain ⟨s,hp,_⟩ := (Finset.mem_filter.mp h).2.2.2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,eq ▸ hp⟩
    have names := visible_names_at_mode f cut o
    rw [(good o ho).1] at names
    have a := Nat.choose_le_pow (visibleRows F).card h
    have b := Nat.choose_le_pow (outputColumns F).card k
    calc _≤ R.card*C.card := (Finset.card_le_card sub).trans_eq (Finset.card_product R C)
         _≤(4*S+2)^h*(4*S+2)^k := by
           simp only [R,C,Finset.card_powersetCard]
           exact Nat.mul_le_mul (a.trans (Nat.pow_le_pow_left (by omega) h)) (b.trans (Nat.pow_le_pow_left names.2 k))
         _=_ := (pow_add ..).symm
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]


private theorem binned_mode_price (f : DerivationTree →₀ ℝ) {S : ℕ} (cut : ∀t∈f.support,t.cost≤ S)
    (i : Fin d) (h k : ℕ) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ)
    (good : ∀o∈E,o.1.source=i ∧ (interfaceTag o).1.card=h ∧ (interfaceTag o).2.card=k) (F : Fin m → Fin d → Fin 5) :
    (∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F)≤
      (4*(S:ℝ)+2)^(h+k)*
        ∑P∈(Finset.univ : Finset (Fin m)).powersetCard h,∑Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ i∉Q),
        (∑o∈(E.filter (fun o => interfaceTag o=(P,Q))).filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F) := by
  classical
  let B := E.filter (fun o => mkMode o.1 o.2=F)
  let D := B.image interfaceTag
  let rows := (Finset.univ : Finset (Fin m)).powersetCard h
  let cols := ((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ i∉Q)
  let χ := fun p => ∑o∈B.filter (fun o => interfaceTag o=p),a o*mkCoeff o.1 o.2
  let M := mass (naturals F)
  have hm : 0≤ M := by dsimp [M,mass,weight];positivity
  have count : (D.card:ℝ)≤(4*(S:ℝ)+2)^(h+k) := by
    exact_mod_cast interface_tags_card f cut B F (fun o ho => ⟨(Finset.mem_filter.mp ho).2,(good o (Finset.mem_filter.mp ho).1).2⟩)
  have sub : D⊆rows×ˢcols := by
    intro p hp
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hp
    have ⟨hi,hr,hc⟩ := good o (Finset.mem_filter.mp ho).1
    have hnot : i∉(interfaceTag o).2 := by
      intro hh
      exact (Finset.mem_filter.mp hh).2.1 hi.symm
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,hnot,hnot⟩⟩
  have regroup := Finset.sum_fiberwise_of_maps_to (s:=B) (t:=D) (g:=interfaceTag) (fun _ hy => Finset.mem_image_of_mem _ hy) (fun o => a o*mkCoeff o.1 o.2)
  change (∑p∈D,χ p)=_ at regroup
  rw [←regroup]
  have cs := mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq (s:=D) (f:=χ)) hm
  rw [mul_assoc,Finset.sum_mul] at cs
  apply cs.trans
  have widen := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => (χ p)^2*M) sub (fun p _ _ => mul_nonneg (sq_nonneg _) hm)
  have swap (p) : B.filter (fun o => interfaceTag o=p)=(E.filter (fun o => interfaceTag o=p)).filter (fun o => mkMode o.1 o.2=F) := by ext; simp [B,and_assoc,and_comm,and_left_comm]
  apply (mul_le_mul count widen (Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) hm)) (by positivity)).trans_eq
  simp only [Finset.sum_product,χ,swap,rows,cols,M]

/-- A complete bin of visible shared vertices costs one cutoff-sized
choice per vertex. The two independent rooted input masses retain the
exact probabilities of their simultaneous occurrence on both trees. -/
theorem summable_interface_bin (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) {S : ℕ} (cut : ∀t∈f.support,t.cost≤ S)
    (i : Fin d) (h k : ℕ) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ) (ha : ∀o∈E,|a o|≤|f o.1.1.val| * |f o.1.2.1.val|)
    (good : ∀o∈E, RealizesVisibleInterface o i (mkMode o.1 o.2) (interfaceTag o).1 (interfaceTag o).2 ∧
      (interfaceTag o).1.card=h ∧ (interfaceTag o).2.card=k) :
    (∑F,(∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F))≤
      ((9:ℝ)^85)^(h+k+1)*(2*(S:ℝ)+2)^(h+k)*
      ∑P∈(Finset.univ : Finset (Fin m)).powersetCard h,
        ∑Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ i∉Q),
        rootedPinMass f (fun t => (T t.val).left) i P Q*rootedPinMass f (fun t => (T t.val).right) i P Q := by
  classical
  let rows := (Finset.univ : Finset (Fin m)).powersetCard h
  let cols := ((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ i∉Q)
  let E' := fun p : Finset (Fin m) × Finset (Fin d) => E.filter (fun o => interfaceTag o=p)
  let v (F) p := (∑o∈(E' p).filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F)
  let w (p : Finset (Fin m) × Finset (Fin d)) := rootedPinMass f (fun t => (T t.val).left) i p.1 p.2*rootedPinMass f (fun t => (T t.val).right) i p.1 p.2
  have wp (p) : 0≤ w p := mul_nonneg (rootedPinMass_nonneg ..) (rootedPinMass_nonneg ..)
  have each (P) (hp : P∈rows) (Q) (hq : Q∈cols) : (∑F,v F (P,Q))≤9^(84*(1+h+k))*w (P,Q) := by
    have g (o) (ho : o∈E' (P,Q)) : RealizesVisibleInterface o i (mkMode o.1 o.2) P Q := by
      obtain ⟨hx,e⟩ := Finset.mem_filter.mp ho
      have r := (good o hx).1
      rwa [show (interfaceTag o).1=P from congrArg Prod.fst e,show (interfaceTag o).2=Q from congrArg Prod.snd e] at r
    have fixed := fixed_interface_second f hf i P Q (E' (P,Q)) a (fun o ho => ha o (Finset.mem_filter.mp ho).1) g
    rw [(Finset.mem_powersetCard.mp hp).2,(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2,mul_assoc] at fixed
    exact fixed
  have bin := Finset.sum_le_sum (s:=Finset.univ) (fun F _ => binned_mode_price f cut i h k E a (fun o ho => ⟨(good o ho).1.source,(good o ho).2⟩) F)
  rw [←Finset.mul_sum] at bin
  have sw : (∑F,∑P∈rows,∑Q∈cols,v F (P,Q))=∑P∈rows,∑Q∈cols,∑F,v F (P,Q) := by rw [Finset.sum_comm];exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  change _≤(4*(S:ℝ)+2)^(h+k)*(∑F,∑P∈rows,∑Q∈cols,v F (P,Q)) at bin
  rw [sw] at bin
  have pt := Finset.sum_le_sum (fun P hp => Finset.sum_le_sum (fun Q hq => each P hp Q hq))
  simp only [←Finset.mul_sum] at pt
  apply (bin.trans (mul_le_mul_of_nonneg_left pt (by positivity))).trans
  have base : 4*(S:ℝ)+2≤9*(2*(S:ℝ)+2) := by linarith [(Nat.cast_nonneg S:0≤(S:ℝ))]
  have factor := pow_le_pow_left₀ (by positivity : 0≤4*(S:ℝ)+2) base (h+k)
  have pow' : (4*(S:ℝ)+2)^(h+k)*9^(84*(1+h+k))≤((9:ℝ)^85)^(h+k+1)*(2*(S:ℝ)+2)^(h+k) := by
    apply (mul_le_mul_of_nonneg_right factor (by positivity)).trans
    rw [mul_pow,←pow_mul]
    have eq : (9:ℝ)^(h+k)*(2*(S:ℝ)+2)^(h+k)*9^(84*(1+h+k))=9^(h+k+84*(1+h+k))*(2*(S:ℝ)+2)^(h+k) := by rw [pow_add];ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right pow' (Finset.sum_nonneg (fun P _ => Finset.sum_nonneg (fun Q _ => wp (P,Q))))

end EllipsoidFitting.Roadmap.FirstFluctuation
