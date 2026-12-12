import roadmap.critical_matrix_interface

/-! # Fourier second moments at two exterior indices -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators NNReal ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T from roadmap.critical_nonback_geometry
open private mkCount mkMode mkCoeff from roadmap.critical_diagonal_two_columns
open private naturals from roadmap.critical_occupied_leading_energy
open private singleSideArray from roadmap.critical_visible_interface
open private pair_projection_injective inputMass_nonneg sum_distinct_visible_charts completionPair modalChart inputRootPin coloredRoot from roadmap.critical_interface_bin
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem pinned_endpoint_chart (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i j jEnd : Fin d) (F : Fin m → Fin d → Fin 5) (L U : FourierIndex d m) (E : Finset (MarkedPair f d m))
    (a : MarkedPair f d m → ℝ) (bₗ bᵣ : SingleTreeAmplitude f d m)
    (ha : ∀o∈E,|a o|≤|bₗ o.1.1 (o.1.2.2.leftSquare,o.1.2.2.leftCircle)| * |bᵣ o.1.2.1 (o.1.2.2.rightSquare,o.1.2.2.rightCircle)|)
    (hE : ∀o∈E,o.1.source=i ∧ o.1.glue=j ∧ o.1.target=jEnd ∧ mkMode o.1 o.2=F ∧
      (∀s c,F s c≠0 → leftF o.1 s c=L s c) ∧ (∀s c,F s c≠0 → rightF o.1 s c=U s c) ∧ ValidCellContractions o.1 (mkCount o.2)) :
    let I := invisibleCells F
    (∑o∈E,a o*mkCoeff o.1 o.2)^2*mass (naturals F)≤
      8^(Iᶜ.filter (fun p => L p.1 p.2≠0 ∧ U p.1 p.2≠0)).card*
      (restrictedMass Iᶜ L*oneTreeInteriorMass f i j I L bₗ)*(restrictedMass Iᶜ U*oneTreeInteriorMass f j jEnd I U bᵣ) := by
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
  apply physical_invisible_contraction_sq_le f hf i j jEnd F L U el _ bₗ bᵣ k (fun z hz => ha _ (pick hz))
  · intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hE _ (pick hz)
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  · exact fun z hz => (hE _ (pick hz)).2.2.2.2.2.2

/-- The glue name is shared before squaring. Summing it by Cauchy–Schwarz
leaves independent completed tree masses pinned only at the source. -/
theorem coherent_endpoint_chart (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i jEnd : Fin d) (F : Fin m → Fin d → Fin 5) (P : Finset (Fin m)) (Q : Finset (Fin d)) (L U : FourierIndex d m)
    (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ) (bₗ bᵣ : SingleTreeAmplitude f d m)
    (ha : ∀o∈E,|a o|≤|bₗ o.1.1 (o.1.2.2.leftSquare,o.1.2.2.leftCircle)| * |bᵣ o.1.2.1 (o.1.2.2.rightSquare,o.1.2.2.rightCircle)|)
    (hE : ∀o∈E,EndpointInterface o i jEnd F P Q ∧ outsideInput F (leftF o.1)=L ∧ outsideInput F (rightF o.1)=U) :
    let I := invisibleCells F
    (∑o∈E,a o*mkCoeff o.1 o.2)^2*mass (naturals F)≤8^(4*P.card)*
      (∑j,restrictedMass Iᶜ L*oneTreeInteriorMass f i j I L bₗ)*(∑j,restrictedMass Iᶜ U*oneTreeInteriorMass f j jEnd I U bᵣ) := by
  classical
  intro I
  let B := fun j => E.filter (fun o => o.1.glue=j)
  let Wl := fun j => restrictedMass Iᶜ L*oneTreeInteriorMass f i j I L bₗ
  let Wr := fun j => restrictedMass Iᶜ U*oneTreeInteriorMass f j jEnd I U bᵣ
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
      have massBound := pinned_endpoint_chart f hf i j jEnd F L U (B j) a bₗ bᵣ (fun w hw => ha w (Finset.mem_filter.mp hw).1) (fun w hw => by
        have g := (e w hw).1
        exact ⟨g.source,(Finset.mem_filter.mp hw).2,g.target,g.mode,fun s c hv => (actual hw s c hv).1,fun s c hv => (actual hw s c hv).2,g.valid⟩)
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
    (fun j _ => Wpos U j jEnd bᵣ) (fun j _ => term j)
  have regroup : (∑j,v j)=∑o∈E,a o*mkCoeff o.1 o.2 := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [←Finset.mul_sum,←Finset.mul_sum,mul_pow,Real.sq_sqrt Mpos,regroup] at all
  simpa [M,Wl,Wr,mul_comm M] using all

private theorem original_endpoint_inputs (o : MarkedPair f d m) {i jEnd F P Q} (g : EndpointInterface o i jEnd F P Q) :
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
    rcases Finset.mem_union.mp hc with inner|boundary
    · obtain ⟨_,_,⟨a,_,ha⟩,b,_,hb⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp inner).2).2
      constructor
      · by_contra hn
        exact ha ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn)
      · by_contra hn
        exact hb ((T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn)
    · exact (mem_shared z c).mp (Finset.mem_inter.mp boundary).2
  have left := two_endpoint_invisible_coloring o.1 g.valid _ o.1.2.2.leftSquare o.1.2.2.leftCircle (Or.inl rfl)
  have right := two_endpoint_invisible_coloring o.1 g.valid _ o.1.2.2.rightSquare o.1.2.2.rightCircle (Or.inr rfl)
  change remainingOccupiedIndex o.1 (mkCount o.2)=F at mode
  rw [g.rows,g.cols,mode] at left right
  exact ⟨⟨fun _ hs => (row _ hs).1,fun _ hc => (col _ hc).1,left⟩,
    fun _ hs => (row _ hs).2,fun _ hc => (col _ hc).2,right⟩

private theorem compatible_endpoint_output (o : MarkedPair f d m) {i jEnd F P Q} (g : EndpointInterface o i jEnd F P Q)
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

private theorem compressed_endpoint_mass (f : DerivationTree →₀ ℝ) (i jEnd : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d))
    (E : Finset (MarkedPair f d m)) (good : ∀o∈E,EndpointInterface o i jEnd (mkMode o.1 o.2) P Q) :
    (∑F,∑p∈modalChart f E F,
      (∑x,if compatibleInput false i F P Q x p.1 then inputMass f x else 0)*
      (∑y,if compatibleInput true jEnd F P Q y p.2 then inputMass f y else 0)) ≤
    ((2:ℝ)^(1+4*P.card+2*Q.card))^2*5^(4*P.card)*
    rootedPinMass f (fun t => (T t.val).left) i P Q*rootedPinMass f (fun t => (T t.val).right) jEnd P Q := by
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
  let wt (b : Bool) (x : V) := if inputRootPin b (if b then jEnd else i) P Q x then inputMass f x else 0
  have pos (b : Bool) (x : V) : 0≤ wt b x := by
    by_cases hit : inputRootPin b (if b then jEnd else i) P Q x
    · simpa only [wt,hit,ite_true] using inputMass_nonneg f x
    · simp only [wt,hit,ite_false,le_refl]
  have each (x y : V) : ((O x y).card:ℝ)*(inputMass f x*inputMass f y)≤(B:ℝ)*(wt false x*wt true y) := by
    by_cases ne : (O x y).Nonempty
    · obtain ⟨F,hF⟩ := ne
      have ⟨l,r,_⟩ := (Finset.mem_filter.mp hF).2
      have hl : inputRootPin false i P Q x := ⟨l.1,l.2.1,l.2.2.1⟩
      have hr : inputRootPin true jEnd P Q y := ⟨r.1,r.2.1,r.2.2.1⟩
      simp only [wt,Bool.false_eq_true,ite_false,ite_true,hl,hr,if_true]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count x y) (mul_nonneg (inputMass_nonneg ..) (inputMass_nonneg ..))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pos ..) (pos ..))
  have applySum := sum_distinct_visible_charts (modalChart f E) (fun F (x : V) => outsideInput F (inputArray x))
    (fun F (x : V) => outsideInput F (inputArray x)) (fun F => coloredRoot false i F P Q) (fun F => coloredRoot true jEnd F P Q) (inputMass f) (inputMass f)
  have matchEq (b : Bool) (endpoint : Fin d) (F : Fin m → Fin d → Fin 5) (x : V) (U : FourierIndex d m) :
      compatibleInput b endpoint F P Q x U ↔ coloredRoot b endpoint F P Q x ∧ outsideInput F (inputArray x)=U := and_assoc.symm
  simp_rw [matchEq]
  rw [applySum]
  change (∑x : V,∑y : V,((O x y).card:ℝ)*(inputMass f x*inputMass f y))≤_
  apply (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => each x y))).trans_eq
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  have massEq (b : Bool) : (∑x : V,wt b x)=rootedPinMass f (fun t => rootedEnd b t.val) (if b then jEnd else i) P Q := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro L _
    by_cases h : L.2 (rootedEnd b t.val)=(if b then jEnd else i) ∧ (∀s∈P,s∈Set.range L.1) ∧ (∀c∈Q,c∈Set.range L.2)
    · simp only [wt,inputRootPin,inputMass,h,ite_true]
    · simp only [wt,inputRootPin,inputMass,h,ite_false]
  have left := massEq false
  have right := massEq true
  rw [left,right]
  simp only [rootedEnd,Bool.false_eq_true,ite_false,ite_true]
  push_cast [B]
  ring

private theorem endpoint_chart_at_mode (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i jEnd : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ)
    (ha : ∀o∈E,|a o|≤|f o.1.1.val| * |f o.1.2.1.val|)
    (good : ∀o∈E,EndpointInterface o i jEnd (mkMode o.1 o.2) P Q) (F : Fin m → Fin d → Fin 5) :
    (∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F)≤
      (9:ℝ)^(264*(1+P.card+Q.card))*8^(4*P.card)*
      ∑p∈modalChart f E F,
        (∑x,if compatibleInput false i F P Q x p.1 then inputMass f x else 0)*
        (∑y,if compatibleInput true jEnd F P Q y p.2 then inputMass f y else 0) := by
  classical
  let S := E.filter (fun o => mkMode o.1 o.2=F)
  let G := modalChart f E F
  let W := interfaceAmplitude f F P Q
  let part (p : FourierIndex d m × FourierIndex d m) := S.filter (fun o => completionPair f F o=p)
  let A p := ∑o∈part p,a o*mkCoeff o.1 o.2
  let B (p : FourierIndex d m × FourierIndex d m) := (∑x,if compatibleInput false i F P Q x p.1 then inputMass f x else 0)*
        (∑y,if compatibleInput true jEnd F P Q y p.2 then inputMass f y else 0)
  have nice (o) (hs : o∈S) : EndpointInterface o i jEnd F P Q := (Finset.mem_filter.mp hs).2 ▸ good o (Finset.mem_filter.mp hs).1
  have count : (G.card:ℝ)≤(9:ℝ)^(264*(1+P.card+Q.card)) := by exact_mod_cast endpoint_pairs_card_le S i jEnd F P Q nice
  have cost (p) (hp : p∈G) : (A p)^2*mass (naturals F)≤8^(4*P.card)*B p := by
    have chart (o) (ho : o∈part p) : EndpointInterface o i jEnd F P Q ∧
        outsideInput F (leftF o.1)=p.1 ∧ outsideInput F (rightF o.1)=p.2 := by
      have ⟨he,hp⟩ := Finset.mem_filter.mp ho
      exact ⟨nice o he,congrArg Prod.fst hp,congrArg Prod.snd hp⟩
    have mask (o) (ho : o∈part p) : |a o|≤|W o.1.1 (o.1.2.2.leftSquare,o.1.2.2.leftCircle)| * |W o.1.2.1 (o.1.2.2.rightSquare,o.1.2.2.rightCircle)| := by
      have ok := original_endpoint_inputs o (chart o ho).1
      simpa only [W,interfaceAmplitude,ok.1,ok.2,if_true] using ha o (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).1
    have Z := coherent_endpoint_chart f hf i jEnd F P Q p.1 p.2 (part p) a W W mask chart
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hp
    have zeros (b : Bool) (U : FourierIndex d m) (he : outsideInput F (singleSideArray w.1 b)=U) :
        ∀s c,F s c=0 → U s c=0 := by
      intro s c h
      rw [←he]
      simp [outsideInput,h]
    have l := total_visible_one_tree f false i F P Q p.1 (zeros false _ (congrArg Prod.fst e))
    have r := total_visible_one_tree f true jEnd F P Q p.2 (zeros true _ (congrArg Prod.snd e))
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
theorem fixed_endpoint_second (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i jEnd : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ)
    (ha : ∀o∈E,|a o|≤|f o.1.1.val| * |f o.1.2.1.val|)
    (good : ∀o∈E,EndpointInterface o i jEnd (mkMode o.1 o.2) P Q) :
    (∑F,(∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F))≤
      (9:ℝ)^(280*(1+P.card+Q.card))*rootedPinMass f (fun t => (T t.val).left) i P Q*rootedPinMass f (fun t => (T t.val).right) jEnd P Q := by
  let L := rootedPinMass f (fun t => (T t.val).left) i P Q
  let R := rootedPinMass f (fun t => (T t.val).right) jEnd P Q
  have a₀ : 0≤ L := rootedPinMass_nonneg ..
  have b₀ : 0≤ R := rootedPinMass_nonneg ..
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun F _ => endpoint_chart_at_mode f hf i jEnd P Q E a ha good F)
  rw [←Finset.mul_sum] at g
  have hh := g.trans (mul_le_mul_of_nonneg_left (compressed_endpoint_mass f i jEnd P Q E good) (by positivity))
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

end EllipsoidFitting.Roadmap.FirstFluctuation
