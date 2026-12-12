import roadmap.critical_erased_row_boundary

/-! # Wick contractions summed over a common invisible interior

At a cell of zero output degree, a valid contraction matches the two
complete input degrees. Its Wick coefficient is the one-cell Gaussian
squared norm. Summing the common interior before applying Cauchy–Schwarz
preserves the normalization of a pinned single-tree Hermite array.
The labeled amplitudes allow restrictions to the original signed terms. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T oneFiber from roadmap.critical_nonback_geometry
open private sum_le_sum_of_injective from graph.peak.weight_sum
open private Marks mkCount mkCoeff mkMode contractionCoeff from roadmap.critical_diagonal_two_columns
open private naturals from roadmap.critical_occupied_leading_energy
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem single_fiber_abs_sq (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i j : Fin d) (F : FourierIndex d m) (b : SingleTreeAmplitude f d m) :
    (∑x : oneFiber f i j F, |b x.1 x.2.val|)^2 ≤ ∑x : oneFiber f i j F,(b x.1 x.2.val)^2/orbitPrice x.1.val := by
  classical
  let V := oneFiber f i j F
  let w (x : V) := orbitPrice x.1.val
  let g (x : V) := |b x.1 x.2.val|
  have hp (x : V) : 0< w x := orbitPrice_pos _
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun x => Real.sqrt (w x)) (fun x => g x/Real.sqrt (w x))
  have eq (x : V) : Real.sqrt (w x)*(g x/Real.sqrt (w x))=g x := by field_simp [(Real.sqrt_pos.mpr (hp x)).ne']
  simp_rw [eq,div_pow,Real.sq_sqrt (hp _).le] at hh
  apply hh.trans
  calc _ ≤ 1*(∑x : V,(g x)^2/w x) := mul_le_mul_of_nonneg_right (oneFiber_orbitPrice_sum_le hf i j F)
          (Finset.sum_nonneg (fun x _ => div_nonneg (sq_nonneg _) (hp x).le))
       _ = _ := by simp only [one_mul,g,w,sq_abs,V]

/-- The common interior retains its full Hermite row array. The squared
norm consists of the exact factorials and Gaussian variances on these rows. -/
abbrev ErasedRowArray (R : Finset (Fin m)) (d : ℕ) := R → Fin d → Fin 3

noncomputable def erasedArrayWeight {R : Finset (Fin m)} (J : ErasedRowArray R d) : ℝ :=
  ∏s,∏c,((J s c).val.factorial:ℝ)*(1/(d:ℝ))^(J s c).val

noncomputable def restoreErasedRows (R : Finset (Fin m)) (U : FourierIndex d m) (J : ErasedRowArray R d) : FourierIndex d m :=
  fun s c => if h : s∈R then J ⟨s,h⟩ c else U s c

/-- The original Wick coefficients for a completely erased set of rows
agree exactly with the squared Gaussian Hermite norm of the common array. -/
theorem erased_array_weight_eq (z : PairRecord f d m) (k : Fin m × Fin d → Fin 3) (R : Finset (Fin m))
    (hK : ValidCellContractions z (mkCount k)) (he : ∀s∈R,∀c,mkMode z k s c=0) :
    (∏s∈R,∏c,contractionCoeff d (leftF z s c) (rightF z s c) (k (s,c))) =
    erasedArrayWeight (R:=R) (fun s c => leftF z s.val c) := by
  classical
  rw [←Finset.prod_coe_sort R]
  apply Finset.prod_congr rfl
  intro s _
  apply Finset.prod_congr rfl
  intro c _
  have hh := erased_row_incidence_eq z hK (he s.val s.property) c
  have L : leftF z s.val c=k (s.val,c) := Fin.ext hh.1.symm
  have Q : rightF z s.val c=k (s.val,c) := Fin.ext hh.2.symm
  change contractionCoeff d (leftF z s.val c) (rightF z s.val c) (k (s.val,c))=
    ((leftF z s.val c).val.factorial:ℝ)*(1/(d:ℝ))^(leftF z s.val c).val
  rw [L,Q]
  generalize k (s.val,c)=a
  fin_cases a <;> norm_num [contractionCoeff,Nat.factorial]

/-- A single-tree squared coefficient sum with the complete interior
integrated over its physical Gaussian Hermite labels. -/
noncomputable def oneTreeCompletionMass (f : DerivationTree →₀ ℝ) (i j : Fin d) (R : Finset (Fin m)) (U : FourierIndex d m) (b : SingleTreeAmplitude f d m) : ℝ :=
  ∑J : ErasedRowArray R d,erasedArrayWeight J*
    ∑x : oneFiber f i j (restoreErasedRows R U J),(b x.1 x.2.val)^2/orbitPrice x.1.val
private theorem fixed_array_abs (f : DerivationTree →₀ ℝ) (i j l : Fin d) (U W : FourierIndex d m)
    (E : Finset (PairRecord f d m)) (a : PairRecord f d m → ℝ) (p q : SingleTreeAmplitude f d m)
    (hE : ∀z∈E, z.source=i ∧ z.glue=j ∧ z.target=l ∧ leftF z=U ∧ rightF z=W)
    (ha : ∀z∈E,|a z|≤|p z.1 (z.2.2.leftSquare,z.2.2.leftCircle)| * |q z.2.1 (z.2.2.rightSquare,z.2.2.rightCircle)|) :
    (∑z∈E,|a z|)≤(∑x : oneFiber f i j U,|p x.1 x.2.val|)*(∑y : oneFiber f j l W,|q y.1 y.2.val|) := by
  classical
  let X := oneFiber f i j U × oneFiber f j l W
  let g (v : ↥E) : X := by
    let z := v.val
    have h := hE z v.property
    refine ⟨⟨z.1,⟨(z.2.2.leftSquare,z.2.2.leftCircle),?_⟩⟩,⟨z.2.1,⟨(z.2.2.rightSquare,z.2.2.rightCircle),?_⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,h.2.1,h.2.2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.2.2.glue.symm.trans h.2.1,h.2.2.1,h.2.2.2.2⟩
  let raw (v : X) : Σ t : f.support, Σ u : f.support, (T t.val).Labeling d m × (T u.val).Labeling d m :=
    ⟨v.1.1,v.2.1,v.1.2.val,v.2.2.val⟩
  have hinj : Function.Injective g := by
    rintro ⟨⟨t,u,L⟩,hL⟩ ⟨⟨v,w',R⟩,hR⟩ he
    have hh := congrArg raw he
    change (⟨t,u,(L.leftSquare,L.leftCircle),(L.rightSquare,L.rightCircle)⟩ :
      Σ t : f.support, Σ u : f.support, (T t.val).Labeling d m × (T u.val).Labeling d m) =
      ⟨v,w',(R.leftSquare,R.leftCircle),(R.rightSquare,R.rightCircle)⟩ at hh
    obtain rfl : t=v := (Sigma.mk.inj hh).1
    have hh' := eq_of_heq (Sigma.mk.inj hh).2
    obtain rfl : u=w' := (Sigma.mk.inj hh').1
    have hh'' := eq_of_heq (Sigma.mk.inj hh').2
    have hl : L=R := PairLabeling.ext (congrArg (fun p => p.1.1) hh'') (congrArg (fun p => p.2.1) hh'')
      (congrArg (fun p => p.1.2) hh'') (congrArg (fun p => p.2.2) hh'')
    subst R
    rfl
  rw [←Finset.sum_coe_sort E]
  apply (sum_le_sum_of_injective g hinj (fun z => |a z.val|) (fun v => |p v.1.1 v.1.2.val| * |q v.2.1 v.2.2.val|)
    (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (fun z => ha z.val z.property)).trans_eq
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  change (∑y : oneFiber f j l W, |p x.1 x.2.val| * |q y.1 y.2.val|)=_
  rw [Finset.mul_sum]

/-- For fixed exterior arrays and boundary pins, summing over all common
erased interiors costs a product of one-tree squared masses. This includes
arbitrary geometric masks and all ordered tree realizations. -/
theorem matched_erased_contraction_sq_le (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i j l : Fin d) (R : Finset (Fin m)) (L U : FourierIndex d m) (E : Finset (PairRecord f d m))
    (a : PairRecord f d m → ℝ) (bₗ bᵣ : SingleTreeAmplitude f d m) (ha : ∀z∈E,|a z|≤|bₗ z.1 (z.2.2.leftSquare,z.2.2.leftCircle)| * |bᵣ z.2.1 (z.2.2.rightSquare,z.2.2.rightCircle)|)
    (hE : ∀z∈E,z.source=i ∧ z.glue=j ∧ z.target=l ∧ (∀s∈R,∀c,leftF z s c=rightF z s c) ∧
      (∀s∉R,∀c,leftF z s c=L s c) ∧ (∀s∉R,∀c,rightF z s c=U s c)) :
    (∑z∈E,a z*erasedArrayWeight (R:=R) (fun s c => leftF z s.val c))^2 ≤
      oneTreeCompletionMass f i j R L bₗ*oneTreeCompletionMass f j l R U bᵣ := by
  classical
  let J := ErasedRowArray R d
  let tag (z : PairRecord f d m) : J := fun s c => leftF z s.val c
  let W (p : J) := erasedArrayWeight p
  let leftArray (p : J) := restoreErasedRows R L p
  let rightArray (p : J) := restoreErasedRows R U p
  let A (v : J) := ∑x : oneFiber f i j (leftArray v),|bₗ x.1 x.2.val|
  let B (v : J) := ∑x : oneFiber f j l (rightArray v),|bᵣ x.1 x.2.val|
  have w₀ (p : J) : 0≤ W p := by dsimp [W,erasedArrayWeight];positivity
  have posA (p : J) : 0≤ A p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have posB (p : J) : 0≤ B p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have fiber (p : J) : (∑z∈E.filter (fun x => tag x=p),|a z|)≤ A p*B p := by
    apply fixed_array_abs f i j l (leftArray p) (rightArray p)
    · intro z h
      obtain ⟨hz,ht⟩ := Finset.mem_filter.mp h
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hE z hz
      refine ⟨h₁,h₂,h₃,?_,?_⟩
      · funext s c
        by_cases hs : s∈R
        · exact (congrFun (congrFun ht ⟨s,hs⟩) c).trans (by simp [leftArray,restoreErasedRows,hs])
        · simpa [leftArray,restoreErasedRows,hs] using h₅ s hs c
      · funext s c
        by_cases hs : s∈R
        · exact (h₄ s hs c).symm.trans ((congrFun (congrFun ht ⟨s,hs⟩) c).trans (by simp [rightArray,restoreErasedRows,hs]))
        · simpa [rightArray,restoreErasedRows,hs] using h₆ s hs c
    · exact fun z hz => ha z (Finset.mem_filter.mp hz).1
  have bound : |∑z∈E,a z*W (tag z)|≤∑p : J,W p*(A p*B p) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [←Finset.sum_fiberwise E tag]
    apply Finset.sum_le_sum
    intro p _
    calc _ = ∑z∈E.filter (fun x => tag x=p),W p*|a z| := Finset.sum_congr rfl fun z hz => by
                 rw [abs_mul,(Finset.mem_filter.mp hz).2,abs_of_nonneg (w₀ p),mul_comm]
         _ ≤ _ := by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (fiber p) (w₀ p)
  have HH := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) (fun p => Real.sqrt (W p)*A p) (fun p => Real.sqrt (W p)*B p)
  have hh p : (Real.sqrt (W p)*A p)*(Real.sqrt (W p)*B p)=W p*(A p*B p) := by
    calc _=(Real.sqrt (W p))^2*(A p*B p) := by ring
         _=_ := by rw [Real.sq_sqrt (w₀ p)]
  simp_rw [hh,mul_pow,Real.sq_sqrt (w₀ _)] at HH
  have hr := ((sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun p _ => mul_nonneg (w₀ p) (mul_nonneg (posA p) (posB p)))).mpr bound).trans HH
  rw [sq_abs] at hr
  apply hr.trans
  apply mul_le_mul
  · exact Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (single_fiber_abs_sq f hf i j (leftArray p) _) (w₀ p))
  · exact Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (single_fiber_abs_sq f hf j l (rightArray p) _) (w₀ p))
  · exact Finset.sum_nonneg (fun p _ => mul_nonneg (w₀ p) (sq_nonneg _))
  · exact Finset.sum_nonneg (fun p _ => mul_nonneg (w₀ p) (Finset.sum_nonneg (fun x _ => div_nonneg (sq_nonneg _) (orbitPrice_pos _).le)))
/-- The erased-set mask on a single labeled tree. Requiring every chosen row
to be used prevents freely choosing unused physical labels. -/
noncomputable def cutTreeAmplitude (f : DerivationTree →₀ ℝ) (R : Finset (Fin m)) (n : ℕ) : SingleTreeAmplitude f d m :=
  fun t L => if (∀s∈R,s∈Set.range L.1) ∧ (rowCutColumns t.val (pulledBackRows L.1 R)).card≤ n then f t.val else 0

private theorem erased_rows_used (z : PairRecord f d m) {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K)
    {R : Finset (Fin m)} (hr : ∀s∈R,∃c,0< K s c) (s) (hs : s∈R) :
    s∈Set.range z.2.2.leftSquare ∧ s∈Set.range z.2.2.rightSquare := by
  obtain ⟨c,h⟩ := hr s hs
  have l := h.trans_le (hK s c).1
  have r := h.trans_le (hK s c).2
  constructor
  · by_contra hn
    have H : leftF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn _
    rw [H] at l
    exact (Nat.lt_irrefl 0) l
  · by_contra hn
    have H : rightF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn _
    rw [H] at r
    exact (Nat.lt_irrefl 0) r

/-- For one actual labeled tree, all choices of the physical erased row set
with at most n cut columns cost at most the unplaced cut-position count. -/
theorem sum_cutTreeAmplitude_sq (f : DerivationTree →₀ ℝ) (n : ℕ) (t : f.support) (L : (T t.val).Labeling d m) :
    (∑R : Finset (Fin m),(cutTreeAmplitude f R n t L)^2)≤(rowCutChoices t.val n:ℝ)*(f t.val)^2 := by
  classical
  let V := Finset.univ.filter (fun R : Finset (Fin m) => (∀s∈R,s∈Set.range L.1) ∧ (rowCutColumns t.val (pulledBackRows L.1 R)).card≤ n)
  let B := Finset.univ.filter (fun S : Finset (Fin (T t.val).squares) => (rowCutColumns t.val S).card≤ n)
  have recover (R : V) : (pulledBackRows L.1 R.val).image L.1=R.val := by
    ext s
    constructor
    · rintro hs
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_filter.mp hr).2
    · intro hs
      obtain ⟨r,eq⟩ := (Finset.mem_filter.mp R.property).2.1 s hs
      exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ hs⟩,eq⟩
  let code (R : V) : B := ⟨pulledBackRows L.1 R.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp R.property).2.2⟩⟩
  have inj : Function.Injective code := by
    intro A B e
    apply Subtype.ext
    exact (recover A).symm.trans ((congrArg (fun S => Finset.image L.1 S) (congrArg Subtype.val e)).trans (recover B))
  have bound : V.card≤ rowCutChoices t.val n := by simpa only [Fintype.card_coe,B,rowCutChoices] using Fintype.card_le_of_injective code inj
  have heq (R : Finset (Fin m)) : (cutTreeAmplitude f R n t L)^2=(if R∈V then (f t.val)^2 else 0) := by
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,cutTreeAmplitude]
    split_ifs <;> simp
  simp only [heq,Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (sq_nonneg _)

/-- The actual two-tree amplitude, with all physical erased rows Wick
contracted, is controlled by the two cut-restricted one-tree squared masses.
This sums the common interior shapes before squaring. -/
theorem physical_erased_contraction_sq_le (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i j l : Fin d) (R : Finset (Fin m)) (L U : FourierIndex d m) (n : ℕ) (E : Finset (PairRecord f d m))
    (a : PairRecord f d m → ℝ) (k : PairRecord f d m → Fin m × Fin d → Fin 3) (ha : ∀z∈E,|a z|≤|f z.1.val| * |f z.2.1.val|)
    (hE : ∀z∈E,z.source=i ∧ z.glue=j ∧ z.target=l ∧ (∀s∉R,∀c,leftF z s c=L s c) ∧ (∀s∉R,∀c,rightF z s c=U s c))
    (hK : ∀z∈E,ValidCellContractions z (mkCount (k z))) (hR : ∀z∈E,∀s∈R,∃c,0< mkCount (k z) s c)
    (he : ∀z∈E,∀s∈R,∀c,mkMode z (k z) s c=0) (hb : ∀z∈E,erasedBoundaryPairs z (mkCount (k z)) R≤ n) :
    (∑z∈E,a z*(∏s∈R,∏c,contractionCoeff d (leftF z s c) (rightF z s c) (k z (s,c))))^2 ≤
      oneTreeCompletionMass f i j R L (cutTreeAmplitude f R n)*oneTreeCompletionMass f j l R U (cutTreeAmplitude f R n) := by
  rw [Finset.sum_congr rfl (fun z hz => congrArg ((a z)*·) (erased_array_weight_eq z (k z) R (hK z hz) (he z hz)))]
  apply matched_erased_contraction_sq_le f hf i j l R L U E a
  · intro z hz
    have cuts := erased_cut_columns_le z (hK z hz) R (he z hz)
    have used := erased_rows_used z (hK z hz) (hR z hz)
    have left : (∀s∈R,s∈Set.range z.2.2.leftSquare) ∧ (rowCutColumns z.1.val (pulledBackRows z.2.2.leftSquare R)).card≤ n :=
      ⟨fun s hs => (used s hs).1,cuts.1.trans (hb z hz)⟩
    have right : (∀s∈R,s∈Set.range z.2.2.rightSquare) ∧ (rowCutColumns z.2.1.val (pulledBackRows z.2.2.rightSquare R)).card≤ n :=
      ⟨fun s hs => (used s hs).2,cuts.2.trans (hb z hz)⟩
    simpa only [cutTreeAmplitude,ite_eq_left left,ite_eq_left right] using ha z hz
  · intro z hz
    obtain ⟨hi,hj,hl,h₁,h₂⟩ := hE z hz
    refine ⟨hi,hj,hl,?_,h₁,h₂⟩
    intro s hs c
    have eq := erased_row_incidence_eq z (hK z hz) (he z hz s hs) c
    exact Fin.ext (eq.1.symm.trans eq.2)
/-- Coherent summation over the physical erased-row set and the common glue.
Their labels may both disappear from the observed Hermite array. -/
theorem sum_physical_erased_contraction_sq_le (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i l : Fin d) (n : ℕ) (D : Finset (Finset (Fin m) × Fin d)) (L U : Finset (Fin m) × Fin d → FourierIndex d m)
    (E : Finset (Fin m) × Fin d → Finset (PairRecord f d m)) (a : PairRecord f d m → ℝ)
    (k : Finset (Fin m) × Fin d → PairRecord f d m → Fin m × Fin d → Fin 3) (ha : ∀v∈D,∀z∈E v,|a z|≤|f z.1.val| * |f z.2.1.val|)
    (hE : ∀v∈D,∀z∈E v,z.source=i ∧ z.glue=v.2 ∧ z.target=l ∧
      (∀s∉v.1,∀c,leftF z s c=L v s c) ∧ (∀s∉v.1,∀c,rightF z s c=U v s c))
    (hK : ∀v∈D,∀z∈E v,ValidCellContractions z (mkCount (k v z))) (hR : ∀v∈D,∀z∈E v,∀s∈v.1,∃c,0< mkCount (k v z) s c)
    (he : ∀v∈D,∀z∈E v,∀s∈v.1,∀c,mkMode z (k v z) s c=0) (hb : ∀v∈D,∀z∈E v,erasedBoundaryPairs z (mkCount (k v z)) v.1≤ n) :
    (∑v∈D,∑z∈E v,a z*(∏s∈v.1,∏c,contractionCoeff d (leftF z s c) (rightF z s c) (k v z (s,c))))^2 ≤
      (∑v∈D,oneTreeCompletionMass f i v.2 v.1 (L v) (cutTreeAmplitude f v.1 n))*
       ∑v∈D,oneTreeCompletionMass f v.2 l v.1 (U v) (cutTreeAmplitude f v.1 n) := by
  have nonneg (i j : Fin d) (R : Finset (Fin m)) (V : FourierIndex d m) : 0≤ oneTreeCompletionMass f i j R V (cutTreeAmplitude f R n) :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (by dsimp [erasedArrayWeight];positivity)
      (Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (orbitPrice_pos _).le)))
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul D (fun _ _ => nonneg ..) (fun _ _ => nonneg ..)
    (fun v hv => physical_erased_contraction_sq_le f hf i v.2 l v.1 (L v) (U v) n (E v) a (k v)
      (ha v hv) (hE v hv) (hK v hv) (hR v hv) (he v hv) (hb v hv))
/-- Merge the Hermite arrays on a set of rows and its complement. -/
private noncomputable def partitionRowsEquiv (R : Finset (Fin m)) :
    (ErasedRowArray R d × ErasedRowArray Rᶜ d) ≃ FourierIndex d m where
  toFun x s c := if h : s∈R then x.1 ⟨s,h⟩ c else x.2 ⟨s,Finset.mem_compl.mpr h⟩ c
  invFun F := ⟨fun s c => F s.val c,fun s c => F s.val c⟩
  left_inv x := by
    apply Prod.ext
    · funext s c
      simp [s.property]
    · funext s c
      simp [Finset.mem_compl.mp s.property]
  right_inv F := by funext s c;by_cases h : s∈R <;> simp [h]

/-- Extend an exterior array to the physical row space. -/
noncomputable def placeExteriorRows (R : Finset (Fin m)) (X : ErasedRowArray Rᶜ d) : FourierIndex d m :=
  fun s c => if h : s∈Rᶜ then X ⟨s,h⟩ c else 0

private theorem partitionRows_eq (R : Finset (Fin m)) (J : ErasedRowArray R d) (X : ErasedRowArray Rᶜ d) :
    restoreErasedRows R (placeExteriorRows R X) J=partitionRowsEquiv R (J,X) := by
  funext s c
  by_cases hs : s∈R <;> simp [restoreErasedRows,placeExteriorRows,partitionRowsEquiv,hs]

private theorem partitionRows_weight (R : Finset (Fin m)) (J : ErasedRowArray R d) (X : ErasedRowArray Rᶜ d) :
    fourierWeight (partitionRowsEquiv R (J,X))=erasedArrayWeight J*erasedArrayWeight X := by
  let F := partitionRowsEquiv R (J,X)
  let w (s : Fin m) := ∏c,((F s c).val.factorial:ℝ)*(1/(d:ℝ))^(F s c).val
  change (∏s,w s)=_
  rw [←Finset.prod_mul_prod_compl R w,←Finset.prod_coe_sort R,←Finset.prod_coe_sort Rᶜ]
  have er (s : R) : w s.val=∏c,((J s c).val.factorial:ℝ)*(1/(d:ℝ))^(J s c).val := by simp [w,F,partitionRowsEquiv,s.property]
  have ex (s : ↥Rᶜ) : w s.val=∏c,((X s c).val.factorial:ℝ)*(1/(d:ℝ))^(X s c).val := by simp [w,F,partitionRowsEquiv,Finset.mem_compl.mp s.property]
  simp only [er,ex,erasedArrayWeight]

/-- Integrating both the common interior and its exterior gives exactly
the squared one-tree sum on all labelings with the specified boundary pins.
The formula allows geometric restrictions through the labeled amplitude. -/
theorem sum_oneTreeCompletionMass (f : DerivationTree →₀ ℝ) (i j : Fin d) (R : Finset (Fin m)) (b : SingleTreeAmplitude f d m) :
    (∑X : ErasedRowArray Rᶜ d,erasedArrayWeight X*oneTreeCompletionMass f i j R (placeExteriorRows R X) b)=
      ∑t : f.support,∑L : (T t.val).Labeling d m,if L.2 (T t.val).left=i ∧ L.2 (T t.val).right=j then
        fourierWeight ((T t.val).placedIndex (Cactus.encode_index_le_two t.val) L.1 L.2)*(b t L)^2/orbitPrice t.val else 0 := by
  classical
  let A (F : FourierIndex d m) := ∑x : oneFiber f i j F,(b x.1 x.2.val)^2/orbitPrice x.1.val
  have unpack (X : ErasedRowArray Rᶜ d) :
      erasedArrayWeight X*oneTreeCompletionMass f i j R (placeExteriorRows R X) b=
      ∑J : ErasedRowArray R d,fourierWeight (partitionRowsEquiv R (J,X))*A (partitionRowsEquiv R (J,X)) := by
    rw [oneTreeCompletionMass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    rw [partitionRows_weight]
    change erasedArrayWeight X*(erasedArrayWeight J*A (restoreErasedRows R (placeExteriorRows R X) J))=_
    rw [partitionRows_eq]
    ac_rfl
  simp_rw [unpack]
  rw [Finset.sum_comm,←Fintype.sum_prod_type (f:=fun s : ErasedRowArray R d × ErasedRowArray Rᶜ d => fourierWeight (partitionRowsEquiv R s)*A (partitionRowsEquiv R s))]
  calc
    _ = ∑F : FourierIndex d m,fourierWeight F*A F := Fintype.sum_equiv (partitionRowsEquiv R) _ _ (fun _ => rfl)
    _ = _ := by
      unfold A
      simp only [Fintype.sum_sigma,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      have one (F : FourierIndex d m) :
          (∑x : ↥((T t.val).matchingLabelings (Cactus.encode_index_le_two t.val) i j F),
            fourierWeight F*((b t x.val)^2/orbitPrice t.val)) =
          ∑L : (T t.val).Labeling d m,if (L.2 (T t.val).left=i ∧ L.2 (T t.val).right=j) ∧
              (T t.val).placedIndex (Cactus.encode_index_le_two t.val) L.1 L.2=F then fourierWeight F*((b t L)^2/orbitPrice t.val) else 0 := by
        rw [Finset.sum_coe_sort _ (fun L => fourierWeight F*(b t L^2/orbitPrice t.val)),matchingLabelings,Finset.sum_filter]
        simp only [and_assoc]
      simp_rw [one]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L _
      by_cases hp : L.2 (T t.val).left=i ∧ L.2 (T t.val).right=j
      · simp only [hp,true_and,ite_true,Finset.sum_ite_eq,Finset.mem_univ]
        ring
      · rw [ite_eq_right hp]
        exact Finset.sum_eq_zero (fun F _ => ite_eq_right (fun h => hp h.1))
/-- Complete single-tree Hermite indices at the cells invisible in the
output array. The same interior index is used on both sides of the product. -/
abbrev CommonCellArray (I : Finset (Fin m × Fin d)) := I → Fin 3

noncomputable def commonCellWeight {I : Finset (Fin m × Fin d)} (J : CommonCellArray I) : ℝ :=
  ∏p,((J p).val.factorial:ℝ)*(1/(d:ℝ))^(J p).val

noncomputable def restoreCommonCells (I : Finset (Fin m × Fin d)) (U : FourierIndex d m) (J : CommonCellArray I) : FourierIndex d m :=
  fun s c => if h : (s,c)∈I then J ⟨(s,c),h⟩ else U s c

/-- At every invisible cell of a valid Wick contraction, the original
degrees and number of pairs coincide. The original coefficient there is
exactly the squared norm of that one-coordinate Hermite polynomial. -/
theorem invisible_cell_eq (z : PairRecord f d m) (k : Fin m × Fin d → Fin 3) (hK : ValidCellContractions z (mkCount k))
    {s : Fin m} {c : Fin d} (he : mkMode z k s c=0) :
    leftF z s c=k (s,c) ∧ rightF z s c=k (s,c) ∧ contractionCoeff d (leftF z s c) (rightF z s c) (k (s,c))=
      ((k (s,c)).val.factorial:ℝ)*(1/(d:ℝ))^(k (s,c)).val := by
  have hg := occupied_cell_balance z hK s c
  change (mkMode z k s c).val+2*(k (s,c)).val=(leftF z s c).val+(rightF z s c).val at hg
  rw [he] at hg
  have ⟨hl,hr⟩ := hK s c
  change (k (s,c)).val≤_ at hl hr
  have l : leftF z s c=k (s,c) := Fin.ext (by change _= _;change 0+2*(k (s,c)).val=_ at hg;omega)
  have r : rightF z s c=k (s,c) := Fin.ext (by change _= _;change 0+2*(k (s,c)).val=_ at hg;omega)
  refine ⟨l,r,?_⟩
  rw [l,r]
  generalize k (s,c)=v
  fin_cases v <;> norm_num [contractionCoeff,Nat.factorial]

noncomputable def oneTreeInteriorMass (f : DerivationTree →₀ ℝ) (i j : Fin d) (I : Finset (Fin m × Fin d)) (U : FourierIndex d m) (b : SingleTreeAmplitude f d m) : ℝ :=
  ∑J : CommonCellArray I,commonCellWeight J*
    ∑x : oneFiber f i j (restoreCommonCells I U J),(b x.1 x.2.val)^2/orbitPrice x.1.val

/-- For fixed exterior arrays and boundary pins, summing over all common
erased interiors costs a product of one-tree squared masses. This includes
arbitrary geometric masks and all ordered tree realizations. -/
theorem common_cell_contraction_sq_le (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i j l : Fin d) (I : Finset (Fin m × Fin d)) (L U : FourierIndex d m) (E : Finset (PairRecord f d m))
    (a : PairRecord f d m → ℝ) (bₗ bᵣ : SingleTreeAmplitude f d m) (ha : ∀z∈E,|a z|≤|bₗ z.1 (z.2.2.leftSquare,z.2.2.leftCircle)| * |bᵣ z.2.1 (z.2.2.rightSquare,z.2.2.rightCircle)|)
    (hE : ∀z∈E,z.source=i ∧ z.glue=j ∧ z.target=l ∧ (∀s c,(s,c)∈I → leftF z s c=rightF z s c) ∧
      (∀s c,(s,c)∉I → leftF z s c=L s c) ∧ (∀s c,(s,c)∉I → rightF z s c=U s c)) :
    (∑z∈E,a z*commonCellWeight (I:=I) (fun u => leftF z u.val.1 u.val.2))^2 ≤
      oneTreeInteriorMass f i j I L bₗ*oneTreeInteriorMass f j l I U bᵣ := by
  classical
  let J := CommonCellArray I
  let tag (z : PairRecord f d m) : J := fun u => leftF z u.val.1 u.val.2
  let W (p : J) := commonCellWeight p
  let leftArray (p : J) := restoreCommonCells I L p
  let rightArray (p : J) := restoreCommonCells I U p
  let A (v : J) := ∑x : oneFiber f i j (leftArray v),|bₗ x.1 x.2.val|
  let B (v : J) := ∑x : oneFiber f j l (rightArray v),|bᵣ x.1 x.2.val|
  have w₀ (p : J) : 0≤ W p := by dsimp [W,commonCellWeight];positivity
  have posA (p : J) : 0≤ A p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have posB (p : J) : 0≤ B p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have fiber (p : J) : (∑z∈E.filter (fun x => tag x=p),|a z|)≤ A p*B p := by
    apply fixed_array_abs f i j l (leftArray p) (rightArray p)
    · intro z h
      obtain ⟨hz,ht⟩ := Finset.mem_filter.mp h
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hE z hz
      refine ⟨h₁,h₂,h₃,?_,?_⟩
      · funext s c
        by_cases hs : (s,c)∈I
        · exact (congrFun ht ⟨(s,c),hs⟩).trans (by simp [leftArray,restoreCommonCells,hs])
        · simpa [leftArray,restoreCommonCells,hs] using h₅ s c hs
      · funext s c
        by_cases hs : (s,c)∈I
        · exact (h₄ s c hs).symm.trans ((congrFun ht ⟨(s,c),hs⟩).trans (by simp [rightArray,restoreCommonCells,hs]))
        · simpa [rightArray,restoreCommonCells,hs] using h₆ s c hs
    · exact fun z hz => ha z (Finset.mem_filter.mp hz).1
  have bound : |∑z∈E,a z*W (tag z)|≤∑p : J,W p*(A p*B p) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [←Finset.sum_fiberwise E tag]
    apply Finset.sum_le_sum
    intro p _
    calc _ = ∑z∈E.filter (fun x => tag x=p),W p*|a z| := Finset.sum_congr rfl fun z hz => by
                 rw [abs_mul,(Finset.mem_filter.mp hz).2,abs_of_nonneg (w₀ p),mul_comm]
         _ ≤ _ := by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (fiber p) (w₀ p)
  have HH := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) (fun p => Real.sqrt (W p)*A p) (fun p => Real.sqrt (W p)*B p)
  have hh p : (Real.sqrt (W p)*A p)*(Real.sqrt (W p)*B p)=W p*(A p*B p) := by
    calc _=(Real.sqrt (W p))^2*(A p*B p) := by ring
         _=_ := by rw [Real.sq_sqrt (w₀ p)]
  simp_rw [hh,mul_pow,Real.sq_sqrt (w₀ _)] at HH
  have hr := ((sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun p _ => mul_nonneg (w₀ p) (mul_nonneg (posA p) (posB p)))).mpr bound).trans HH
  rw [sq_abs] at hr
  apply hr.trans
  apply mul_le_mul
  · exact Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (single_fiber_abs_sq f hf i j (leftArray p) _) (w₀ p))
  · exact Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (single_fiber_abs_sq f hf j l (rightArray p) _) (w₀ p))
  · exact Finset.sum_nonneg (fun p _ => mul_nonneg (w₀ p) (sq_nonneg _))
  · exact Finset.sum_nonneg (fun p _ => mul_nonneg (w₀ p) (Finset.sum_nonneg (fun x _ => div_nonneg (sq_nonneg _) (orbitPrice_pos _).le)))
/-- At a visible shared cell the exact Gaussian squared mass after a Wick
contraction is at most eight times the product of the two input masses.
For an exclusive cell the factor is one. -/
theorem visible_cell_mass_le (d : ℕ) (a b k : Fin 3) (h₁ : k.val≤ a.val) (h₂ : k.val≤ b.val) :
    contractionCoeff d a b k^2*weight d (a.val+b.val-2*k.val) ≤
      (if a=0 ∨ b=0 then 1 else 8)*weight d a.val*weight d b.val := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    norm_num [contractionCoeff,weight,Nat.factorial,div_eq_mul_inv] at * <;>
    ring_nf <;> first | positivity | apply sub_nonneg.mp; ring_nf; positivity | omega | norm_num

/-- Gaussian squared mass on a specified set of physical cells. -/
noncomputable def restrictedMass {r : ℕ} (U : Finset (Fin m × Fin d)) (A : Fin m → Fin d → Fin r) : ℝ :=
  ∏p∈U,weight d (A p.1 p.2).val

/-- The visible part of a fixed Wick contraction pays a constant only at
cells used by both constituents. The remaining dimensions cancel exactly
in the ratio of the output and input Hermite squared norms. -/
theorem external_wick_mass (z : PairRecord f d m) (k : Fin m × Fin d → Fin 3) (hK : ValidCellContractions z (mkCount k))
    (U : Finset (Fin m × Fin d)) :
    (∏p∈U,contractionCoeff d (leftF z p.1 p.2) (rightF z p.1 p.2) (k p))^2*restrictedMass U (mkMode z k) ≤
      8^(U.filter (fun p => leftF z p.1 p.2≠0 ∧ rightF z p.1 p.2≠0)).card*restrictedMass U (leftF z)*restrictedMass U (rightF z) := by
  classical
  let W := U.filter (fun p => leftF z p.1 p.2≠0 ∧ rightF z p.1 p.2≠0)
  have local' (p) (hp : p∈U) :
      contractionCoeff d (leftF z p.1 p.2) (rightF z p.1 p.2) (k p)^2*weight d (mkMode z k p.1 p.2).val ≤
      ((if p∈W then (8:ℝ) else 1)*weight d (leftF z p.1 p.2).val)*weight d (rightF z p.1 p.2).val := by
    have h := visible_cell_mass_le d (leftF z p.1 p.2) (rightF z p.1 p.2) (k p) (hK p.1 p.2).1 (hK p.1 p.2).2
    have heq : (mkMode z k p.1 p.2).val=(leftF z p.1 p.2).val+(rightF z p.1 p.2).val-2*(k p).val := rfl
    rw [heq]
    by_cases l : leftF z p.1 p.2=0 <;> by_cases r : rightF z p.1 p.2=0 <;> simpa [W,hp,l,r] using h
  have bound := Finset.prod_le_prod₀ (s:=U) (fun p _ => mul_nonneg (sq_nonneg _) (by dsimp [weight];positivity)) local'
  simp only [Finset.prod_mul_distrib,Finset.prod_pow] at bound
  have count : (∏p∈U,if p∈W then (8:ℝ) else 1)=8^W.card := by
    rw [←Finset.prod_filter]
    have sub : U.filter (fun p => p∈W)=W := by ext p;simp [W,and_assoc]
    rw [sub,Finset.prod_const]
  rw [count] at bound
  exact bound
/-- The invisible region is computable from the final Hermite coefficients
alone, including the names of every fully erased row and column. -/
noncomputable def invisibleCells (F : Fin m → Fin d → Fin 5) := Finset.univ.filter (fun p : Fin m × Fin d => F p.1 p.2=0)

set_option maxHeartbeats 500000 in
/-- The signed contribution of fixed visible left and right arrays is bounded
by the two one-tree squared masses. All zero-cell array shapes and all of
their physical names are summed before the square. -/
theorem physical_invisible_contraction_sq_le (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (i j l : Fin d) (F : Fin m → Fin d → Fin 5) (L U : FourierIndex d m) (E : Finset (PairRecord f d m))
    (a : PairRecord f d m → ℝ) (bₗ bᵣ : SingleTreeAmplitude f d m) (k : PairRecord f d m → Fin m × Fin d → Fin 3)
    (ha : ∀z∈E,|a z| ≤ |bₗ z.1 (z.2.2.leftSquare,z.2.2.leftCircle)| * |bᵣ z.2.1 (z.2.2.rightSquare,z.2.2.rightCircle)|)
    (hE : ∀z∈E,z.source=i ∧ z.glue=j ∧ z.target=l ∧ mkMode z (k z)=F ∧
      (∀s c,F s c≠0 → leftF z s c=L s c) ∧ (∀s c,F s c≠0 → rightF z s c=U s c))
    (hK : ∀z∈E,ValidCellContractions z (mkCount (k z))) :
    let I := invisibleCells F
    (∑z∈E,a z*mkCoeff z (k z))^2*mass (naturals F) ≤
      8^(Iᶜ.filter (fun p => L p.1 p.2≠0 ∧ U p.1 p.2≠0)).card*
      (restrictedMass Iᶜ L*oneTreeInteriorMass f i j I L bₗ)*(restrictedMass Iᶜ U*oneTreeInteriorMass f j l I U bᵣ) := by
  classical
  intro I
  by_cases hne : E.Nonempty
  · obtain ⟨w,hw⟩ := hne
    let C := fun (z : PairRecord f d m) p => contractionCoeff d (leftF z p.1 p.2) (rightF z p.1 p.2) (k z p)
    let T := ∏p∈Iᶜ,C w p
    let J (z : PairRecord f d m) : CommonCellArray I := fun p => leftF z p.val.1 p.val.2
    have inner (p : Fin m × Fin d) : p∈I ↔ F p.1 p.2=0 := by simp [I,invisibleCells]
    have extF {z} (hz : z∈E) (p : Fin m × Fin d) (hp : p∈Iᶜ) :
        leftF z p.1 p.2=L p.1 p.2 ∧ rightF z p.1 p.2=U p.1 p.2 := by
      obtain ⟨_,_,_,_,hl,hr⟩ := hE z hz
      have hh := fun h => Finset.mem_compl.mp hp ((inner p).mpr h)
      exact ⟨hl _ _ hh,hr _ _ hh⟩
    have invisible {z} (hz : z∈E) (p : I) := invisible_cell_eq z (k z) (hK z hz) (show mkMode z (k z) p.val.1 p.val.2=0 by
      rw [(hE z hz).2.2.2.1];exact (inner p).mp p.property)
    have price (z) (hz : z∈E) : mkCoeff z (k z)=T*commonCellWeight (J z) := by
      change (∏p,C z p)=_
      rw [←Finset.prod_mul_prod_compl I (C z)]
      have hh : (∏p∈I,C z p)=commonCellWeight (J z) := by
        rw [←Finset.prod_coe_sort I]
        apply Finset.prod_congr rfl
        intro p _
        simpa only [C,J,(invisible hz p).1] using (invisible hz p).2.2
      have ht : (∏p∈Iᶜ,C z p)=T := by
        apply Finset.prod_congr rfl
        intro p hp
        have a := occupied_cell_balance z (hK z hz) p.1 p.2
        have b := occupied_cell_balance w (hK w hw) p.1 p.2
        change (mkMode z (k z) p.1 p.2).val+2*(k z p).val=(leftF z p.1 p.2).val+(rightF z p.1 p.2).val at a
        change (mkMode w (k w) p.1 p.2).val+2*(k w p).val=(leftF w p.1 p.2).val+(rightF w p.1 p.2).val at b
        rw [(hE z hz).2.2.2.1,(extF hz p hp).1,(extF hz p hp).2] at a
        rw [(hE w hw).2.2.2.1,(extF hw p hp).1,(extF hw p hp).2] at b
        have eq : k z p=k w p := Fin.ext (by omega)
        simp only [C,(extF hz p hp).1,(extF hz p hp).2,(extF hw p hp).1,(extF hw p hp).2,eq]
      rw [hh,ht,mul_comm]
    have D := common_cell_contraction_sq_le f hf i j l I L U E a bₗ bᵣ ha (fun z hz => by
      obtain ⟨h₁,h₂,h₃,_,h₄,h₅⟩ := hE z hz
      refine ⟨h₁,h₂,h₃,fun s c hp => ?_,fun s c hp => h₄ _ _ (fun hh => hp ((inner _).mpr hh)),fun s c hp => h₅ _ _ (fun hh => hp ((inner _).mpr hh))⟩
      let p : I := ⟨(s,c),hp⟩
      exact (invisible hz p).1.trans (invisible hz p).2.1.symm)
    have sum : (∑z∈E,a z*mkCoeff z (k z))=T*∑z∈E,a z*commonCellWeight (J z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z hz => by rw [price z hz];ring
    have full : mass (naturals F)=restrictedMass Iᶜ F := by
      change (∏s,∏c,weight d (F s c).val)=_
      rw [←Fintype.prod_prod_type (f:=fun p : Fin m × Fin d => weight d (F p.1 p.2).val),←Finset.prod_mul_prod_compl I]
      have eq : (∏p∈I,weight d (F p.1 p.2).val)=1 := Finset.prod_eq_one fun p hp => by rw [(inner p).mp hp];norm_num [weight,Nat.factorial]
      rw [eq,one_mul];rfl
    have extval (A B : FourierIndex d m) (eq : ∀p∈Iᶜ,A p.1 p.2=B p.1 p.2) :
        restrictedMass Iᶜ A=restrictedMass Iᶜ B := Finset.prod_congr rfl (fun p hp => by rw [eq _ hp])
    have eL := extval (leftF w) L (fun p hp => (extF hw p hp).1)
    have eR := extval (rightF w) U (fun p hp => (extF hw p hp).2)
    have occupied : Iᶜ.filter (fun p => leftF w p.1 p.2≠0 ∧ rightF w p.1 p.2≠0)=Iᶜ.filter (fun p => L p.1 p.2≠0 ∧ U p.1 p.2≠0) := by
      apply Finset.filter_congr
      intro p hp
      rw [(extF hw p hp).1,(extF hw p hp).2]
    have bound := external_wick_mass w (k w) (hK w hw) Iᶜ
    rw [(hE w hw).2.2.2.1,eL,eR,occupied] at bound
    rw [sum,mul_pow,full]
    calc _=(T^2*restrictedMass Iᶜ F)*(∑z∈E,a z*commonCellWeight (J z))^2 := by ring
         _≤_ := (mul_le_mul bound D (sq_nonneg _) (by dsimp [restrictedMass,weight];positivity)).trans_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty,zero_pow (by decide : 2≠0),zero_mul]
    have nm (i j) (A : FourierIndex d m) (b : SingleTreeAmplitude f d m) : 0≤ oneTreeInteriorMass f i j I A b :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (by dsimp [commonCellWeight];positivity)
        (Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (orbitPrice_pos _).le)))
    have wp (A : FourierIndex d m) : 0≤ restrictedMass Iᶜ A := by dsimp [restrictedMass,weight];positivity
    exact mul_nonneg (mul_nonneg (by positivity : 0≤(8:ℝ)^_) (mul_nonneg (wp L) (nm i j L bₗ))) (mul_nonneg (wp U) (nm j l U bᵣ))
private theorem restoreCommonCells_weight (I : Finset (Fin m × Fin d)) (U : FourierIndex d m) (J : CommonCellArray I) :
    fourierWeight (restoreCommonCells I U J)=restrictedMass Iᶜ U*commonCellWeight J := by
  classical
  let G := restoreCommonCells I U J
  let w (p : Fin m × Fin d) := ((G p.1 p.2).val.factorial:ℝ)*(1/(d:ℝ))^(G p.1 p.2).val
  change (∏s,∏j,w (s,j))=_
  rw [←Fintype.prod_prod_type (f:=w),←Finset.prod_mul_prod_compl I w,mul_comm]
  have inner : (∏p∈I,w p)=commonCellWeight J := by
    rw [←Finset.prod_coe_sort I]
    apply Finset.prod_congr rfl
    intro p _
    simp [w,G,restoreCommonCells,p.property]
  have outer : (∏p∈Iᶜ,w p)=restrictedMass Iᶜ U := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [w,G,restoreCommonCells,Finset.mem_compl.mp hp,weight]
  rw [inner,outer]

/-- Exact expansion of each squared single-tree factor on the physical
labelings that agree with the prescribed exterior. The invisible part is
summed once per completed array. -/
theorem oneTreeInteriorMass_unfold (f : DerivationTree →₀ ℝ) (i j : Fin d) (I : Finset (Fin m × Fin d))
    (U : FourierIndex d m) (b : SingleTreeAmplitude f d m) :
    restrictedMass Iᶜ U*oneTreeInteriorMass f i j I U b =
    ∑t : f.support, ∑L : (T t.val).Labeling d m,
      let G := (T t.val).placedIndex (Cactus.encode_index_le_two t.val) L.1 L.2
      if L.2 (T t.val).left=i ∧ L.2 (T t.val).right=j ∧ (∀p∈Iᶜ,G p.1 p.2=U p.1 p.2)
        then fourierWeight G*(b t L)^2/orbitPrice t.val else 0 := by
  classical
  let θ (J : CommonCellArray I) := restoreCommonCells I U J
  let Tm (t : f.support) L (J : CommonCellArray I) :=
    if (L : (T t.val).Labeling d m).2 (T t.val).left=i ∧ L.2 (T t.val).right=j ∧ (T t.val).placedIndex (Cactus.encode_index_le_two t.val) L.1 L.2=θ J
    then fourierWeight (θ J)*((b t L)^2/orbitPrice t.val) else 0
  have one (t : f.support) (J : CommonCellArray I) :
      (∑x : ↥((T t.val).matchingLabelings (Cactus.encode_index_le_two t.val) i j (θ J)),fourierWeight (θ J)*((b t x.val)^2/orbitPrice t.val))=∑L,Tm t L J := by
    rw [Finset.sum_coe_sort _ (fun L => fourierWeight (θ J)*((b t L)^2/orbitPrice t.val)),matchingLabelings,Finset.sum_filter]
  have fiber (J : CommonCellArray I) :
      restrictedMass Iᶜ U*(commonCellWeight J*∑x : oneFiber f i j (θ J),(b x.1 x.2.val)^2/orbitPrice x.1.val)=∑t : f.support,∑L,Tm t L J := by
    rw [←mul_assoc,←restoreCommonCells_weight]
    simp only [Fintype.sum_sigma,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => one t J)
  rw [oneTreeInteriorMass,Finset.mul_sum]
  change (∑J : CommonCellArray I,restrictedMass Iᶜ U*(commonCellWeight J*∑x : oneFiber f i j (θ J),(b x.1 x.2.val)^2/orbitPrice x.1.val))=_
  simp_rw [fiber]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  let G := (T t.val).placedIndex (Cactus.encode_index_le_two t.val) L.1 L.2
  let inside : CommonCellArray I := fun p => G p.val.1 p.val.2
  have test {J : CommonCellArray I} (h : G=θ J) : J=inside := by
    funext p
    have eq := congrFun (congrFun h p.val.1) p.val.2
    simpa [θ,restoreCommonCells,p.property,inside] using eq.symm
  have compat : G=θ inside ↔ ∀p∈Iᶜ,G p.1 p.2=U p.1 p.2 := by
    constructor
    · intro h p hp
      have e := congrFun (congrFun h p.1) p.2
      simpa [θ,restoreCommonCells,Finset.mem_compl.mp hp] using e
    · intro h
      funext s c
      by_cases hp : (s,c)∈I
      · simp [θ,restoreCommonCells,hp,inside]
      · simpa [θ,restoreCommonCells,hp] using h (s,c) (Finset.mem_compl.mpr hp)
  rw [Finset.sum_eq_single inside]
  · change (if L.2 (T t.val).left=i ∧ L.2 (T t.val).right=j ∧ G=θ inside then
        fourierWeight (θ inside)*(b t L^2/orbitPrice t.val) else 0) =
        if L.2 (T t.val).left=i ∧ L.2 (T t.val).right=j ∧ (∀p∈Iᶜ,G p.1 p.2=U p.1 p.2)
        then fourierWeight G*(b t L)^2/orbitPrice t.val else 0
    by_cases h : L.2 (T t.val).left=i ∧ L.2 (T t.val).right=j ∧ G=θ inside
    · have hh : L.2 (T t.val).left=i ∧ L.2 (T t.val).right=j ∧ ∀p∈Iᶜ,G p.1 p.2=U p.1 p.2 := ⟨h.1,h.2.1,compat.mp h.2.2⟩
      rw [if_pos h,if_pos hh]
      rw [h.2.2];ring
    · have hh : ¬(L.2 (T t.val).left=i ∧ L.2 (T t.val).right=j ∧ ∀p∈Iᶜ,G p.1 p.2=U p.1 p.2) := fun q => h ⟨q.1,q.2.1,compat.mpr q.2.2⟩
      rw [if_neg h,if_neg hh]
  · intro J _ hne
    have hn : G≠θ J := fun h => hne (test h)
    simp [Tm,G] at hn ⊢
    simp [hn]
  · simp

end EllipsoidFitting.Roadmap.FirstFluctuation
