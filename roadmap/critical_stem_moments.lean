import roadmap.critical_stem_shape
import roadmap.critical_row_hermite
import roadmap.critical_row_pairings

/-! # Row moments of the native maximal-cost stem word -/

open MeasureTheory Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.StemComb.TopMoment

open RowMoments
variable {j k d : ℕ}
abbrev Col (j k d : ℕ) := Column j k ↪ Fin d

private noncomputable def index (c : Col j k d) (a : Square j k) := tagIndex (TwoCopy.tensorType c a)

private theorem unique (c : Col j k d) (a : Square j k) : UniqueColumn (TwoCopy.tensorType c a) :=
  fun _ h₁ h₂ => Bool.false_ne_true (TwoCopy.tensorType_column_unique c a h₁ h₂)

private theorem nonempty (c : Col j k d) (a : Square j k) : (TwoCopy.tensorType c a).Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have hs := TwoCopy.tensorType_degree_sum c a
  simp [he] at hs

private theorem index_injective (c : Col j k d) : Function.Injective (index c) := by
  intro a b h
  exact TwoCopy.tensorType_injective c ((tagIndex_eq_iff (unique c a) (unique c b)).1 h)

private theorem row_eq (c : Col j k d) (a : Square j k) (v : Fin d → ℝ) :
    Native.rowFactor a c v=rowHermite (index c a) v := by
  rw [Native.rowFactor_eq_coordinate_product,rowHermite]
  apply Finset.prod_congr rfl
  intro i _
  by_cases ht : (i,true)∈TwoCopy.tensorType c a <;>
    by_cases hf : (i,false)∈TwoCopy.tensorType c a <;> simp [index,tagIndex,ht,hf]

private theorem weight_eq (c : Col j k d) (a : Square j k) :
    rowWeight (index c a)=(if a.2=Fin.last k then 2 else 1)*(1/(d : ℝ))^4 := by
  rw [index,tagWeight _ (unique c a),TwoCopy.tensorType_index_count,TwoCopy.tensorType_index_count]
  rw [(TwoCopy.tensorType_tag_counts c a).1,(TwoCopy.tensorType_tag_counts c a).2]
  split_ifs <;> norm_num

noncomputable def wordScale (j k d : ℕ) : ℝ :=
  (Real.sqrt 2*(1/(d : ℝ))^2)^(j+1)*((1/(d : ℝ))^2)^((j+1)*k)

theorem wordScale_eq (j k d : ℕ) :
    wordScale j k d=(Real.sqrt 2)^(j+1)*(1/(d : ℝ))^(2*((j+1)*(k+1))) := by
  unfold wordScale
  rw [mul_pow,←pow_mul,←pow_mul,mul_assoc,←pow_add]
  congr 2
  ring

private theorem scale_product (c : Col j k d) :
    (∏ a : Square j k, Real.sqrt (rowWeight (index c a)))=wordScale j k d := by
  have h (a : Square j k) :
      Real.sqrt (rowWeight (index c a)) = if a.2=Fin.last k then Real.sqrt 2*(1/(d : ℝ))^2
        else (1/(d : ℝ))^2 := by
    rw [weight_eq,show (1/(d : ℝ))^4=((1/(d : ℝ))^2)^2 by ring]
    have hsq := Real.sqrt_sq (sq_nonneg (1/(d : ℝ)))
    by_cases ht : a.2=Fin.last k
    · rw [ite_eq_left ht,ite_eq_left ht, Real.sqrt_mul (by norm_num : (0 : ℝ)≤2),hsq]
    · simp only [ht,ite_false,one_mul,hsq]
  simp_rw [h]
  exact TwoCopy.prod_by_terminal j k _ _

private def ends (c : Col j k d) : Fin d×Fin d := (c (.inl 0),c (.inl (Fin.last (j+1))))

private noncomputable def columnWord {m : ℕ} (c : Col j k d) (v : Fin m → Fin d → ℝ) :=
  ∑ f : Square j k ↪ Fin m, ∏ a : Square j k, unitRowHermite (index c a) (v (f a))

private theorem matrix_entry (hd : 0< d) {m : ℕ} (v : Fin m → Fin d → ℝ) (q : Fin d×Fin d) :
    (Native.word j k).toShape.matrix v q.1 q.2=wordScale j k d*
      ∑ c : Col j k d, if ends c=q then columnWord c v else 0 := by
  classical
  rw [Native.word_eq_chain,Native.bare]
  rw [Native.chain_matrix_entry,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases he : ends c=q
  · have hl := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    change c (.inl 0)=q.1 at hl
    change c (.inl (Fin.last (j+1)))=q.2 at hr
    simp only [he,hl,hr,and_self,ite_true,columnWord,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp_rw [row_eq,rowHermite_eq_scale hd]
    rw [Finset.prod_mul_distrib,scale_product]
  · have hne : ¬(c (.inl 0)=q.1 ∧ c (.inl (Fin.last (j+1)))=q.2) := fun h => he (Prod.ext h.1 h.2)
    simp [he,hne]

variable {H B : Type*} [Fintype H] [Fintype B]

private noncomputable def rowTypes (c : H → Col j k d) (r : H×Square j k) := index (c r.1) r.2

private theorem word_integrable (c : H → Col j k d) (m : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => ∏ h, columnWord (c h) v) (gaussianSample d m) := by
  classical
  have ex (v : Fin m → Fin d → ℝ) : (∏ h, columnWord (c h) v) =
      ∑ f : H → Square j k ↪ Fin m, ∏ z : H×Square j k,
        unitRowHermite (rowTypes c z) (v (f z.1 z.2)) := by
    unfold columnWord
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    exact (Fintype.prod_prod_type (fun z : H × Square j k => unitRowHermite (rowTypes c z) (v (f z.1 z.2)))).symm
  simp_rw [ex]
  apply integrable_finsetSum
  intro f _
  exact unitRowProduct_integrable (rowTypes c) _

private theorem word_limit (hd : 0< d) (c : H → Col j k d) :
    Tendsto (fun m : ℕ => (∫ v : Fin m → Fin d → ℝ, ∏ h, columnWord (c h) v ∂gaussianSample d m) /
      (m : ℝ)^((Fintype.card H : ℝ)*Fintype.card (Square j k)/2)) atTop
      (𝓝 (Nat.card (CompatibleMatching (rowTypes c)) : ℝ)) := by
  apply constant_word_wick_limit (gaussianPoint d) (rowTypes c) unitRowHermite
  · exact fun h => index_injective (c h)
  · exact fun i => unitRowHermite_centered (tagIndex_ne_zero (unique _ _) (nonempty _ _))
  · intro a b
    rw [unitRowHermite_orthonormal hd]
    by_cases h : a=b <;> simp [h]
  · intro m f
    exact unitRowProduct_integrable _ _

private abbrev Labels (j k d : ℕ) (src : H → B) :=
  {t : (B → Fin d × Fin d) × (H → Col j k d) // ∀ h, ends (t.2 h)=t.1 (src h)}

private abbrev Diagrams (j k d : ℕ) (src : H → B) :=
  {t : ((B → Fin d × Fin d) × (H → Col j k d)) × Equiv.Perm (H × Square j k) //
    (∀ h, ends (t.1.2 h)=t.1.1 (src h)) ∧
    (∀ z, t.2 z≠z ∧ t.2 (t.2 z)=z) ∧ ∀ z, rowTypes t.1.2 z=rowTypes t.1.2 (t.2 z)}

private noncomputable def diagramsEquiv (src : H → B) :
    (Σ t : Labels j k d src, CompatibleMatching (rowTypes t.val.2)) ≃ Diagrams j k d src where
  toFun x := ⟨(x.1.val,x.2.val.val),x.1.property,x.2.val.property,x.2.property⟩
  invFun x := ⟨⟨x.val.1,x.property.1⟩,⟨⟨x.val.2,x.property.2.1⟩,x.property.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def routed (src : H → B) (A : Fin d → Fin d → ℝ) : ℝ :=
  ∑ q : B → Fin d × Fin d, ∏ h : H, A (q (src h)).1 (q (src h)).2

private theorem routed_expand (hd : 0< d) {m : ℕ} (src : H → B) (v : Fin m → Fin d → ℝ) :
    routed src ((Native.word j k).toShape.matrix v) = (wordScale j k d)^Fintype.card H *
      ∑ t : Labels j k d src, ∏ h, columnWord (t.val.2 h) v := by
  classical
  let P (t : (B → Fin d × Fin d) × (H → Col j k d)) := ∀ h, ends (t.2 h)=t.1 (src h)
  let W (c : H → Col j k d) := ∏ h, columnWord (c h) v
  have expand (q : B → Fin d × Fin d) :
      (∏ h, (Native.word j k).toShape.matrix v (q (src h)).1 (q (src h)).2) =
        (wordScale j k d)^Fintype.card H * ∑ c : H → Col j k d, if P (q,c) then W c else 0 := by
    simp_rw [matrix_entry hd v (q (src _))]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.prod_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    by_cases hp : P (q,c)
    · simp [hp,W,show ∀ h, ends (c h)=q (src h) from hp]
    · rw [ite_eq_right hp]
      obtain ⟨h,hh⟩ := not_forall.mp hp
      exact Finset.prod_eq_zero (Finset.mem_univ h) (ite_eq_right hh)
  unfold routed
  simp_rw [expand]
  rw [←Finset.mul_sum]
  congr 1
  calc
    _ = ∑ t : (B → Fin d × Fin d) × (H → Col j k d), if P t then W t.2 else 0 :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ t : Labels j k d src, W t.val.2 := by
      rw [←Finset.sum_filter]
      apply Finset.sum_subtype
      simp [P]

private theorem routed_limit (hd : 0< d) (src : H → B) :
    Tendsto (fun m : ℕ => (∫ v : Fin m → Fin d → ℝ, routed src ((Native.word j k).toShape.matrix v)
      ∂gaussianSample d m) / (m : ℝ)^((Fintype.card H : ℝ)*Fintype.card (Square j k)/2)) atTop
      (𝓝 ((wordScale j k d)^Fintype.card H*(Nat.card (Diagrams j k d src) : ℝ))) := by
  classical
  rw [←Nat.card_congr (diagramsEquiv (j:=j) (k:=k) (d:=d) src),Nat.card_sigma,Nat.cast_sum]
  simp_rw [routed_expand hd src,integral_const_mul]
  simp_rw [integral_finsetSum _ (fun (t : Labels j k d src) _ => word_integrable t.val.2 _),mul_div_assoc,Finset.sum_div]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ (fun (t : Labels j k d src) _ => by simpa only [mul_div_assoc] using word_limit hd t.val.2))

private def twoSrc (_ : Fin 2) : Unit := ()
private def fourSrc (h : Fin 4) : Bool := decide (2≤ h.val)

private noncomputable def frobeniusSum (A : Fin d → Fin d → ℝ) := ∑ l, ∑ r, (A l r)^2

private theorem routed_two (A : Fin d → Fin d → ℝ) : routed twoSrc A=frobeniusSum A := by
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a=b)
  unfold routed frobeniusSum
  rw [←Fintype.sum_prod_type (fun q : Fin d × Fin d => (A q.1 q.2)^2)]
  apply Fintype.sum_equiv (Equiv.funUnique Unit _) _ _
  intro q
  simp [twoSrc,pow_two,Equiv.funUnique]

private theorem routed_four (A : Fin d → Fin d → ℝ) : routed fourSrc A=(frobeniusSum A)^2 := by
  let _ : DecidableEq Bool := fun a b => Classical.propDecidable (a=b)
  let E := Fin d × Fin d
  let w (x : E) := (A x.1 x.2)^2
  have hs : frobeniusSum A=∑ x : E, w x := (Fintype.sum_prod_type w).symm
  unfold routed
  rw [hs,pow_two,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [←Fintype.sum_prod_type (fun x : E × E => w x.1*w x.2)]
  apply Fintype.sum_equiv (Equiv.boolArrowEquivProd E) _ _
  intro q
  simp [Fin.prod_univ_four,fourSrc,Equiv.boolArrowEquivProd,w,pow_two,mul_assoc]


private def forgetFour (t : Diagrams j k d fourSrc) : FourCopy.Contraction j k d := by
  refine ⟨(t.val.1.2,t.val.2),?_,fun z => ⟨(t.property.2.1 z).1,(t.property.2.1 z).2,?_⟩⟩
  · intro c o
    have he : ends (t.val.1.2 c)=ends (t.val.1.2 (WickPairing.tracePartner c)) := by
      rw [t.property.1 c,t.property.1 (WickPairing.tracePartner c)]
      fin_cases c <;> rfl
    cases o
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  · exact (tagIndex_eq_iff (unique _ _) (unique _ _)).1 (t.property.2.2 z)

private theorem forgetFour_injective : Function.Injective (forgetFour (j:=j) (k:=k) (d:=d)) := by
  intro t u h
  have hcols := congrArg (fun p : FourCopy.Contraction j k d => p.val.1) h
  have hm := congrArg (fun p : FourCopy.Contraction j k d => p.val.2) h
  change t.val.1.2=u.val.1.2 at hcols
  change t.val.2=u.val.2 at hm
  apply Subtype.ext
  apply Prod.ext _ hm
  apply Prod.ext _ hcols
  funext b
  have he (c : Fin 4) : t.val.1.1 (fourSrc c)=u.val.1.1 (fourSrc c) := by
    rw [←t.property.1,←u.property.1,hcols]
  cases b
  · exact he 0
  · exact he 2

private noncomputable def fromPaired (p : TwoCopy.Paired j k d) : Diagrams j k d twoSrc := by
  let C : Fin 2 → Col j k d := ![p.val.1,p.val.2]
  let e : Equiv.Perm (Fin 2 × Square j k) := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)
  have he : ends p.val.1=ends p.val.2 := Prod.ext (p.property.1 false) (p.property.1 true)
  have ht (a : Square j k) : index p.val.1 a=index p.val.2 a := by
    apply congrArg tagIndex
    apply (TwoCopy.tensorType_eq_iff _ _ _ _).2
    obtain ⟨f,hf⟩ := p.property.2 a
    exact ⟨f,fun x => ⟨(hf x).1,(hf x).2.symm⟩⟩
  refine ⟨((fun _ => ends p.val.1,C),e),?_,?_,?_⟩
  · intro c
    fin_cases c
    · rfl
    · exact he.symm
  · rintro ⟨c,a⟩
    fin_cases c <;> simp [e,Equiv.prodCongr_apply]
  · rintro ⟨c,a⟩
    fin_cases c <;> simp [e,rowTypes,C,ht a,Equiv.prodCongr_apply]

private theorem fromPaired_injective : Function.Injective (fromPaired (j:=j) (k:=k) (d:=d)) := by
  intro p q h
  exact Subtype.ext (Prod.ext
    (congrArg (fun u : Diagrams j k d twoSrc => u.val.1.2 0) h)
    (congrArg (fun u : Diagrams j k d twoSrc => u.val.1.2 1) h))

/-- The squared Frobenius norm of the native matrix for the maximal-cost word. -/
noncomputable def squaredFrobenius (j k : ℕ) {d m : ℕ} (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ l, ∑ r, ((Native.word j k).toShape.matrix v l r)^2

/-- The two-copy Gaussian limit contains at least one term for each compatible
pair of column labelings obtained by independently swapping the two columns
between consecutive squares of a stem. -/
theorem second_limit (j k d : ℕ) (hd : 0< d) :
    ∃ L : ℕ, d.descFactorial (2*((j+1)*(k+1))+1)*2^((j+1)*k) ≤ L ∧
      Tendsto (fun m : ℕ => (∫ v : Fin m → Fin d → ℝ, squaredFrobenius j k v ∂gaussianSample d m) /
        (m : ℝ)^((j+1)*(k+1))) atTop (𝓝 ((wordScale j k d)^2*(L : ℝ))) := by
  refine ⟨Nat.card (Diagrams j k d twoSrc),TwoCopy.paired_count.trans (Nat.card_le_card_of_injective _
    (fromPaired_injective (j:=j) (k:=k) (d:=d))),?_⟩
  have h := routed_limit (j:=j) (k:=k) hd twoSrc
  have he : ((Fintype.card (Fin 2) : ℝ)*Fintype.card (Square j k)/2)=(((j+1)*(k+1) : ℕ) : ℝ) := by
    simp [Fintype.card_prod]
    <;> ring
  simp_rw [he,Real.rpow_natCast] at h
  apply h.congr'
  filter_upwards with m
  apply congrArg (fun z : ℝ => z/(m : ℝ)^((j+1)*(k+1)))
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v => routed_two (fun l r => (Native.word j k).toShape.matrix v l r))

/-- The finite four-copy count bounds the limit of the second moment of the
squared Frobenius norm with its two independent trace identifications. -/
theorem fourth_limit (j k d : ℕ) (hd : 0< d) (hJ : (j+1)^2≤(j+1)*(k+1))
    (hsize : 2*((49*stepCount^6)*((j+1)*(k+1))^3)≤ d) :
    ∃ L : ℕ, L ≤ 2*baseCount*2^(2*((j+1)*(k+1)-(j+1)))*d^(4*((j+1)*(k+1))+2) ∧
      Tendsto (fun m : ℕ => (∫ v : Fin m → Fin d → ℝ, (squaredFrobenius j k v)^2 ∂gaussianSample d m) /
        (m : ℝ)^(2*((j+1)*(k+1)))) atTop (𝓝 ((wordScale j k d)^4*(L : ℝ))) := by
  let _ : Finite (FourCopy.Contraction j k d) := by unfold FourCopy.Contraction; infer_instance
  refine ⟨Nat.card (Diagrams j k d fourSrc),(Nat.card_le_card_of_injective _
    (forgetFour_injective (j:=j) (k:=k) (d:=d))).trans (FourCopy.contraction_count d hJ hsize),?_⟩
  have h := routed_limit (j:=j) (k:=k) hd fourSrc
  have he : ((Fintype.card (Fin 4) : ℝ)*Fintype.card (Square j k)/2)=((2*((j+1)*(k+1)) : ℕ) : ℝ) := by
    simp [Fintype.card_prod]
    <;> ring
  simp_rw [he,Real.rpow_natCast] at h
  apply h.congr'
  filter_upwards with m
  apply congrArg (fun z : ℝ => z/(m : ℝ)^(2*((j+1)*(k+1))))
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v => routed_four (fun l r => (Native.word j k).toShape.matrix v l r))


end EllipsoidFitting.Roadmap.StemComb.TopMoment
