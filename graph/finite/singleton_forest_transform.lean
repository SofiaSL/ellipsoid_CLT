import graph.finite.row_slot_substitution_no_return
import graph.finite.involution
import graph.finite.native
import graph.offdiag.schur.singleton.forest_signed_sum
import graph.mp.whole_strip_detector_bound

/-!
# Singleton forest transform

This module collects the following parts, each in its own section:

- `pendant_carrier_transport`: An actual old/fresh carrier and its proved generated-relation law transport all components and all oriented labels. Graph applications prove the carrier, relation and original-mate evaluations themsel
- `mixed_forest_transform`: Different complete coordinate kernels commute on different copies. Their same-copy composition can therefore be combined after the two whole signed families have been reduced independently.
- `singleton_forest_transform`: Exact finite composition of the full leading-tree coordinate kernel and the signed binomial singleton kernel, in any number of copies.
-/

/-! ## `pendant_carrier_transport` -/

section

/-! An actual old/fresh carrier and its proved generated-relation law
transport all components and all oriented labels. Graph applications
prove the carrier, relation and original-mate evaluations themselves. -/
open scoped Classical
namespace EllipsoidFitting.Graph.PendantComponent
variable {V W J : Type*}
section Carrier
variable (rel : V→ V→ Prop) (anchor : J→ V) (s : Setoid W) (E : V⊕J≃W)
  (hrel : ∀x y,s.r (E x) (E y)↔(upperSetoid rel anchor).r x y)

noncomputable def carrierQuotientEquiv : Quotient (upperSetoid rel anchor)≃Quotient s:=
  Quotient.congr E (fun x y=>(hrel x y).symm)

noncomputable def carrierClassEquiv : Quotient s≃Quotient (baseSetoid rel):=
  (carrierQuotientEquiv rel anchor s E hrel).symm.trans (quotientEquiv rel anchor)

@[simp] theorem carrierClassEquiv_mk (x : V⊕J) :
    carrierClassEquiv rel anchor s E hrel (Quotient.mk s (E x))=
      Quotient.mk (baseSetoid rel) (collapse anchor x):=by
  change quotientEquiv rel anchor
    ((carrierQuotientEquiv rel anchor s E hrel).symm (Quotient.mk s (E x)))=_
  have he : (carrierQuotientEquiv rel anchor s E hrel).symm (Quotient.mk s (E x))=
      Quotient.mk (upperSetoid rel anchor) x:=
    (carrierQuotientEquiv rel anchor s E hrel).symm_apply_apply (Quotient.mk _ x)
  rw [he]
  rfl

@[simp] theorem carrierClassEquiv_old (a : V) :
    carrierClassEquiv rel anchor s E hrel (Quotient.mk s (E (.inl a)))=
      Quotient.mk (baseSetoid rel) a:=
  carrierClassEquiv_mk rel anchor s E hrel (.inl a)

@[simp] theorem carrierClassEquiv_fresh (j : J) :
    carrierClassEquiv rel anchor s E hrel (Quotient.mk s (E (.inr j)))=
      Quotient.mk (baseSetoid rel) (anchor j):=
  carrierClassEquiv_mk rel anchor s E hrel (.inr j)

noncomputable def carrierComponentEquiv (a : V) :
    {w : W // s.r (E (.inl a)) w}≃
      Component rel a⊕{j : J // (baseSetoid rel).r a (anchor j)}:=by
  let A : {x : V⊕J // (upperSetoid rel anchor).r (.inl a) x}≃
      {w : W // s.r (E (.inl a)) w}:=
    Equiv.subtypeEquiv E (fun x=>(hrel (.inl a) x).symm)
  exact A.symm.trans (componentFiberEquiv rel anchor a)

include hrel in
theorem carrierComponent_card [Finite V] [Finite J] (a : V) :
    Nat.card {w : W // s.r (E (.inl a)) w}=
      Nat.card (Component rel a)+Nat.card {j : J // (baseSetoid rel).r a (anchor j)}:=by
  rw [Nat.card_congr (carrierComponentEquiv rel anchor s E hrel a),Nat.card_sum]

include hrel in
theorem carrierComponent_card_at_anchor [Finite V] [Finite J]
    (hclasses : ∀i j,(baseSetoid rel).r (anchor i) (anchor j)→ i=j) (i : J) :
    Nat.card {w : W // s.r (E (.inl (anchor i))) w}=
      Nat.card (Component rel (anchor i))+1:=by
  rw [carrierComponent_card rel anchor s E hrel]
  have hc : Nat.card {j : J // (baseSetoid rel).r (anchor i) (anchor j)}=1:=by
    let : Unique {j : J // (baseSetoid rel).r (anchor i) (anchor j)}:={
      default:=⟨i,(baseSetoid rel).refl _⟩
      uniq:=fun j=>Subtype.ext (hclasses i j.val j.property).symm }
    exact Nat.card_unique
  rw [hc]

include hrel in
theorem carrierComponent_card_other [Finite V] [Finite J] (a : V)
    (hother : ∀j,¬(baseSetoid rel).r a (anchor j)) :
    Nat.card {w : W // s.r (E (.inl a)) w}=Nat.card (Component rel a):=by
  let : IsEmpty {j : J // (baseSetoid rel).r a (anchor j)}:=⟨fun j=>hother j.val j.property⟩
  rw [carrierComponent_card rel anchor s E hrel]
  simp

/-- Literal old/fresh mate evaluations imply conjugacy on every actual
component. No component mate equation is postulated at a graph use. -/
theorem carrierClassEquiv_mate (f : V→ V) (g : J→ J)
    (M₀ : Quotient (baseSetoid rel)→ Quotient (baseSetoid rel))
    (M₁ : Quotient s→ Quotient s)
    (hbase : ∀a,M₀ (Quotient.mk _ a)=Quotient.mk _ (f a))
    (hold : ∀a,M₁ (Quotient.mk _ (E (.inl a)))=Quotient.mk _ (E (.inl (f a))))
    (hfresh : ∀j,M₁ (Quotient.mk _ (E (.inr j)))=Quotient.mk _ (E (.inr (g j))))
    (hanchor : ∀j,M₀ (Quotient.mk _ (anchor j))=Quotient.mk _ (anchor (g j)))
    (q : Quotient s) :
    carrierClassEquiv rel anchor s E hrel (M₁ q)=
      M₀ (carrierClassEquiv rel anchor s E hrel q):=by
  refine Quotient.inductionOn q ?_
  intro w
  obtain ⟨x,rfl⟩:=E.surjective w
  cases x with
  | inl a=>
    rw [hold a,carrierClassEquiv_old rel anchor s E hrel (f a),
      carrierClassEquiv_old rel anchor s E hrel a,hbase a]
  | inr j=>
    rw [hfresh j,carrierClassEquiv_fresh rel anchor s E hrel (g j),
      carrierClassEquiv_fresh rel anchor s E hrel j,hanchor j]

noncomputable def carrierAllLabelsEquiv {S : Type*}
    (M₀ : Quotient (baseSetoid rel)→ Quotient (baseSetoid rel))
    (M₁ : Quotient s→ Quotient s)
    (hM : ∀q,carrierClassEquiv rel anchor s E hrel (M₁ q)=
      M₀ (carrierClassEquiv rel anchor s E hrel q)) :
    FinitePairedInvolution.InvolutionTag M₀ S≃FinitePairedInvolution.InvolutionTag M₁ S:=
  (FinitePairedInvolution.involutionTagTransportEquiv M₁ M₀
    (carrierClassEquiv rel anchor s E hrel) hM).symm

@[simp] theorem carrierAllLabelsEquiv_apply {S : Type*}
    (M₀ : Quotient (baseSetoid rel)→ Quotient (baseSetoid rel))
    (M₁ : Quotient s→ Quotient s)
    (hM : ∀q,carrierClassEquiv rel anchor s E hrel (M₁ q)=
      M₀ (carrierClassEquiv rel anchor s E hrel q))
    (A : FinitePairedInvolution.InvolutionTag M₀ S) (q : Quotient s) :
    (carrierAllLabelsEquiv rel anchor s E hrel M₀ M₁ hM A).val q=
      A.val (carrierClassEquiv rel anchor s E hrel q):=rfl
end Carrier
end EllipsoidFitting.Graph.PendantComponent

end

/-! ## `mixed_forest_transform` -/

section

/-! Different complete coordinate kernels commute on different copies.
Their same-copy composition can therefore be combined after the two
whole signed families have been reduced independently. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
variable {I : Type}

 theorem nativeForestTransform_iterate_mixed_comm (A B : PowerSeries ℝ) (b : I)
    (bs : List I) (hb : b ∉ bs) (F : (I → ℕ) → ℝ) :
    nativeForestTransform A b (nativeForestIterate B bs F)=
      nativeForestIterate B bs (nativeForestTransform A b F):=by
  induction bs with
  | nil=>rfl
  | cons c cs ih=>
    have hbc : b≠c:=by intro h;subst c;exact hb (by simp)
    have htail : b ∉ cs:=by intro h;exact hb (by simp [h])
    funext l
    change nativeForestTransform A b (nativeForestTransform B c (nativeForestIterate B cs F)) l=_
    rw [nativeForestTransform_mixed_comm A B b c hbc]
    rw [ih htail]
    rfl

 theorem nativeForestIterate_same_copy_composition (A B C : PowerSeries ℝ)
    (hcomp : ∀(b : I) (F : (I → ℕ) → ℝ),
      nativeForestTransform A b (nativeForestTransform B b F)=nativeForestTransform C b F)
    (bs : List I) (hn : bs.Nodup) (F : (I → ℕ) → ℝ) :
    nativeForestIterate A bs (nativeForestIterate B bs F)=nativeForestIterate C bs F:=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    have ht:=List.nodup_cons.mp hn
    change nativeForestTransform A b
      (nativeForestIterate A bs (nativeForestTransform B b (nativeForestIterate B bs F)))=_
    rw [←nativeForestTransform_iterate_mixed_comm B A b bs ht.1]
    rw [hcomp,ih ht.2]
    rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `singleton_forest_transform` -/

section

/-! Exact finite composition of the full leading-tree coordinate kernel
and the signed binomial singleton kernel, in any number of copies. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
variable {I : Type}

 theorem setLength_twice (l : I → ℕ) (b : I) (n q : ℕ) :
    setLength (setLength l b n) b q=setLength l b q:=by
  funext c
  by_cases h : c=b <;> simp [setLength,h]

 theorem nativeForestTransform_eq_fin (T : PowerSeries ℝ) (b : I)
    (F : (I → ℕ) → ℝ) (l : I → ℕ) :
    nativeForestTransform T b F l=∑q : Fin (l b+1),F (setLength l b q.val)*
      PowerSeries.coeff (l b-q.val) (T^(q.val+1)):=by
  exact (Fin.sum_univ_eq_sum_range (fun q : ℕ=>F (setLength l b q)*
    PowerSeries.coeff (l b-q) (T^(q+1))) (l b+1)).symm

 theorem mpGeometricSeries_pow_coeff_choose (γ : ℝ) (q r : ℕ) :
    PowerSeries.coeff r ((MPInverse.mpGeometricSeries γ)^(q+1))=
      (Nat.choose (q+r) q : ℝ)*γ^r:=by
  have he : MPInverse.mpGeometricSeries γ=PowerSeries.rescale γ (PowerSeries.mk (1 : ℕ → ℝ)):=by
    ext k
    simp [MPInverse.mpGeometricSeries,PowerSeries.coeff_rescale]
  rw [he,←map_pow,PowerSeries.mk_one_pow_eq_mk_choose_add ℝ q,PowerSeries.coeff_rescale,PowerSeries.coeff_mk]
  ring

 theorem nativeForestTransform_geometric_eq_binomial (γ : ℝ) (b : I)
    (F : (I → ℕ) → ℝ) (l : I → ℕ) :
    nativeForestTransform (MPInverse.mpGeometricSeries γ) b F l=
      ∑q : Fin (l b+1),(Nat.choose (l b) q.val : ℝ)*γ^(l b-q.val)*F (setLength l b q.val):=by
  rw [nativeForestTransform_eq_fin]
  apply Finset.sum_congr rfl
  intro q _
  rw [mpGeometricSeries_pow_coeff_choose]
  have hq : q.val+(l b-q.val)=l b:=by have h:=q.isLt;omega
  rw [hq]
  ring

 theorem nativeForestTransform_geometric_eq_binomial_range (γ : ℝ) (b : I)
    (F : (I → ℕ) → ℝ) (l : I → ℕ) :
    nativeForestTransform (MPInverse.mpGeometricSeries γ) b F l=
      ∑q ∈ Finset.range (l b+1),(Nat.choose (l b) q : ℝ)*γ^(l b-q)*F (setLength l b q):=by
  unfold nativeForestTransform
  apply Finset.sum_congr rfl
  intro q hq
  rw [mpGeometricSeries_pow_coeff_choose]
  have h : q+(l b-q)=l b:=by have h:=Finset.mem_range.mp hq;omega
  rw [h]
  ring

 theorem nativeForestTransform_leading_singleton_comp (d m : ℕ) (b : I)
    (F : (I → ℕ) → ℝ) :
    nativeForestTransform (gramLocalTreeWeightSeries d m) b
      (nativeForestTransform (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) b F)=
      nativeForestTransform (gramIndependentGapWeightSeries d m) b F:=by
  funext l
  calc
    _=∑q : Fin (l b+1),
      (∑n : Fin (q.val+1),(q.val.choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(q.val-n.val)*
        F (setLength l b n.val))*
      PowerSeries.coeff (l b-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)):=by
      rw [nativeForestTransform_eq_fin]
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      have hg:=nativeForestTransform_geometric_eq_binomial_range (2*(m : ℝ)*(d : ℝ)⁻¹^2) b F (setLength l b q.val)
      simp only [setLength_same,setLength_twice] at hg
      calc
        _=∑n ∈ Finset.range (q.val+1),(q.val.choose n : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(q.val-n)*
          F (setLength l b n):=hg
        _=_:=(Fin.sum_univ_eq_sum_range
          (fun n : ℕ=>(q.val.choose n : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(q.val-n)*F (setLength l b n))
          (q.val+1)).symm
    _=∑n : Fin (l b+1),F (setLength l b n.val)*
      PowerSeries.coeff (l b-n.val) ((gramIndependentGapWeightSeries d m)^(n.val+1)):=
        singletonForest_binomial_convolution d m (l b) (fun n=>F (setLength l b n))
    _=_:=(nativeForestTransform_eq_fin _ b F l).symm

 theorem nativeForestIterate_leading_singleton_comp (d m : ℕ) (bs : List I)
    (hn : bs.Nodup) (F : (I → ℕ) → ℝ) :
    nativeForestIterate (gramLocalTreeWeightSeries d m) bs
      (nativeForestIterate (MPInverse.mpGeometricSeries (2*(m : ℝ)*(d : ℝ)⁻¹^2)) bs F)=
      nativeForestIterate (gramIndependentGapWeightSeries d m) bs F:=by
  exact nativeForestIterate_same_copy_composition _ _ _
    (nativeForestTransform_leading_singleton_comp d m) bs hn F

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
