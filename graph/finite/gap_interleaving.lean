import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Gap interleaving

This module collects the following parts, each in its own section:

- `coordinate_adjoint`: Exact signed finite-coordinate adjoints. Swapping the selected coordinate with its summation variable preserves every other coordinate and gives a product-weight convolution without taking absolute va
- `coordinate_iterate_adjoint`: Complete signed coordinate transforms move to product coefficient weights exactly. Distinct copies are each convolved once; no absolute value, degree envelope, or independence of the response is assum
- `divided_difference_branches`: The literal finite branch family for iterated divided differences
- `gap_interleaving`: Actual chronological interleaving of retained edges and all gap edges. The two position formulas are computed gapPrefix sums; injectivity and exact cardinality construct the complete edge equivalence.
-/

/-! ## `coordinate_adjoint` -/

section

/-! Exact signed finite-coordinate adjoints. Swapping the selected
coordinate with its summation variable preserves every other coordinate
and gives a product-weight convolution without taking absolute values. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteCoordinateAdjoint
variable {I : Type*} [Fintype I] {A : I → Type*} [∀i,Fintype (A i)]

omit [(i : I) → Fintype (A i)] in
noncomputable def coordinateSwap (b : I) :
    ((i : I) → A i)×A b≃((i : I) → A i)×A b:=by
  classical
  exact {
    toFun:=fun z=>(Function.update z.1 b z.2,z.1 b)
    invFun:=fun z=>(Function.update z.1 b z.2,z.1 b)
    left_inv:=by
      intro z
      apply Prod.ext
      · funext c
        by_cases hc : c=b
        · subst c;simp
        · simp [Function.update_of_ne hc]
      · simp
    right_inv:=by
      intro z
      apply Prod.ext
      · funext c
        by_cases hc : c=b
        · subst c;simp
        · simp [Function.update_of_ne hc]
      · simp }

 omit [(i : I) → Fintype (A i)] in
 theorem prod_coordinate_update (w : (i : I) → A i → ℝ)
    (x : (i : I) → A i) (b : I) (y : A b) :
    (∏i : I,w i (Function.update x b y i))=
      w b y*∏i∈Finset.univ.erase b,w i (x i):=by
  classical
  rw [←Finset.mul_prod_erase Finset.univ (fun i=>w i (Function.update x b y i))
    (Finset.mem_univ b)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

 omit [(i : I) → Fintype (A i)] in
 theorem prod_weight_update (w : (i : I) → A i → ℝ)
    (x : (i : I) → A i) (b : I) (v : A b → ℝ) :
    (∏i : I,(Function.update w b v i) (x i))=
      v (x b)*∏i∈Finset.univ.erase b,w i (x i):=by
  classical
  rw [←Finset.mul_prod_erase Finset.univ (fun i=>(Function.update w b v i) (x i))
    (Finset.mem_univ b)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

noncomputable def coordinateTransform (b : I) (K : A b → A b → ℝ)
    (F : ((i : I) → A i) → ℝ) (x : (i : I) → A i) : ℝ:=by
  classical
  exact ∑y : A b,F (Function.update x b y)*K (x b) y

 theorem coordinateTransform_adjoint (b : I) (K : A b → A b → ℝ)
    (w : (i : I) → A i → ℝ) (F : ((i : I) → A i) → ℝ) :
    (∑x : (i : I) → A i,(∏i : I,w i (x i))*coordinateTransform b K F x)=
      ∑x : (i : I) → A i,(∏i : I,
        (Function.update w b (fun r=>∑y : A b,w b y*K y r) i) (x i))*F x:=by
  classical
  let H : (((i : I) → A i)×A b) → ℝ:=
    fun z=>(∏i : I,w i (z.1 i))*F (Function.update z.1 b z.2)*K (z.1 b) z.2
  calc
    _=∑z : (((i : I) → A i)×A b),H z:=by
      rw [Fintype.sum_prod_type]
      unfold coordinateTransform H
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _=∑z : (((i : I) → A i)×A b),H (coordinateSwap b z):=
      ((coordinateSwap b).sum_comp H).symm
    _=∑x : (i : I) → A i,∑y : A b,
        (w b y*∏i∈Finset.univ.erase b,w i (x i))*F x*K y (x b):=by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hu : Function.update (Function.update x b y) b (x b)=x:=by
        funext i
        by_cases hi : i=b
        · subst i;simp
        · simp [Function.update_of_ne hi]
      change (∏i : I,w i (Function.update x b y i))*
        F (Function.update (Function.update x b y) b (x b))*
          K ((Function.update x b y) b) (x b)=_
      rw [hu,Function.update_self,prod_coordinate_update]
    _=_:=by
      apply Finset.sum_congr rfl
      intro x _
      rw [prod_weight_update,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring

end EllipsoidFitting.Graph.FiniteCoordinateAdjoint

end

/-! ## `coordinate_iterate_adjoint` -/

section

/-! Complete signed coordinate transforms move to product coefficient
weights exactly. Distinct copies are each convolved once; no absolute
value, degree envelope, or independence of the response is assumed. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteCoordinateAdjoint
variable {I : Type*} [Fintype I] {A : I → Type*} [∀i,Fintype (A i)]

noncomputable def coordinateIterate (K : (i : I) → A i → A i → ℝ) :
    List I → (((i : I) → A i) → ℝ) → (((i : I) → A i) → ℝ)
  | [],F=>F
  | b::bs,F=>coordinateTransform b (K b) (coordinateIterate K bs F)

omit [Fintype I] in
noncomputable def adjointWeights (K : (i : I) → A i → A i → ℝ) :
    List I → ((i : I) → A i → ℝ) → ((i : I) → A i → ℝ)
  | [],w=>w
  | b::bs,w=>adjointWeights K bs (Function.update w b (fun r=>∑q : A b,w b q*K b q r))

 theorem coordinateIterate_adjoint (K : (i : I) → A i → A i → ℝ)
    (bs : List I) (w : (i : I) → A i → ℝ) (F : ((i : I) → A i) → ℝ) :
    (∑x : (i : I) → A i,(∏i : I,w i (x i))*coordinateIterate K bs F x)=
      ∑x : (i : I) → A i,(∏i : I,adjointWeights K bs w i (x i))*F x:=by
  induction bs generalizing w with
  | nil=>rfl
  | cons b bs ih=>
    change (∑x : (i : I) → A i,(∏i : I,w i (x i))*
      coordinateTransform b (K b) (coordinateIterate K bs F) x)=_
    rw [coordinateTransform_adjoint,ih]
    rfl

 omit [Fintype I] in
 theorem adjointWeights_apply_of_not_mem (K : (i : I) → A i → A i → ℝ)
    (bs : List I) (w : (i : I) → A i → ℝ) (b : I) (hb : b∉bs) :
    adjointWeights K bs w b=w b:=by
  classical
  induction bs generalizing w with
  | nil=>rfl
  | cons c cs ih=>
    have hbc : b≠c:=by intro h;subst c;exact hb (by simp)
    have ht : b∉cs:=by intro h;exact hb (by simp [h])
    change adjointWeights K cs (Function.update w c (fun r=>∑q : A c,w c q*K c q r)) b=_
    rw [ih _ ht,Function.update_of_ne hbc]

 omit [Fintype I] in
 theorem adjointWeights_apply_of_mem (K : (i : I) → A i → A i → ℝ)
    (bs : List I) (w : (i : I) → A i → ℝ) (hn : bs.Nodup) (b : I) (hb : b∈bs) :
    adjointWeights K bs w b=fun r=>∑q : A b,w b q*K b q r:=by
  classical
  induction bs generalizing w with
  | nil=>simp at hb
  | cons c cs ih=>
    have ht:=List.nodup_cons.mp hn
    by_cases hbc : b=c
    · subst c
      change adjointWeights K cs (Function.update w b (fun r=>∑q : A b,w b q*K b q r)) b=_
      rw [adjointWeights_apply_of_not_mem K cs _ b ht.1,Function.update_self]
    · have hbt : b∈cs:=by simpa [hbc] using hb
      change adjointWeights K cs (Function.update w c (fun r=>∑q : A c,w c q*K c q r)) b=_
      rw [ih _ ht.2 hbt]
      simp only [Function.update_of_ne hbc]

 theorem coordinateIterate_adjoint_full (K : (i : I) → A i → A i → ℝ)
    (bs : List I) (hn : bs.Nodup) (hc : bs.toFinset=Finset.univ)
    (w : (i : I) → A i → ℝ) (F : ((i : I) → A i) → ℝ) :
    (∑x : (i : I) → A i,(∏i : I,w i (x i))*coordinateIterate K bs F x)=
      ∑x : (i : I) → A i,(∏i : I,∑q : A i,w i q*K i q (x i))*F x:=by
  classical
  rw [coordinateIterate_adjoint]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hi : i∈bs:=List.mem_toFinset.mp (by rw [hc];exact Finset.mem_univ i)
  rw [adjointWeights_apply_of_mem K bs w hn i hi]

end EllipsoidFitting.Graph.FiniteCoordinateAdjoint

end

/-! ## `divided_difference_branches` -/

section

/-! # The literal finite branch family for iterated divided differences

Every quotient step chooses an actual degree split. Its remaining degree
decreases by one. These are finite constructed choices, with polynomial
cardinality per quotient step and an exact total-degree identity.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPDividedDifference

def DifferenceBranch : ℕ → ℕ → Type
  | 0,_ => Unit
  | _+1,0 => Empty
  | r+1,n+1 => Σ i : Fin (n+1),DifferenceBranch r (n-i.val)

noncomputable instance differenceBranchFintype (r n : ℕ) : Fintype (DifferenceBranch r n) := by
  induction r generalizing n with
  | zero => dsimp only [DifferenceBranch];infer_instance
  | succ r ih =>
    cases n with
    | zero => dsimp only [DifferenceBranch];infer_instance
    | succ n =>
      dsimp only [DifferenceBranch]
      letI (i : Fin (n+1)) : Fintype (DifferenceBranch r (n-i.val)) := ih (n-i.val)
      infer_instance

def differenceBranchDegrees : (r n : ℕ) → DifferenceBranch r n → List ℕ
  | 0,n,_ => [n]
  | _+1,0,b => nomatch b
  | r+1,n+1,b => b.1.val::differenceBranchDegrees r (n-b.1.val) b.2

theorem differenceBranchDegrees_length (r n : ℕ) (b : DifferenceBranch r n) :
    (differenceBranchDegrees r n b).length=r+1 := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    cases n with
    | zero => exact nomatch b
    | succ n =>
      rcases b with ⟨i,b⟩
      simp only [differenceBranchDegrees,List.length_cons,ih]

theorem differenceBranchDegrees_sum (r n : ℕ) (b : DifferenceBranch r n) :
    (differenceBranchDegrees r n b).sum+r=n := by
  induction r generalizing n with
  | zero => simp only [differenceBranchDegrees,List.sum_cons,List.sum_nil,Nat.add_zero]
  | succ r ih =>
    cases n with
    | zero => exact nomatch b
    | succ n =>
      rcases b with ⟨i,b⟩
      have h := ih (n-i.val) b
      have hi := i.isLt
      simp only [differenceBranchDegrees,List.sum_cons]
      omega

theorem differenceBranch_order_le_degree (r n : ℕ) (b : DifferenceBranch r n) : r≤ n := by
  have h := differenceBranchDegrees_sum r n b
  omega

/-- Each of r actual quotient steps contributes at most one polynomial
factor n+1 to the number of degree branches. -/
theorem differenceBranch_card_le (r n : ℕ) :
    Nat.card (DifferenceBranch r n)≤(n+1)^r := by
  induction r generalizing n with
  | zero => simp only [DifferenceBranch,Nat.card_unique,pow_zero,le_refl]
  | succ r ih =>
    cases n with
    | zero => simp only [DifferenceBranch,Nat.card_of_isEmpty,Nat.zero_add,one_pow,Nat.zero_le]
    | succ n =>
      change Nat.card (Σ i : Fin (n+1),DifferenceBranch r (n-i.val))≤(n+1+1)^(r+1)
      calc
        _=∑ i : Fin (n+1),Nat.card (DifferenceBranch r (n-i.val)) := Nat.card_sigma
        _≤∑ _i : Fin (n+1),(n+2)^r := by
          apply Finset.sum_le_sum
          intro i _
          exact (ih (n-i.val)).trans (Nat.pow_le_pow_left (by omega : n-i.val+1≤ n+2) r)
        _=(n+1)*(n+2)^r := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
        _≤(n+2)*(n+2)^r := Nat.mul_le_mul_right _ (by omega)
        _=_ := by rw [pow_succ];ring

end EllipsoidFitting.Graph.MPDividedDifference

end

/-! ## `gap_interleaving` -/

section

/-! Actual chronological interleaving of retained edges and all gap edges.
The two position formulas are computed gapPrefix sums; injectivity and exact
cardinality construct the complete edge equivalence. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteGapInterleaving
variable {l n r : ℕ}

noncomputable def gapPrefix (F : Fin r→ℕ) (k : ℕ) : ℕ:=
  ∑j∈Finset.univ.filter (fun j : Fin r=>j.val< k),F j

 theorem prefix_mono (F : Fin r→ℕ) {a b : ℕ} (hab : a≤ b) : gapPrefix F a≤ gapPrefix F b:=by
  simp only [gapPrefix,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> omega

 theorem prefix_le_total (F : Fin r→ℕ) (k : ℕ) : gapPrefix F k≤∑j : Fin r,F j:=by
  simp only [gapPrefix,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> omega

 theorem prefix_succ_fin (F : Fin r→ℕ) (j : Fin r) :
    gapPrefix F (j.val+1)=gapPrefix F j.val+F j:=by
  have h : Finset.univ.filter (fun i : Fin r=>i.val< j.val+1)=
      insert j (Finset.univ.filter (fun i : Fin r=>i.val< j.val)):=by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  have hj : j∉Finset.univ.filter (fun i : Fin r=>i.val< j.val):=by simp
  unfold gapPrefix
  rw [h,Finset.sum_insert hj]
  omega

 theorem prefix_eq_Iio (F : Fin r→ℕ) (j : Fin r) :
    gapPrefix F j.val=∑i∈Finset.Iio j,F i:=by
  unfold gapPrefix
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    rfl
  · intro i _
    rfl

 theorem prefix_eq_total (F : Fin r→ℕ) (k : ℕ) (hk : r≤ k) : gapPrefix F k=∑j : Fin r,F j:=by
  have h : Finset.univ.filter (fun j : Fin r=>j.val< k)=Finset.univ:=by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact j.isLt.trans_le hk
  rw [gapPrefix,h]

noncomputable def oldPosition (F : Fin r→ℕ) (hF : ∑j : Fin r,F j=n) (e : Fin l) : Fin (l+n):=
  ⟨e.val+gapPrefix F (e.val+1),by have h:=prefix_le_total F (e.val+1);rw [hF] at h;have he:=e.isLt;omega⟩

noncomputable def newPosition (F : Fin r→ℕ) (hr : r≤ l+1) (hF : ∑j : Fin r,F j=n)
    (j : Fin r) (a : Fin (F j)) : Fin (l+n):=
  ⟨j.val+gapPrefix F j.val+a.val,by
    have hs:=prefix_succ_fin F j
    have ht:=prefix_le_total F (j.val+1)
    rw [hF] at ht
    have hj:=j.isLt
    have ha:=a.isLt
    omega⟩

 theorem oldPosition_strictMono (F : Fin r→ℕ) (hF : ∑j : Fin r,F j=n) :
    StrictMono (oldPosition (l:=l) F hF):=by
  intro e f hef
  have hp:=prefix_mono F (show e.val+1≤ f.val+1 by exact Nat.succ_le_succ hef.le)
  change e.val+gapPrefix F (e.val+1)< f.val+gapPrefix F (f.val+1)
  change e.val< f.val at hef
  omega

 theorem newPosition_lt_of_gap_lt (F : Fin r→ℕ) (hr : r≤ l+1) (hF : ∑j : Fin r,F j=n)
    (j k : Fin r) (a : Fin (F j)) (b : Fin (F k)) (hjk : j< k) :
    newPosition F hr hF j a< newPosition F hr hF k b:=by
  have hp:=prefix_mono F (show j.val+1≤ k.val by exact hjk)
  have hs:=prefix_succ_fin F j
  have ha:=a.isLt
  change j.val+gapPrefix F j.val+a.val< k.val+gapPrefix F k.val+b.val
  change j.val< k.val at hjk
  omega

 theorem oldPosition_ne_newPosition (F : Fin r→ℕ) (hr : r≤ l+1) (hF : ∑j : Fin r,F j=n)
    (e : Fin l) (j : Fin r) (a : Fin (F j)) : oldPosition F hF e≠newPosition F hr hF j a:=by
  intro heq
  have hv:=congrArg Fin.val heq
  change e.val+gapPrefix F (e.val+1)=j.val+gapPrefix F j.val+a.val at hv
  by_cases hej : e.val< j.val
  · have hp:=prefix_mono F (show e.val+1≤ j.val by omega)
    omega
  · have hp:=prefix_mono F (show j.val+1≤ e.val+1 by omega)
    have hs:=prefix_succ_fin F j
    have ha:=a.isLt
    omega

noncomputable def edgeMap (F : Fin r→ℕ) (hr : r≤ l+1) (hF : ∑j : Fin r,F j=n) :
    Fin l⊕(Σj : Fin r,Fin (F j))→ Fin (l+n)
  | .inl e=>oldPosition F hF e
  | .inr ⟨j,a⟩=>newPosition F hr hF j a

 theorem edgeMap_injective (F : Fin r→ℕ) (hr : r≤ l+1) (hF : ∑j : Fin r,F j=n) :
    Function.Injective (edgeMap F hr hF):=by
  intro x y h
  cases x with
  | inl e=>
    cases y with
    | inl f=>exact congrArg Sum.inl ((oldPosition_strictMono F hF).injective h)
    | inr y=>
      rcases y with ⟨j,a⟩
      exact False.elim (oldPosition_ne_newPosition F hr hF e j a h)
  | inr x=>
    rcases x with ⟨j,a⟩
    cases y with
    | inl e=>exact False.elim (oldPosition_ne_newPosition F hr hF e j a h.symm)
    | inr y=>
      rcases y with ⟨k,b⟩
      have hjk : j=k:=by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hjk|hkj
        · exact (ne_of_lt (newPosition_lt_of_gap_lt F hr hF j k a b hjk)) h
        · exact (ne_of_lt (newPosition_lt_of_gap_lt F hr hF k j b a hkj)) h.symm
      subst k
      have hab : a=b:=by
        apply Fin.ext
        have hv:=congrArg Fin.val h
        change j.val+gapPrefix F j.val+a.val=j.val+gapPrefix F j.val+b.val at hv
        omega
      subst b
      rfl

noncomputable def interleavingEquiv (F : Fin r→ℕ) (hr : r≤ l+1) (hF : ∑j : Fin r,F j=n) :
    Fin l⊕(Σj : Fin r,Fin (F j))≃Fin (l+n):=
  Equiv.ofBijective (edgeMap F hr hF) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨edgeMap_injective F hr hF,by simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin];rw [hF]⟩)

 theorem interleavingEquiv_old (F : Fin r→ℕ) (hr : r≤ l+1) (hF : ∑j : Fin r,F j=n) (e : Fin l) :
    (interleavingEquiv F hr hF (.inl e)).val=e.val+gapPrefix F (e.val+1):=rfl

 theorem interleavingEquiv_new (F : Fin r→ℕ) (hr : r≤ l+1) (hF : ∑j : Fin r,F j=n)
    (j : Fin r) (a : Fin (F j)) :
    (interleavingEquiv F hr hF (.inr ⟨j,a⟩)).val=j.val+gapPrefix F j.val+a.val:=rfl

end EllipsoidFitting.Graph.FiniteGapInterleaving

end
