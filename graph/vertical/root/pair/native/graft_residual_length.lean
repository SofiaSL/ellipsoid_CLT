import graph.vertical.root.pair.native.leading_interval_lift
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.maximal.forest

/-!
# Graft residual length

This module collects the following parts, each in its own section:

- `gap_joint_recovery`: Joint recovery of an independent native leading array, all its actual class labels, and the complete shorter mixed word. The actual input frontier is the only domain condition. In particular the raw s
- `graft_residual_length`: A genuine native leading graft preserves the number of residual edges. The retained-edge bijection is computed from literal chronology; its membership equivalence follows from actual maximal-component
-/

/-! ## `gap_joint_recovery` -/

section

/-! Joint recovery of an independent native leading array, all its actual
class labels, and the complete shorter mixed word. The actual input
frontier is the only domain condition. In particular the raw shorter
word, the component words and their labels are not supplied for recovery. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

omit [Fintype B] in
private theorem maximal_word_congr (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {l : B → ℕ} {d m : ℕ} (X Y : Word τ k next d m l)
    (h : X=Y) (I : LinearSite l) :
    MaximalLeading τ k next X.1 X.2 I ↔ MaximalLeading τ k next Y.1 Y.2 I := by
  cases h
  rfl

omit [Fintype B] in
private theorem maximal_eq_of_stop_eq (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {l : B → ℕ} {d m : ℕ} (X : Word τ k next d m l)
    (I J : LinearSite l) (hc : I.1=J.1)
    (hI : MaximalLeading τ k next X.1 X.2 I) (hJ : MaximalLeading τ k next X.1 X.2 J)
    (hs : I.stop=J.stop) : I=J := by
  by_contra hne
  have hsep:=maximal_leading_separated τ k next X.1 X.2 I J hI hJ hc hne
  have hi:=I.2.property
  have hj:=J.2.property
  change I.start < I.stop at hi
  change J.start < J.stop at hj
  rcases hsep with hsep|hsep <;> omega

private theorem head_zero_no_maximal_end (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (l : B → ℕ) (b : B) (r n : ℕ)
    (hr : r+1 ≤ l b+1) (C : IndependentLeadingGapArray (r+1) n)
    (F : IndependentLeadingGapLabels d m (r+1) n C) (X : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X b (r+1)) (hzero : C.1.val=0)
    (J : LinearSite (growLength l b n)) (hc : J.1=b)
    (hJ : MaximalLeading τ k next
      (leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X).1
      (leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X).2 J) : J.stop ≠ r+n := by
  rcases C with ⟨⟨q,hq⟩,C,T⟩
  change q=0 at hzero
  subst q
  rcases F with ⟨F,G⟩
  let p : Fin (l b+1) := ⟨r,by omega⟩
  let Y:=leadingNumericGraft τ k l next b p 0 C F X
  let hr' : r ≤ growLength l b 0 b+1 := by rw [growLength_same];omega
  let U:=leadingNumericGapArrayInsert τ k next b r n (growLength l b 0) hr' T G Y
  let h:=growLength_comp_of_le l b n 0 (Nat.zero_le n)
  let J':=siteLengthCast h.symm J
  have hJJ : siteLengthCast h J'=J := siteLengthCast_apply_symm h J
  have hJ' : MaximalLeading τ k next U.1 U.2 J' := by
    apply (wordCast_maximal_iff τ k next h U J').mp
    exact hJJ.symm ▸ hJ
  have hc' : J'.1=b := (siteLengthCast_copy h.symm J).trans hc
  have hY:=leadingNumericGraft_startLowerBound τ k next b p 0 C F X hf
  have hne:=leadingNumericGapArrayInsert_no_maximal_at_boundary τ k next b r n
    (growLength l b 0) hr' T G Y hY J' hc' hJ'
  intro he
  apply hne
  exact (siteLengthCast_stop h.symm J).trans he

 theorem leadingNumericGapArrayInsert_equal_head_length (τ : B → FramedShape)
    (k : B → Fin 3) (next : B → B) {d m : ℕ} (l : B → ℕ) (b : B)
    (r n : ℕ) (hr : r+1 ≤ l b+1) (C D : IndependentLeadingGapArray (r+1) n)
    (F : IndependentLeadingGapLabels d m (r+1) n C)
    (G : IndependentLeadingGapLabels d m (r+1) n D)
    (X Y : Word τ k next d m l)
    (hf : LeadingStartLowerBound τ k next X b (r+1))
    (hg : LeadingStartLowerBound τ k next Y b (r+1))
    (he : leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X=
      leadingNumericGapArrayInsert τ k next b (r+1) n l hr D G Y) : C.1.val=D.1.val := by
  by_cases hC : 0 < C.1.val
  · have hCM:=leadingNumericGapArrayInsert_head_maximal τ k next l b r n hr C F X hf hC
    by_cases hD : 0 < D.1.val
    · have hDM:=leadingNumericGapArrayInsert_head_maximal τ k next l b r n hr D G Y hg hD
      have hDM' : MaximalLeading τ k next
          (leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X).1
          (leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X).2
          (nativeHeadSite l b r n D.1.val hr hD (by have h:=D.1.isLt;omega)) :=
        (maximal_word_congr τ k next _ _ he _).mpr hDM
      have hs:=maximal_eq_of_stop_eq τ k next
        (leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X)
        (nativeHeadSite l b r n C.1.val hr hC (by have h:=C.1.isLt;omega))
        (nativeHeadSite l b r n D.1.val hr hD (by have h:=D.1.isLt;omega))
        rfl hCM hDM' rfl
      exact (nativeHeadSite_length l b r n C.1.val hr hC (by have h:=C.1.isLt;omega)).symm.trans
        ((congrArg LinearSite.length hs).trans
          (nativeHeadSite_length l b r n D.1.val hr hD (by have h:=D.1.isLt;omega)))
    · have hD0 : D.1.val=0 := by omega
      have hCM' : MaximalLeading τ k next
          (leadingNumericGapArrayInsert τ k next b (r+1) n l hr D G Y).1
          (leadingNumericGapArrayInsert τ k next b (r+1) n l hr D G Y).2
          (nativeHeadSite l b r n C.1.val hr hC (by have h:=C.1.isLt;omega)) :=
        (maximal_word_congr τ k next _ _ he _).mp hCM
      exact False.elim ((head_zero_no_maximal_end τ k next l b r n hr D G Y hg hD0 _ rfl hCM') rfl)
  · have hC0 : C.1.val=0 := by omega
    by_cases hD : 0 < D.1.val
    · have hDM:=leadingNumericGapArrayInsert_head_maximal τ k next l b r n hr D G Y hg hD
      have hDM' : MaximalLeading τ k next
          (leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X).1
          (leadingNumericGapArrayInsert τ k next b (r+1) n l hr C F X).2
          (nativeHeadSite l b r n D.1.val hr hD (by have h:=D.1.isLt;omega)) :=
        (maximal_word_congr τ k next _ _ he _).mpr hDM
      exact False.elim ((head_zero_no_maximal_end τ k next l b r n hr C F X hf hC0 _ rfl hDM') rfl)
    · omega

abbrev NativeFrontierInput (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (d m : ℕ) (b : B) (r n : ℕ) (l : B → ℕ) :=
  ΣC : IndependentLeadingGapArray r n,IndependentLeadingGapLabels d m r n C ×
    {X : Word τ k next d m l // LeadingStartLowerBound τ k next X b r}

noncomputable def leadingNumericFrontierDecode (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (b : B) (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1)
    (Z : NativeFrontierInput τ k next d m b r n l) : Word τ k next d m (growLength l b n) :=
  leadingNumericGapArrayInsert τ k next b r n l hr Z.1 Z.2.1 Z.2.2.val

 theorem leadingNumericFrontierDecode_injective (τ : B → FramedShape) (k : B → Fin 3)
    (next : B → B) {d m : ℕ} (b : B) (r n : ℕ) (l : B → ℕ) (hr : r ≤ l b+1) :
    Function.Injective (leadingNumericFrontierDecode τ k next (d:=d) (m:=m) b r n l hr) := by
  induction r generalizing n l with
  | zero =>
    cases n with
    | zero =>
      rintro ⟨C,F,⟨X,hf⟩⟩ ⟨D,G,⟨Y,hg⟩⟩ he
      have hCD : C=D := by
        change @Eq Unit C D
        exact Subsingleton.elim _ _
      cases hCD
      have hFG : F=G := by
        change @Eq Unit F G
        exact Subsingleton.elim _ _
      cases hFG
      have hXY : X=Y := wordCast_injective τ k next (growLength_zero l b).symm he
      cases hXY
      rfl
    | succ n => rintro ⟨C,_,_⟩;exact Empty.elim C
  | succ r ih =>
    rintro ⟨C,F,⟨X,hf⟩⟩ ⟨D,G,⟨Y,hg⟩⟩ he
    have hq:=leadingNumericGapArrayInsert_equal_head_length τ k next l b r n hr C D F G X Y hf hg he
    rcases C with ⟨c,H,T⟩
    rcases D with ⟨d,J,U⟩
    have hcd : c=d := Fin.ext hq
    subst d
    rcases F with ⟨FH,FT⟩
    rcases G with ⟨GH,GT⟩
    let p : Fin (l b+1) := ⟨r,by omega⟩
    let HX:=leadingNumericGraft τ k l next b p c.val H FH X
    let HY:=leadingNumericGraft τ k l next b p c.val J GH Y
    have hxf:=leadingNumericGraft_startLowerBound τ k next b p c.val H FH X hf
    have hyf:=leadingNumericGraft_startLowerBound τ k next b p c.val J GH Y hg
    let hr' : r ≤ growLength l b c.val b+1 := by rw [growLength_same];omega
    let h:=growLength_comp_of_le l b n c.val (by have hc:=c.isLt;omega)
    change wordCast τ k next h
        (leadingNumericGapArrayInsert τ k next b r (n-c.val) (growLength l b c.val) hr' T FT HX)=
      wordCast τ k next h
        (leadingNumericGapArrayInsert τ k next b r (n-c.val) (growLength l b c.val) hr' U GT HY) at he
    have htail : (⟨T,FT,⟨HX,hxf⟩⟩ : NativeFrontierInput τ k next d m b r (n-c.val) (growLength l b c.val))=
        ⟨U,GT,⟨HY,hyf⟩⟩ := ih (n-c.val) (growLength l b c.val) hr'
          (wordCast_injective τ k next h he)
    have hTU : T=U := congrArg Sigma.fst htail
    subst U
    have htRest : (FT,(⟨HX,hxf⟩ : {Z : Word τ k next d m (growLength l b c.val) //
        LeadingStartLowerBound τ k next Z b r}))=(GT,⟨HY,hyf⟩) := eq_of_heq (Sigma.mk.inj htail).2
    have hhead : (⟨H,FH,X⟩ : ΣC : GramRootedLeadingWord c.val,
        LeadingWordLabels d m c.val C × Word τ k next d m l)=⟨J,GH,Y⟩ := by
      apply leadingNumericGraft_full_joint_injective τ k l next b p c.val
      exact congrArg Subtype.val (congrArg Prod.snd htRest)
    have hHJ : H=J := congrArg Sigma.fst hhead
    subst J
    have hhRest : (FH,X)=(GH,Y) := eq_of_heq (Sigma.mk.inj hhead).2
    have hFG : FH=GH := congrArg Prod.fst hhRest
    cases hFG
    have hXY : X=Y := congrArg Prod.snd hhRest
    cases hXY
    have hFT : FT=GT := congrArg Prod.fst htRest
    cases hFT
    rfl

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `graft_residual_length` -/

section

/-! A genuine native leading graft preserves the number of residual
edges. The retained-edge bijection is computed from literal chronology;
its membership equivalence follows from actual maximal-component
classification, without an erasure-order or decoder premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
  {l : B→ℕ} {t d m d' m' : ℕ} (b : B) (p : Fin (l b+1))
  (ht : 0< t) (C : GramZeroDefectSlice t) (X : Word τ k next d m l)
  (Y : SameRawNumericLabels τ k (growLength l b t) next
    (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) d' m')
  (hf : LeadingStartLowerBound τ k next X b (p.val+1))

include ht hf in
 theorem native_graft_removed_retained_iff (e : Fin (l b)) :
    Removed τ k next (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) Y
      (literalGramSlot τ k (growLength l b t) b (retainedEdge (t:=t) l b p b e) 0) ↔
        Removed τ k next X.1 X.2 (literalGramSlot τ k l b e 0):=by
  rw [removed_literal_iff,removed_literal_iff]
  constructor
  · rintro ⟨I,hc,hs,hz⟩
    have hI:= (rawInsert_maximal_leading_iff τ k next b p ht C X Y hf I.val hc).mp I.property
    rcases hI with he|⟨az,hpI,hM,he⟩
    · rw [he] at hs hz
      change p.val≤(retainedEdge (t:=t) l b p b e).val at hs
      change (retainedEdge (t:=t) l b p b e).val< p.val+t at hz
      change p.val≤(if b=b ∧ p.val≤ e.val then e.val+t else e.val) at hs
      change (if b=b ∧ p.val≤ e.val then e.val+t else e.val)< p.val+t at hz
      simp only [true_and] at hs hz
      split_ifs at hs hz <;> omega
    · refine ⟨⟨⟨b,az⟩,hM⟩,rfl,?_,?_⟩
      all_goals
        rw [←he] at hs hz
        change az.val.1.val+t≤(if b=b ∧ p.val≤ e.val then e.val+t else e.val) at hs
        change (if b=b ∧ p.val≤ e.val then e.val+t else e.val)< az.val.2.val+t at hz
        change p.val< az.val.1.val at hpI
        simp only [true_and] at hs hz
      · change az.val.1.val≤ e.val
        split_ifs at hs hz <;> omega
      · change e.val< az.val.2.val
        split_ifs at hs hz <;> omega
  · rintro ⟨I,hc,hs,hz⟩
    have hstart:=hf I.val hc I.property.1
    rcases I with ⟨⟨c,az⟩,hI⟩
    change c=b at hc
    subst c
    have hpI : p.val< az.val.1.val:=by
      change p.val+1≤ az.val.1.val at hstart
      omega
    have hmax : MaximalLeading τ k next
        (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) Y
          (afterGraftSite (t:=t) (⟨b,az⟩ : LinearSite l) p hpI.le):=
      (rawInsert_maximal_leading_iff τ k next b p ht C X Y hf _ rfl).mpr
        (Or.inr ⟨az,hpI,hI,rfl⟩)
    refine ⟨⟨_,hmax⟩,rfl,?_,?_⟩
    · change az.val.1.val+t≤(if b=b ∧ p.val≤ e.val then e.val+t else e.val)
      change az.val.1.val≤ e.val at hs
      change p.val< az.val.1.val at hpI
      simp only [true_and,show p.val≤ e.val from by omega,ite_true]
      omega
    · change (if b=b ∧ p.val≤ e.val then e.val+t else e.val)< az.val.2.val+t
      change az.val.1.val≤ e.val at hs
      change e.val< az.val.2.val at hz
      change p.val< az.val.1.val at hpI
      simp only [true_and,show p.val≤ e.val from by omega,ite_true]
      omega

include ht hf in
 omit [Fintype B] in
 theorem native_graft_removed_interval (e : Fin t) :
    Removed τ k next (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) Y
      (literalGramSlot τ k (growLength l b t) b (intervalEdge (t:=t) l b p e) 0):=by
  have hfree : NoLeadingAtGap τ k next X.1 X.2 b p:=by
    intro I hc hI hg
    have h:=hf I hc hI
    omega
  have hmax:=rawInsert_graftSite_maximal τ k next b p ht C X.1 X.2 Y hfree
  rw [removed_literal_iff]
  refine ⟨⟨graftSite l b p ht,hmax⟩,rfl,?_,?_⟩
  · change p.val≤ p.val+e.val
    omega
  · change p.val+e.val< p.val+t
    have h:=e.isLt
    omega

include ht hf in
 theorem native_graft_retained_mem_iff (e : Fin (l b)) :
    retainedEdge (t:=t) l b p b e∈forestRetainedEdges τ k next
      (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) Y b ↔
        e∈forestRetainedEdges τ k next X.1 X.2 b:=by
  simp only [forestRetainedEdges,forestRemovedEdges,Finset.mem_sdiff,Finset.mem_univ,
    Finset.mem_filter,true_and,native_graft_removed_retained_iff τ k next b p ht C X Y hf]

include ht hf in
 theorem native_graft_forestResidualLength :
    forestResidualLength τ k next (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) Y b=
      forestResidualLength τ k next X.1 X.2 b:=by
  unfold forestResidualLength
  symm
  apply Finset.card_bij (fun e _=>retainedEdge (t:=t) l b p b e)
  · intro e he
    exact (native_graft_retained_mem_iff τ k next b p ht C X Y hf e).mpr he
  · intro e he f hf' h
    apply Fin.ext
    have hv:=congrArg Fin.val h
    change (if b=b ∧ p.val≤ e.val then e.val+t else e.val)=
      (if b=b ∧ p.val≤ f.val then f.val+t else f.val) at hv
    simp only [true_and] at hv
    split_ifs at hv <;> omega
  · intro f hf'
    rcases gramEdge_old_or_interval (t:=t) l b p b f with ⟨e,he⟩|⟨h,e,he⟩
    · refine ⟨e,?_,he.symm⟩
      exact (native_graft_retained_mem_iff τ k next b p ht C X Y hf e).mp (he ▸ hf')
    · have hh : f=intervalEdge (t:=t) l b p e:=by exact he
      have hn : ¬Removed τ k next (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) X.1) Y
          (literalGramSlot τ k (growLength l b t) b f 0):=by
        simpa only [forestRetainedEdges,forestRemovedEdges,Finset.mem_sdiff,Finset.mem_univ,
          Finset.mem_filter,true_and] using hf'
      exact False.elim (hn (hh.symm ▸ native_graft_removed_interval τ k next b p ht C X Y hf e))
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
