import graph.offdiag.gram.pure.source_prefix
import graph.offdiag.gram.source.gap_successor

/-!
# Source prefix

This module collects the following parts, each in its own section:

- `source_prefix`: Sorted original source prefixes with arbitrary enriched attachments
- `source_prefix_gap`: The true highest active source gap of an actual prefix family
-/

/-! ## `source_prefix` -/

section

/-! # Sorted original source prefixes with arbitrary enriched attachments

The count is the cardinality of the actual original source set. No bare
cycle, even cardinality, empty attachment set or chosen normalization
history is required. Exact original gap erasure determines the child
source count, root and sorted prefix directly from its source image.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GramRootedCoreSourceSlice {k : ℕ} (q : ℕ) (A : GramMinimalConfiguration k) : Prop :=
  (gramIntrinsicCoreSourcePorts A.1).card=q ∧ ∃r : Fin k,r.val=0 ∧ r∈gramIntrinsicCoreSourcePorts A.1

 theorem gramRootedCoreSourceSlice_count_pos {q k : ℕ} (A : GramMinimalConfiguration k)
    (hP : GramRootedCoreSourceSlice q A) : 0 < q := by
  obtain ⟨r,_,hr⟩:=hP.2
  have hp:=Finset.card_pos.mpr ⟨r,hr⟩
  rwa [hP.1] at hp

 noncomputable def gramCoreSourceOrderEmbedding {q k : ℕ} (A : GramMinimalConfiguration k)
    (hP : GramRootedCoreSourceSlice q A) : Fin q ↪o Fin k :=
  (gramIntrinsicCoreSourcePorts A.1).orderEmbOfFin hP.1

 theorem gramCoreSourceOrderEmbedding_mem {q k : ℕ} (A : GramMinimalConfiguration k)
    (hP : GramRootedCoreSourceSlice q A) (j : Fin q) :
    gramCoreSourceOrderEmbedding A hP j∈gramIntrinsicCoreSourcePorts A.1 :=
  Finset.orderEmbOfFin_mem _ _ _

 theorem gramCoreSourceOrderEmbedding_image {q k : ℕ} (A : GramMinimalConfiguration k)
    (hP : GramRootedCoreSourceSlice q A) :
    Finset.univ.image (gramCoreSourceOrderEmbedding A hP)=gramIntrinsicCoreSourcePorts A.1 :=
  Finset.image_orderEmbOfFin_univ _ _

 theorem gramCoreSourceOrderEmbedding_root {q k : ℕ} (A : GramMinimalConfiguration k)
    (hP : GramRootedCoreSourceSlice q A) (hq : 0 < q) :
    (gramCoreSourceOrderEmbedding A hP ⟨0,hq⟩).val=0 := by
  obtain ⟨r,hr0,hr⟩:=hP.2
  have he:=Finset.orderEmbOfFin_zero hP.1 hq
  have hle:=Finset.min'_le (gramIntrinsicCoreSourcePorts A.1) r hr
  change (gramCoreSourceOrderEmbedding A hP ⟨0,hq⟩)=_ at he
  have hv:=Fin.le_def.mp (he.trans_le hle)
  omega

 def GramCoreSourcePrefix (q r n : ℕ) (A : GramMinimalConfiguration (q+n)) : Prop :=
  ∃hP : GramRootedCoreSourceSlice q A,
    ∀j : Fin q,r≤ j.val → (gramCoreSourceOrderEmbedding A hP j).val=j.val+n

 theorem gramCoreSourcePrefix_full (q n : ℕ) (A : GramMinimalConfiguration (q+n)) :
    GramCoreSourcePrefix q q n A ↔ GramRootedCoreSourceSlice q A := by
  constructor
  · rintro ⟨hP,_⟩;exact hP
  · intro hP
    refine ⟨hP,?_⟩
    intro j hj
    have hlt:=j.isLt
    omega

 theorem gramCoreSourcePrefix_zero_length {q n : ℕ}
    (A : GramMinimalConfiguration (q+n)) (hA : GramCoreSourcePrefix q 0 n A) : n=0 := by
  obtain ⟨hP,hs⟩:=hA
  have hq:=gramRootedCoreSourceSlice_count_pos A hP
  have hr:=gramCoreSourceOrderEmbedding_root A hP hq
  have hv:=hs ⟨0,hq⟩ (Nat.zero_le 0)
  change (gramCoreSourceOrderEmbedding A hP ⟨0,hq⟩).val=0+n at hv
  omega

 theorem gramCoreSourcePrefix_head_bounds {q r n : ℕ}
    (A : GramMinimalConfiguration (q+n)) (hP : GramRootedCoreSourceSlice q A)
    (hs : ∀j : Fin q,r+1≤ j.val → (gramCoreSourceOrderEmbedding A hP j).val=j.val+n)
    (hr : r < q) :
    r≤(gramCoreSourceOrderEmbedding A hP ⟨r,hr⟩).val ∧
      (gramCoreSourceOrderEmbedding A hP ⟨r,hr⟩).val≤ r+n := by
  constructor
  · exact gramFinOrderEmbedding_val_ge (gramCoreSourceOrderEmbedding A hP) ⟨r,hr⟩
  · by_cases hn : r+1 < q
    · have hnext:=hs ⟨r+1,hn⟩ le_rfl
      have hmono:=(gramCoreSourceOrderEmbedding A hP).strictMono
        (show (⟨r,hr⟩ : Fin q) < ⟨r+1,hn⟩ from Nat.lt_succ_self r)
      change (gramCoreSourceOrderEmbedding A hP ⟨r,hr⟩).val <
        (gramCoreSourceOrderEmbedding A hP ⟨r+1,hn⟩).val at hmono
      change (gramCoreSourceOrderEmbedding A hP ⟨r+1,hn⟩).val=(r+1)+n at hnext
      omega
    · have hb:=(gramCoreSourceOrderEmbedding A hP ⟨r,hr⟩).isLt
      omega

 theorem gramCoreSourcePrefix_zero_all_core {q : ℕ}
    (A : GramMinimalConfiguration q) (hA : GramCoreSourcePrefix q 0 0 A) :
    ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v := by
  obtain ⟨hP,hs⟩:=hA
  have he : (fun j=>gramCoreSourceOrderEmbedding A hP j)=id := by
    funext j
    apply Fin.ext
    change (gramCoreSourceOrderEmbedding A hP j).val=j.val
    simpa only [Nat.add_zero] using hs j (Nat.zero_le _)
  apply gramIntrinsicCoreSourcePorts_full_of_eq_univ A.1 A.2.val
  rw [←gramCoreSourceOrderEmbedding_image A hP]
  change Finset.univ.image (fun j=>gramCoreSourceOrderEmbedding A hP j)=Finset.univ
  rw [he,Finset.image_id]

 theorem gramRootedCoreSourceSlice_of_afterShift {q k l : ℕ}
    (A : GramMinimalConfiguration k) (hA : GramRootedCoreSourceSlice q A)
    (Q : GramMinimalConfiguration l) (a t : ℕ)
    (hs : gramIntrinsicCoreSourceValues A.1=(gramIntrinsicCoreSourceValues Q.1).image
      (gramSourceAfterShift a t)) : GramRootedCoreSourceSlice q Q := by
  have hcA : (gramIntrinsicCoreSourceValues A.1).card=q:=by
    rw [gramIntrinsicCoreSourceValues,Finset.card_image_of_injective _ Fin.val_injective,hA.1]
  have hcQ : (gramIntrinsicCoreSourceValues Q.1).card=q:=by
    rw [hs,Finset.card_image_of_injective _ (gramSourceAfterShift_strictMono a t).injective] at hcA
    exact hcA
  refine ⟨?_,?_⟩
  · rw [gramIntrinsicCoreSourceValues,Finset.card_image_of_injective _ Fin.val_injective] at hcQ
    exact hcQ
  · obtain ⟨r,hr0,hr⟩:=hA.2
    have hv : 0∈gramIntrinsicCoreSourceValues A.1:=Finset.mem_image.mpr ⟨r,hr,hr0⟩
    rw [hs] at hv
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hv
    have hy0 : y=0:=by
      dsimp [gramSourceAfterShift] at he
      split_ifs at he <;> omega
    obtain ⟨j,hj,hjv⟩:=Finset.mem_image.mp hy
    exact ⟨j,hjv.trans hy0,hj⟩

 theorem gramCoreSourceOrderEmbedding_afterShift {q k l : ℕ}
    (A : GramMinimalConfiguration k) (hA : GramRootedCoreSourceSlice q A)
    (Q : GramMinimalConfiguration l) (hQ : GramRootedCoreSourceSlice q Q)
    (a t : ℕ) (hs : gramIntrinsicCoreSourceValues A.1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a t))
    (j : Fin (q)) :
    (gramCoreSourceOrderEmbedding A hA j).val=
      gramSourceAfterShift a t (gramCoreSourceOrderEmbedding Q hQ j).val := by
  have hc : (gramIntrinsicCoreSourceValues A.1).card=q := by
    rw [gramIntrinsicCoreSourceValues,Finset.card_image_of_injective _ Fin.val_injective,hA.1]
  have hleft : (fun x : Fin (q)=>(gramCoreSourceOrderEmbedding A hA x).val)=
      (gramIntrinsicCoreSourceValues A.1).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc
    · intro x
      exact Finset.mem_image.mpr ⟨_,gramCoreSourceOrderEmbedding_mem A hA x,rfl⟩
    · exact Fin.val_strictMono.comp (gramCoreSourceOrderEmbedding A hA).strictMono
  have hright : (fun x : Fin (q)=>
      gramSourceAfterShift a t (gramCoreSourceOrderEmbedding Q hQ x).val)=
      (gramIntrinsicCoreSourceValues A.1).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc
    · intro x
      rw [hs]
      exact Finset.mem_image.mpr ⟨_,
        Finset.mem_image.mpr ⟨_,gramCoreSourceOrderEmbedding_mem Q hQ x,rfl⟩,rfl⟩
    · exact (gramSourceAfterShift_strictMono a t).comp
        (Fin.val_strictMono.comp (gramCoreSourceOrderEmbedding Q hQ).strictMono)
  exact congrFun (hleft.trans hright.symm) j

 theorem gramCoreSourcePrefix_of_gap_erasure {q r n t : ℕ}
    (A : GramMinimalConfiguration (q+n)) (hA : GramRootedCoreSourceSlice q A)
    (hsuffix : ∀j : Fin (q),r+1≤ j.val → (gramCoreSourceOrderEmbedding A hA j).val=j.val+n)
    (hr : r< q) (ht : t≤ n)
    (hhead : (gramCoreSourceOrderEmbedding A hA ⟨r,hr⟩).val+t=r+n)
    (Q : GramMinimalConfiguration (q+(n-t)))
    (hs : gramIntrinsicCoreSourceValues A.1=(gramIntrinsicCoreSourceValues Q.1).image
      (gramSourceAfterShift (gramCoreSourceOrderEmbedding A hA ⟨r,hr⟩).val t)) :
    GramCoreSourcePrefix q r (n-t) Q := by
  let a:=(gramCoreSourceOrderEmbedding A hA ⟨r,hr⟩).val
  have hP : GramRootedCoreSourceSlice q Q := gramRootedCoreSourceSlice_of_afterShift A hA Q a t hs
  have hmap (j : Fin (q)) := gramCoreSourceOrderEmbedding_afterShift A hA Q hP a t hs j
  refine ⟨hP,?_⟩
  intro j hj
  by_cases he : j.val=r
  · have hjr : j=⟨r,hr⟩:=Fin.ext he
    subst j
    have hm:=hmap ⟨r,hr⟩
    change a=gramSourceAfterShift a t (gramCoreSourceOrderEmbedding Q hP ⟨r,hr⟩).val at hm
    dsimp [gramSourceAfterShift] at hm
    split_ifs at hm <;> dsimp [a] at * <;> omega
  · have hlt : (⟨r,hr⟩ : Fin (q))< j := by change r< j.val;omega
    have hmono:=(gramCoreSourceOrderEmbedding A hA).strictMono hlt
    change a<(gramCoreSourceOrderEmbedding A hA j).val at hmono
    have hv:=hsuffix j (by omega)
    have hm:=hmap j
    rw [hv] at hm hmono
    dsimp [gramSourceAfterShift] at hm
    split_ifs at hm <;> omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_prefix_gap` -/

section

/-! # The true highest active source gap of an actual prefix family

The initial source and its full positive gap are read from the actual
sorted source vector. The suffix condition supplies the next source,
including the final return to root zero; sortedness excludes all interior
sources. These are the exact original hypotheses of the whole-gap parser.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramCoreSourcePrefix_head_gap {q r n : ℕ}
    (A : GramMinimalConfiguration (q+n)) (hA : GramRootedCoreSourceSlice q A)
    (hsuffix : ∀j : Fin (q),r+1≤ j.val → (gramCoreSourceOrderEmbedding A hA j).val=j.val+n)
    (hr : r< q) :
    let hk : 0< q+n := by omega
    let a:=gramCoreSourceOrderEmbedding A hA ⟨r,hr⟩
    let L:=r+n-a.val+1
    0< L ∧ a.val+L≤ q+n ∧
      a∈gramIntrinsicCoreSourcePorts A.1 ∧
      gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1 ∧
      (∀s : ℕ,0< s → s< L → gramChronologicalEdgeAt hk a s∉gramIntrinsicCoreSourcePorts A.1) ∧
      L-1≤ n ∧ a.val+(L-1)=r+n := by
  let hk : 0< q+n:=by omega
  let a:=gramCoreSourceOrderEmbedding A hA ⟨r,hr⟩
  let L:=r+n-a.val+1
  have hb:=gramCoreSourcePrefix_head_bounds A hA hsuffix hr
  change r≤ a.val ∧ a.val≤ r+n at hb
  have he : a.val+L=r+1+n := by dsimp [L];omega
  have hw : a.val+L≤ q+n := by omega
  have hLp : 0< L := by dsimp [L];omega
  refine ⟨hLp,hw,gramCoreSourceOrderEmbedding_mem A hA ⟨r,hr⟩,?_,?_,?_,?_⟩
  · by_cases hn : r+1< q
    · have hs:=hsuffix ⟨r+1,hn⟩ le_rfl
      have hi : gramChronologicalEdgeAt hk a L=gramCoreSourceOrderEmbedding A hA ⟨r+1,hn⟩ := by
        apply Fin.ext
        change (a.val+L)%(q+n)=(gramCoreSourceOrderEmbedding A hA ⟨r+1,hn⟩).val
        rw [he,Nat.mod_eq_of_lt (by omega : r+1+n< q+n)]
        exact hs.symm
      rw [hi]
      exact gramCoreSourceOrderEmbedding_mem A hA _
    · obtain ⟨z,hz0,hz⟩:=hA.2
      have hi : gramChronologicalEdgeAt hk a L=z := by
        apply Fin.ext
        change (a.val+L)%(q+n)=z.val
        have hlast : a.val+L=q+n := by omega
        rw [hlast,Nat.mod_self,hz0]
      rw [hi]
      exact hz
  · intro s hs0 hsL hx
    have hsmall : a.val+s< q+n := by omega
    have hv : (gramChronologicalEdgeAt hk a s).val=a.val+s := Nat.mod_eq_of_lt hsmall
    rw [←gramCoreSourceOrderEmbedding_image A hA] at hx
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hx
    have hjval:=congrArg Fin.val hj
    rw [hv] at hjval
    by_cases hjr : j.val≤ r
    · have hf:=(gramCoreSourceOrderEmbedding A hA).monotone
        (show j≤(⟨r,hr⟩ : Fin (q)) from hjr)
      change (gramCoreSourceOrderEmbedding A hA j).val≤ a.val at hf
      omega
    · have hs:=hsuffix j (by omega)
      omega
  · dsimp [L];omega
  · dsimp [L];omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
