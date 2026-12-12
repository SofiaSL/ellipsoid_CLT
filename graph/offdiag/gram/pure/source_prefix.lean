import graph.offdiag.gram.ordered.decoration_pure
import graph.offdiag.gram.canonical.source_vector
import graph.offdiag.gram.gap_array_source_values
import graph.offdiag.gram.source.gap_successor

/-!
# Source prefix

This module collects the following parts, each in its own section:

- `source_prefix`: An intrinsic suffix condition for the whole pure-cycle inverse
- `source_prefix_erasure`: Reverse transport of actual source ranks through complete gap erasure
- `source_prefix_gap`: The true highest active source gap of an actual prefix family
-/

/-! ## `source_prefix` -/

section

/-! # An intrinsic suffix condition for the whole pure-cycle inverse

The source vector is the sorted enumeration of the actual original
source set. An active prefix of r gaps leaves the higher source positions
consecutive at the end. The zero prefix forces zero decoration length;
the last active gap length is read directly from its true original source.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramFinOrderEmbedding_val_ge {q k : ℕ} (f : Fin q ↪o Fin k) (j : Fin q) :
    j.val≤(f j).val := by
  have H : ∀ v : ℕ,∀ hv : v< q,v≤(f ⟨v,hv⟩).val := by
    intro v
    induction v with
    | zero => intro hv;exact Nat.zero_le _
    | succ v ih =>
      intro hv
      have hp:=ih (by omega : v< q)
      have hs:=f.strictMono (show (⟨v,by omega⟩ : Fin q)<⟨v+1,hv⟩ from Nat.lt_succ_self v)
      change (f ⟨v,by omega⟩).val<(f ⟨v+1,hv⟩).val at hs
      omega
  exact H j.val j.isLt

 theorem gramPureRootedSourceSlice_halfLength_pos {ell k : ℕ}
    (A : GramMinimalConfiguration k) (hP : GramPureRootedSourceSlice ell A) : 0< ell := by
  obtain ⟨r,_,hr⟩:=hP.2
  have hp:=Finset.card_pos.mpr ⟨r,hr⟩
  rw [hP.1.2] at hp
  omega

 noncomputable def gramPureSourceOrderEmbedding {ell k : ℕ}
    (A : GramMinimalConfiguration k) (hP : GramPureRootedSourceSlice ell A) :
    Fin (2*ell) ↪o Fin k :=
  (gramIntrinsicCoreSourcePorts A.1).orderEmbOfFin hP.1.2

 theorem gramPureSourceOrderEmbedding_mem {ell k : ℕ}
    (A : GramMinimalConfiguration k) (hP : GramPureRootedSourceSlice ell A) (j : Fin (2*ell)) :
    gramPureSourceOrderEmbedding A hP j∈gramIntrinsicCoreSourcePorts A.1 :=
  Finset.orderEmbOfFin_mem _ _ _

 theorem gramPureSourceOrderEmbedding_image {ell k : ℕ}
    (A : GramMinimalConfiguration k) (hP : GramPureRootedSourceSlice ell A) :
    Finset.univ.image (gramPureSourceOrderEmbedding A hP)=gramIntrinsicCoreSourcePorts A.1 :=
  Finset.image_orderEmbOfFin_univ _ _

 theorem gramPureSourceOrderEmbedding_root {ell k : ℕ}
    (A : GramMinimalConfiguration k) (hP : GramPureRootedSourceSlice ell A)
    (hz : 0<2*ell) : (gramPureSourceOrderEmbedding A hP ⟨0,hz⟩).val=0 := by
  obtain ⟨r,hr0,hr⟩:=hP.2
  have he:=Finset.orderEmbOfFin_zero hP.1.2 hz
  have hle:=Finset.min'_le (gramIntrinsicCoreSourcePorts A.1) r hr
  change (gramPureSourceOrderEmbedding A hP ⟨0,hz⟩)=_ at he
  have hv:=Fin.le_def.mp (he.trans_le hle)
  omega

 def GramPureSourcePrefix (ell r n : ℕ) (A : GramMinimalConfiguration (2*ell+n)) : Prop :=
  ∃ hP : GramPureRootedSourceSlice ell A,
    ∀ j : Fin (2*ell),r≤ j.val → (gramPureSourceOrderEmbedding A hP j).val=j.val+n

 theorem gramPureSourcePrefix_full (ell n : ℕ) (A : GramMinimalConfiguration (2*ell+n)) :
    GramPureSourcePrefix ell (2*ell) n A ↔ GramPureRootedSourceSlice ell A := by
  constructor
  · rintro ⟨hP,_⟩;exact hP
  · intro hP
    refine ⟨hP,?_⟩
    intro j hj
    have hlt:=j.isLt
    omega

 theorem gramPureSourcePrefix_zero_length {ell n : ℕ}
    (A : GramMinimalConfiguration (2*ell+n)) (hA : GramPureSourcePrefix ell 0 n A) : n=0 := by
  obtain ⟨hP,hs⟩:=hA
  have hell:=gramPureRootedSourceSlice_halfLength_pos A hP
  have hz : 0<2*ell := by omega
  have hr:=gramPureSourceOrderEmbedding_root A hP hz
  have hv:=hs ⟨0,hz⟩ (Nat.zero_le 0)
  change (gramPureSourceOrderEmbedding A hP ⟨0,hz⟩).val=0+n at hv
  omega

 theorem gramPureSourcePrefix_head_bounds {ell r n : ℕ}
    (A : GramMinimalConfiguration (2*ell+n)) (hP : GramPureRootedSourceSlice ell A)
    (hs : ∀ j : Fin (2*ell),r+1≤ j.val → (gramPureSourceOrderEmbedding A hP j).val=j.val+n)
    (hr : r<2*ell) :
    r≤(gramPureSourceOrderEmbedding A hP ⟨r,hr⟩).val ∧
      (gramPureSourceOrderEmbedding A hP ⟨r,hr⟩).val≤ r+n := by
  constructor
  · exact gramFinOrderEmbedding_val_ge (gramPureSourceOrderEmbedding A hP) ⟨r,hr⟩
  · by_cases hn : r+1<2*ell
    · have hnext:=hs ⟨r+1,hn⟩ le_rfl
      have hmono:=(gramPureSourceOrderEmbedding A hP).strictMono
        (show (⟨r,hr⟩ : Fin (2*ell))<⟨r+1,hn⟩ from Nat.lt_succ_self r)
      change (gramPureSourceOrderEmbedding A hP ⟨r,hr⟩).val<
        (gramPureSourceOrderEmbedding A hP ⟨r+1,hn⟩).val at hmono
      change (gramPureSourceOrderEmbedding A hP ⟨r+1,hn⟩).val=(r+1)+n at hnext
      omega
    · have hb:=(gramPureSourceOrderEmbedding A hP ⟨r,hr⟩).isLt
      omega

 theorem gramIntrinsicCoreSourcePorts_full_of_eq_univ {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hS : gramIntrinsicCoreSourcePorts p=Finset.univ) :
    ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v := by
  have H (i : Fin k) := (mem_gramIntrinsicCoreSourcePorts p i).mp
    (hS.symm ▸ Finset.mem_univ i)
  intro v
  cases v with
  | inl S =>
    refine Quotient.inductionOn S ?_
    intro i
    exact (H i).1
  | inr B =>
    have hne : (gramIntrinsicDamagedBlockEdges p B).Nonempty := by
      cases B with
      | inl C => exact gramIntrinsicCleanBlockEdges_nonempty p C
      | inr e => exact Finset.singleton_nonempty e.val
    obtain ⟨e,he⟩:=hne
    have hB:=gramIntrinsicDamagedBlock_mem_unique p W e
      (gramIntrinsicDamagedBlockOfEdge p e) B (gramIntrinsicDamagedBlockOfEdge_mem p e) he
    exact hB ▸ (H e).2

 theorem gramPureSourcePrefix_zero_sources {ell : ℕ}
    (A : GramMinimalConfiguration (2*ell)) (hA : GramPureSourcePrefix ell 0 0 A) :
    gramIntrinsicCoreSourcePorts A.1=Finset.univ := by
  obtain ⟨hP,hs⟩:=hA
  have he : (fun j=>gramPureSourceOrderEmbedding A hP j)=id := by
    funext j
    apply Fin.ext
    change (gramPureSourceOrderEmbedding A hP j).val=j.val
    simpa only [Nat.add_zero] using hs j (Nat.zero_le _)
  rw [←gramPureSourceOrderEmbedding_image A hP]
  change Finset.univ.image (fun j=>gramPureSourceOrderEmbedding A hP j)=Finset.univ
  rw [he,Finset.image_id]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_prefix_erasure` -/

section

/-! # Reverse transport of actual source ranks through complete gap erasure

The hypotheses are the literal source-value identity produced by the
original gap erasure and its proved empty child attachment set. These
force the child's actual source count, original root, sorted source
vector, and consecutive suffix, with no chosen erasure history.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramPureRootedSourceSlice_of_afterShift {ell k l : ℕ}
    (A : GramMinimalConfiguration k) (hA : GramPureRootedSourceSlice ell A)
    (Q : GramMinimalConfiguration l) (hQ : gramIntrinsicCoreAttachments Q.1=∅)
    (a t : ℕ) (hs : gramIntrinsicCoreSourceValues A.1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a t)) :
    GramPureRootedSourceSlice ell Q := by
  have hcA : (gramIntrinsicCoreSourceValues A.1).card=2*ell := by
    rw [gramIntrinsicCoreSourceValues,Finset.card_image_of_injective _ Fin.val_injective,hA.1.2]
  have hcQ : (gramIntrinsicCoreSourceValues Q.1).card=2*ell := by
    rw [hs,Finset.card_image_of_injective _ (gramSourceAfterShift_strictMono a t).injective] at hcA
    exact hcA
  refine ⟨⟨hQ,?_⟩,?_⟩
  · rw [gramIntrinsicCoreSourceValues,Finset.card_image_of_injective _ Fin.val_injective] at hcQ
    exact hcQ
  · obtain ⟨r,hr0,hr⟩:=hA.2
    have hv : 0∈gramIntrinsicCoreSourceValues A.1 := Finset.mem_image.mpr ⟨r,hr,hr0⟩
    rw [hs] at hv
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hv
    have hy0 : y=0 := by
      dsimp [gramSourceAfterShift] at he
      split_ifs at he <;> omega
    obtain ⟨j,hj,hjv⟩:=Finset.mem_image.mp hy
    exact ⟨j,hjv.trans hy0,hj⟩

 theorem gramPureSourceOrderEmbedding_afterShift {ell k l : ℕ}
    (A : GramMinimalConfiguration k) (hA : GramPureRootedSourceSlice ell A)
    (Q : GramMinimalConfiguration l) (hQ : GramPureRootedSourceSlice ell Q)
    (a t : ℕ) (hs : gramIntrinsicCoreSourceValues A.1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a t))
    (j : Fin (2*ell)) :
    (gramPureSourceOrderEmbedding A hA j).val=
      gramSourceAfterShift a t (gramPureSourceOrderEmbedding Q hQ j).val := by
  have hc : (gramIntrinsicCoreSourceValues A.1).card=2*ell := by
    rw [gramIntrinsicCoreSourceValues,Finset.card_image_of_injective _ Fin.val_injective,hA.1.2]
  have hleft : (fun x : Fin (2*ell)=>(gramPureSourceOrderEmbedding A hA x).val)=
      (gramIntrinsicCoreSourceValues A.1).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc
    · intro x
      exact Finset.mem_image.mpr ⟨_,gramPureSourceOrderEmbedding_mem A hA x,rfl⟩
    · exact Fin.val_strictMono.comp (gramPureSourceOrderEmbedding A hA).strictMono
  have hright : (fun x : Fin (2*ell)=>
      gramSourceAfterShift a t (gramPureSourceOrderEmbedding Q hQ x).val)=
      (gramIntrinsicCoreSourceValues A.1).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc
    · intro x
      rw [hs]
      exact Finset.mem_image.mpr ⟨_,
        Finset.mem_image.mpr ⟨_,gramPureSourceOrderEmbedding_mem Q hQ x,rfl⟩,rfl⟩
    · exact (gramSourceAfterShift_strictMono a t).comp
        (Fin.val_strictMono.comp (gramPureSourceOrderEmbedding Q hQ).strictMono)
  exact congrFun (hleft.trans hright.symm) j

 theorem gramPureSourcePrefix_of_gap_erasure {ell r n t : ℕ}
    (A : GramMinimalConfiguration (2*ell+n)) (hA : GramPureRootedSourceSlice ell A)
    (hsuffix : ∀j : Fin (2*ell),r+1≤ j.val → (gramPureSourceOrderEmbedding A hA j).val=j.val+n)
    (hr : r<2*ell) (ht : t≤ n)
    (hhead : (gramPureSourceOrderEmbedding A hA ⟨r,hr⟩).val+t=r+n)
    (Q : GramMinimalConfiguration (2*ell+(n-t)))
    (hQ : gramIntrinsicCoreAttachments Q.1=∅)
    (hs : gramIntrinsicCoreSourceValues A.1=(gramIntrinsicCoreSourceValues Q.1).image
      (gramSourceAfterShift (gramPureSourceOrderEmbedding A hA ⟨r,hr⟩).val t)) :
    GramPureSourcePrefix ell r (n-t) Q := by
  let a:=(gramPureSourceOrderEmbedding A hA ⟨r,hr⟩).val
  have hP : GramPureRootedSourceSlice ell Q := gramPureRootedSourceSlice_of_afterShift A hA Q hQ a t hs
  have hmap (j : Fin (2*ell)) := gramPureSourceOrderEmbedding_afterShift A hA Q hP a t hs j
  refine ⟨hP,?_⟩
  intro j hj
  by_cases he : j.val=r
  · have hjr : j=⟨r,hr⟩:=Fin.ext he
    subst j
    have hm:=hmap ⟨r,hr⟩
    change a=gramSourceAfterShift a t (gramPureSourceOrderEmbedding Q hP ⟨r,hr⟩).val at hm
    dsimp [gramSourceAfterShift] at hm
    split_ifs at hm <;> dsimp [a] at * <;> omega
  · have hlt : (⟨r,hr⟩ : Fin (2*ell))< j := by change r< j.val;omega
    have hmono:=(gramPureSourceOrderEmbedding A hA).strictMono hlt
    change a<(gramPureSourceOrderEmbedding A hA j).val at hmono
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

 theorem gramPureSourcePrefix_head_gap {ell r n : ℕ}
    (A : GramMinimalConfiguration (2*ell+n)) (hA : GramPureRootedSourceSlice ell A)
    (hsuffix : ∀j : Fin (2*ell),r+1≤ j.val → (gramPureSourceOrderEmbedding A hA j).val=j.val+n)
    (hr : r<2*ell) :
    let hk : 0<2*ell+n := by omega
    let a:=gramPureSourceOrderEmbedding A hA ⟨r,hr⟩
    let L:=r+n-a.val+1
    0< L ∧ a.val+L≤2*ell+n ∧
      a∈gramIntrinsicCoreSourcePorts A.1 ∧
      gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1 ∧
      (∀s : ℕ,0< s → s< L → gramChronologicalEdgeAt hk a s∉gramIntrinsicCoreSourcePorts A.1) ∧
      L-1≤ n ∧ a.val+(L-1)=r+n := by
  let hk : 0<2*ell+n:=by omega
  let a:=gramPureSourceOrderEmbedding A hA ⟨r,hr⟩
  let L:=r+n-a.val+1
  have hb:=gramPureSourcePrefix_head_bounds A hA hsuffix hr
  change r≤ a.val ∧ a.val≤ r+n at hb
  have he : a.val+L=r+1+n := by dsimp [L];omega
  have hw : a.val+L≤2*ell+n := by omega
  have hLp : 0< L := by dsimp [L];omega
  refine ⟨hLp,hw,gramPureSourceOrderEmbedding_mem A hA ⟨r,hr⟩,?_,?_,?_,?_⟩
  · by_cases hn : r+1<2*ell
    · have hs:=hsuffix ⟨r+1,hn⟩ le_rfl
      have hi : gramChronologicalEdgeAt hk a L=gramPureSourceOrderEmbedding A hA ⟨r+1,hn⟩ := by
        apply Fin.ext
        change (a.val+L)%(2*ell+n)=(gramPureSourceOrderEmbedding A hA ⟨r+1,hn⟩).val
        rw [he,Nat.mod_eq_of_lt (by omega : r+1+n<2*ell+n)]
        exact hs.symm
      rw [hi]
      exact gramPureSourceOrderEmbedding_mem A hA _
    · obtain ⟨z,hz0,hz⟩:=hA.2
      have hi : gramChronologicalEdgeAt hk a L=z := by
        apply Fin.ext
        change (a.val+L)%(2*ell+n)=z.val
        have hlast : a.val+L=2*ell+n := by omega
        rw [hlast,Nat.mod_self,hz0]
      rw [hi]
      exact hz
  · intro s hs0 hsL hx
    have hsmall : a.val+s<2*ell+n := by omega
    have hv : (gramChronologicalEdgeAt hk a s).val=a.val+s := Nat.mod_eq_of_lt hsmall
    rw [←gramPureSourceOrderEmbedding_image A hA] at hx
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hx
    have hjval:=congrArg Fin.val hj
    rw [hv] at hjval
    by_cases hjr : j.val≤ r
    · have hf:=(gramPureSourceOrderEmbedding A hA).monotone
        (show j≤(⟨r,hr⟩ : Fin (2*ell)) from hjr)
      change (gramPureSourceOrderEmbedding A hA j).val≤ a.val at hf
      omega
    · have hs:=hsuffix j (by omega)
      omega
  · dsimp [L];omega
  · dsimp [L];omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
