import graph.offdiag.gram.decoration_retained_coverage
import graph.offdiag.gram.source.gap_inverse
import graph.offdiag.gram.pure.source_prefix

/-! # Actual pure configurations have a complete independent gap record

Induction removes the highest remaining literal source gap. The original
parser constructs its true independent record and actual proper child;
the sorted source identity proves the child's suffix condition. The
zero-prefix child is literally all core, hence a genuine bare cycle.
This proves original-family surjectivity of the ascending constructor;
its injectivity remains a separate geometric theorem.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramBareCycleBase (ell : ℕ) (B : GramBareCycleConfiguration ell) :
    GramMinimalConfiguration (2*ell) :=
  gramMinimalConfigurationLengthEquiv (by omega : ell+ell=2*ell) B.val

 theorem gramMinimalConfigurationLengthEquiv_full_core {k l : ℕ} (h : k=l)
    (A : GramMinimalConfiguration k)
    (hA : ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v) :
    ∀v : GramIntrinsicDamagedVertex (gramMinimalConfigurationLengthEquiv h A).1,
      GramIntrinsicBridgeCore (gramMinimalConfigurationLengthEquiv h A).1 v := by
  subst l;exact hA

 theorem gramMinimalConfigurationLengthEquiv_attachments_empty {k l : ℕ} (h : k=l)
    (A : GramMinimalConfiguration k) (hA : gramIntrinsicCoreAttachments A.1=∅) :
    gramIntrinsicCoreAttachments (gramMinimalConfigurationLengthEquiv h A).1=∅ := by
  subst l;exact hA

 theorem gramBareCycleBase_full_core (ell : ℕ) (B : GramBareCycleConfiguration ell) :
    ∀v : GramIntrinsicDamagedVertex (gramBareCycleBase ell B).1,
      GramIntrinsicBridgeCore (gramBareCycleBase ell B).1 v :=
  gramMinimalConfigurationLengthEquiv_full_core (by omega : ell+ell=2*ell) B.val B.property.1

 theorem gramBareCycleBase_sources (ell : ℕ) (B : GramBareCycleConfiguration ell) :
    gramIntrinsicCoreSourcePorts (gramBareCycleBase ell B).1=Finset.univ :=
  gramIntrinsicCoreSourcePorts_eq_univ _ (gramBareCycleBase_full_core ell B)

 theorem gramBareCycleBase_pure_root (ell : ℕ) (hell : 0< ell) (B : GramBareCycleConfiguration ell) :
    GramPureRootedSourceSlice ell (gramBareCycleBase ell B) := by
  constructor
  · constructor
    · exact gramMinimalConfigurationLengthEquiv_attachments_empty
        (by omega : ell+ell=2*ell) B.val B.property.2
    · rw [gramBareCycleBase_sources,Finset.card_univ,Fintype.card_fin]
  · refine ⟨⟨0,by omega⟩,rfl,?_⟩
    rw [gramBareCycleBase_sources]
    exact Finset.mem_univ _

 theorem gramBareCycleBase_injective (ell : ℕ) : Function.Injective (gramBareCycleBase ell) := by
  intro B R h
  apply Subtype.ext
  exact (gramMinimalConfigurationLengthEquiv (by omega : ell+ell=2*ell)).injective h

 theorem exists_gramAscendingGapArrayInsert (ell r n : ℕ) (hell : 0< ell)
    (hr : r≤2*ell) (A : GramMinimalConfiguration (2*ell+n))
    (hA : GramPureSourcePrefix ell r n A) :
    ∃ C : GramIndependentGapArray r n,∃ B : GramBareCycleConfiguration ell,
      gramAscendingGapArrayInsert r n (by omega) hr C (gramBareCycleBase ell B)=A := by
  induction r generalizing n with
  | zero =>
    have hn:=gramPureSourcePrefix_zero_length A hA
    subst n
    obtain ⟨hP,hs⟩:=hA
    have hSources:=gramPureSourcePrefix_zero_sources A ⟨hP,hs⟩
    have hFull:=gramIntrinsicCoreSourcePorts_full_of_eq_univ A.1 A.2.val hSources
    let hlen : 2*ell=ell+ell:=by omega
    let B : GramBareCycleConfiguration ell:=
      ⟨gramMinimalConfigurationLengthEquiv hlen A,
        gramMinimalConfigurationLengthEquiv_full_core hlen A hFull,
        gramMinimalConfigurationLengthEquiv_attachments_empty hlen A hP.1.1⟩
    refine ⟨(),B,?_⟩
    change gramMinimalConfigurationLengthEquiv hlen.symm
      (gramMinimalConfigurationLengthEquiv hlen A)=A
    exact (gramMinimalConfigurationLengthEquiv hlen).symm_apply_apply A
  | succ r ih =>
    obtain ⟨hP,hsuffix⟩:=hA
    have hrl : r<2*ell:=by omega
    let hk : 0<2*ell+n:=by omega
    let a:=gramPureSourceOrderEmbedding A hP ⟨r,hrl⟩
    let L:=r+n-a.val+1
    have hgeom:=gramPureSourcePrefix_head_gap A hP hsuffix hrl
    change 0< L ∧ a.val+L≤2*ell+n ∧
      a∈gramIntrinsicCoreSourcePorts A.1 ∧
      gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1 ∧
      (∀s : ℕ,0< s → s< L → gramChronologicalEdgeAt hk a s∉gramIntrinsicCoreSourcePorts A.1) ∧
      L-1≤ n ∧ a.val+(L-1)=r+n at hgeom
    obtain ⟨hL,hwrap,ha,hend,havoid,ht,hhead⟩:=hgeom
    obtain ⟨q,hq,hlen,i,hi,C,Q,hQ,hrec,hS⟩:=exists_gramOriginalSourceGapInsert
      A hk hP.1.1 a L hL hwrap ha hend havoid
    let t:=L-1
    have hqeq : q=2*ell+(n-t):=by dsimp [t];omega
    let Q':=gramMinimalConfigurationLengthEquiv hqeq Q
    have hQ' : gramIntrinsicCoreAttachments (Q').1=∅:=
      gramMinimalConfigurationLengthEquiv_attachments_empty hqeq Q hQ
    have hS' : gramIntrinsicCoreSourceValues A.1=(gramIntrinsicCoreSourceValues (Q').1).image
        (gramSourceAfterShift a.val t) := by
      rw [gramMinimalConfigurationLengthEquiv_sourceValues]
      exact hS
    have hPrefix : GramPureSourcePrefix ell r (n-t) Q':=
      gramPureSourcePrefix_of_gap_erasure A hP hsuffix hrl ht hhead Q' hQ' hS'
    obtain ⟨T,B,hT⟩:=ih (n-t) (by omega) Q' hPrefix
    let G : GramIndependentGapArray (r+1) n:=⟨⟨t,by dsimp [t];omega⟩,C,T⟩
    refine ⟨G,B,?_⟩
    change gramMinimalConfigurationLengthEquiv
        (by dsimp [t];omega : (2*ell+(n-t))+t=2*ell+n)
        (gramOrderedGapInsert (by omega) ⟨r+(n-t),by omega⟩ t C
          (gramAscendingGapArrayInsert r (n-t) (by omega) (by omega) T (gramBareCycleBase ell B)))=A
    rw [hT]
    change gramMinimalConfigurationLengthEquiv
        (by dsimp [t];omega : (2*ell+(n-t))+t=2*ell+n)
        (gramOrderedGapInsert (by omega) ⟨r+(n-t),by omega⟩ t C
          (gramMinimalConfigurationLengthEquiv hqeq Q))=A
    rw [←gramOrderedGapInsert_parent_transport hq (by omega) hqeq i
      (⟨r+(n-t),by omega⟩ : Fin (2*ell+(n-t))) (by change i.val=r+(n-t);dsimp [t];omega) t C Q,
      gramMinimalConfigurationLengthEquiv_trans]
    exact hrec

end EllipsoidFitting.Graph.CompressedLiftGram
