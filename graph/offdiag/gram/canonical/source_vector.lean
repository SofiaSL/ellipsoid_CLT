import graph.offdiag.gram.core.source_normalization_exists
import graph.offdiag.gram.core.source_root_slices
import graph.offdiag.gram.source.gap_successor
import Mathlib.Data.Finset.Sort

/-! # The actual source vector is independent of erasure history

A rooted cyclic source embedding becomes increasing after genuine domain
and target rotations. Its image therefore determines it by the unique
sorted finite enumeration. The canonical vector is defined directly from
the actual original source set, not from an arbitrary history decoder.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 def gramRootedChronologicalSourceEmbedding {n k : ℕ}
    (f : Fin n ↪ Fin k) (r : Fin n) : Fin n ↪ Fin k :=
  ((finCycle r).toEmbedding.trans f).trans (finCycle (f r)).symm.toEmbedding

 theorem gramRootedChronologicalSourceEmbedding_strictMono {n k : ℕ}
    (f : Fin n ↪ Fin k) (hf : GramCyclicOrderPreserving f) (r : Fin n) :
    StrictMono (gramRootedChronologicalSourceEmbedding f r) := by
  have hn : 0< n := r.pos
  let : NeZero n := NeZero.of_pos hn
  let g : Fin n ↪ Fin k := (finCycle r).toEmbedding.trans f
  let z : Fin n := ⟨0,hn⟩
  have hg : GramCyclicOrderPreserving g :=
    gramCyclicOrderPreserving_comp (finCycle r) f
      (gramFinCycle_preserves_cyclic_order r) hf
  have hg0 : g z=f r := by
    change f (finCycle r (0 : Fin n))=f r
    simp only [finCycle_apply,zero_add]
  have hm := gramOriginalSourceRootIndex_strictMono g hg hn
  intro a b hab
  have hh := hm hab
  change ((finCycle (g z)).symm (g a)).val<((finCycle (g z)).symm (g b)).val at hh
  rw [hg0] at hh
  exact hh

 theorem gramRootedChronologicalSourceEmbedding_image_univ {n k : ℕ}
    (f : Fin n ↪ Fin k) (r : Fin n) :
    Finset.univ.image (gramRootedChronologicalSourceEmbedding f r)=
      (Finset.univ.image f).image (finCycle (f r)).symm := by
  calc
    _=((Finset.univ.image (finCycle r)).image f).image (finCycle (f r)).symm := by
      rw [Finset.image_image,Finset.image_image]
      rfl
    _=_ := by rw [Finset.image_univ_equiv]

/-- Equality is stated at equal original chronological ranks even when
one initially uses two different finite domain cardinalities. -/
 theorem gramRootedChronologicalSourceEmbedding_unique {n m k : ℕ}
    (f : Fin n ↪ Fin k) (g : Fin m ↪ Fin k)
    (hf : GramCyclicOrderPreserving f) (hg : GramCyclicOrderPreserving g)
    (r : Fin n) (s : Fin m)
    (himage : Finset.univ.image f=Finset.univ.image g) (hroot : f r=g s) :
    n=m ∧ ∀(a : Fin n)(b : Fin m),a.val=b.val →
      gramRootedChronologicalSourceEmbedding f r a=
        gramRootedChronologicalSourceEmbedding g s b := by
  have hcard := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ f.injective,
    Finset.card_image_of_injective _ g.injective] at hcard
  simp only [Finset.card_univ,Fintype.card_fin] at hcard
  subst m
  refine ⟨rfl,?_⟩
  let F := gramRootedChronologicalSourceEmbedding f r
  let G := gramRootedChronologicalSourceEmbedding g s
  have hFG : Finset.univ.image F=Finset.univ.image G := by
    rw [gramRootedChronologicalSourceEmbedding_image_univ,
      gramRootedChronologicalSourceEmbedding_image_univ,himage,hroot]
  have hc : (Finset.univ.image F).card=n := by
    rw [Finset.card_image_of_injective _ F.injective]
    simp only [Finset.card_univ,Fintype.card_fin]
  have hF : (fun a => F a)=(Finset.univ.image F).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc (fun a => Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
      (gramRootedChronologicalSourceEmbedding_strictMono f hf r)
  have hG : (fun a => G a)=(Finset.univ.image F).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc (fun a => by
      rw [hFG]
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
        (gramRootedChronologicalSourceEmbedding_strictMono g hg s)
  intro a b hab
  have he : a=b := Fin.ext hab
  subst b
  exact congrFun (hF.trans hG.symm) a

noncomputable def gramCanonicalCyclicSourceEmbedding {k : ℕ}
    (S : Finset (Fin k)) (i : Fin k) : Fin S.card ↪ Fin k :=
  ((S.image (finCycle i).symm).orderEmbOfFin
    (Finset.card_image_of_injective _ (finCycle i).symm.injective)).toEmbedding.trans
      (finCycle i).toEmbedding

 theorem gramCanonicalCyclicSourceEmbedding_image_univ {k : ℕ}
    (S : Finset (Fin k)) (i : Fin k) :
    Finset.univ.image (gramCanonicalCyclicSourceEmbedding S i)=S := by
  classical
  let hc : (S.image (finCycle i).symm).card=S.card :=
    Finset.card_image_of_injective _ (finCycle i).symm.injective
  calc
    _=(Finset.univ.image ((S.image (finCycle i).symm).orderEmbOfFin hc)).image (finCycle i) := by
      rw [Finset.image_image]
      rfl
    _=(S.image (finCycle i).symm).image (finCycle i) := by
      rw [Finset.image_orderEmbOfFin_univ]
    _=S := by
      rw [Finset.image_image]
      have he : (fun x : Fin k => finCycle i ((finCycle i).symm x))=id := by
        funext x
        exact (finCycle i).apply_symm_apply x
      exact (congrArg (fun h : Fin k→ Fin k => S.image h) he).trans Finset.image_id

 theorem gramCanonicalCyclicSourceEmbedding_root {k : ℕ}
    (S : Finset (Fin k)) (i : Fin k) (hi : i∈S) :
    gramCanonicalCyclicSourceEmbedding S i
      ⟨0,Finset.card_pos.mpr ⟨i,hi⟩⟩=i := by
  classical
  let : NeZero k := NeZero.of_pos i.pos
  have hp : 0< S.card := Finset.card_pos.mpr ⟨i,hi⟩
  let T := S.image (finCycle i).symm
  let hc : T.card=S.card := Finset.card_image_of_injective _ (finCycle i).symm.injective
  have hzero : (0 : Fin k)∈T := by
    refine Finset.mem_image.mpr ⟨i,hi,?_⟩
    apply (finCycle i).injective
    simp only [Equiv.apply_symm_apply,finCycle_apply,zero_add]
  have he : T.orderEmbOfFin hc ⟨0,hp⟩=(0 : Fin k) := by
    rw [Finset.orderEmbOfFin_zero hc hp]
    exact le_antisymm (Finset.min'_le _ _ hzero) (Fin.zero_le _)
  change finCycle i (T.orderEmbOfFin hc ⟨0,hp⟩)=i
  rw [he]
  simp only [finCycle_apply,zero_add]

 theorem gramCanonicalCyclicSourceEmbedding_cyclic_order {k : ℕ}
    (S : Finset (Fin k)) (i : Fin k) :
    GramCyclicOrderPreserving (gramCanonicalCyclicSourceEmbedding S i) := by
  classical
  let hc : (S.image (finCycle i).symm).card=S.card :=
    Finset.card_image_of_injective _ (finCycle i).symm.injective
  exact gramCyclicOrderPreserving_comp
    ((S.image (finCycle i).symm).orderEmbOfFin hc) (finCycle i)
    (gramCyclicOrderPreserving_of_strictMono _
      ((S.image (finCycle i).symm).orderEmbOfFin hc).strictMono)
    (gramFinCycle_preserves_cyclic_order i)

 theorem gramCanonicalCyclicSourceEmbedding_strictMono_zero {k : ℕ} [NeZero k]
    (S : Finset (Fin k)) :
    StrictMono (gramCanonicalCyclicSourceEmbedding S (0 : Fin k)) := by
  classical
  let hc : (S.image (finCycle (0 : Fin k)).symm).card=S.card :=
    Finset.card_image_of_injective _ (finCycle (0 : Fin k)).symm.injective
  let E := (S.image (finCycle (0 : Fin k)).symm).orderEmbOfFin hc
  intro a b hab
  change finCycle (0 : Fin k) (E a)< finCycle (0 : Fin k) (E b)
  simpa only [finCycle_apply,add_zero] using E.strictMono hab

 theorem gramChronologicalSourceEmbedding_eq_canonical {n k : ℕ}
    (S : Finset (Fin k)) (f : Fin n ↪ Fin k) (hf : GramCyclicOrderPreserving f)
    (r : Fin n) (himage : Finset.univ.image f=S) :
    n=S.card ∧ ∀(a : Fin n)(b : Fin S.card),a.val=b.val →
      f (finCycle r a)=gramCanonicalCyclicSourceEmbedding S (f r) b := by
  have hrootmem : f r∈S := himage ▸ Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  have hp : 0< S.card := Finset.card_pos.mpr ⟨f r,hrootmem⟩
  let z : Fin S.card := ⟨0,hp⟩
  have hz := gramCanonicalCyclicSourceEmbedding_root S (f r) hrootmem
  have himage' : Finset.univ.image f=
      Finset.univ.image (gramCanonicalCyclicSourceEmbedding S (f r)) :=
    himage.trans (gramCanonicalCyclicSourceEmbedding_image_univ S (f r)).symm
  have hu := gramRootedChronologicalSourceEmbedding_unique f
    (gramCanonicalCyclicSourceEmbedding S (f r)) hf
    (gramCanonicalCyclicSourceEmbedding_cyclic_order S (f r)) r z himage' hz.symm
  refine ⟨hu.1,?_⟩
  intro a b hab
  have hh := hu.2 a b hab
  have hcycle : finCycle z b=b := by
    apply Fin.ext
    change (b.val+0)%S.card=b.val
    exact Nat.mod_eq_of_lt b.isLt
  change (finCycle (f r)).symm (f (finCycle r a))=
    (finCycle (gramCanonicalCyclicSourceEmbedding S (f r) z)).symm
      (gramCanonicalCyclicSourceEmbedding S (f r) (finCycle z b)) at hh
  rw [hz,hcycle] at hh
  exact (finCycle (f r)).symm.injective hh

noncomputable abbrev gramCanonicalCoreSourceEmbedding {k : ℕ}
    (p : GramWickPattern k) (i : Fin k) :=
  gramCanonicalCyclicSourceEmbedding (gramIntrinsicCoreSourcePorts p) i

/-- A genuine normalization witness's whole terminal source vector,
rotated at its actual outgoing root, equals the canonical actual vector.
No source-image property is inferred from a bare raw decoder equality. -/
 theorem gramNormalization_terminalSourceEmbedding_canonical {k : ℕ}
    (p : GramWickPattern k) (R : GramCoreSourceNormalizationCode k)
    (himage : gramIntrinsicCoreSourcePorts p=Finset.univ.image R.terminalSourceEmbedding)
    (r : Fin (R.baseEll+R.baseEll)) :
    R.baseEll+R.baseEll=(gramIntrinsicCoreSourcePorts p).card ∧
      ∀(a : Fin (R.baseEll+R.baseEll))(b : Fin (gramIntrinsicCoreSourcePorts p).card),
        a.val=b.val → R.terminalSourceEmbedding (finCycle r a)=
          gramCanonicalCoreSourceEmbedding p (R.terminalSourceEmbedding r) b :=
  gramChronologicalSourceEmbedding_eq_canonical (gramIntrinsicCoreSourcePorts p)
    R.terminalSourceEmbedding R.terminalSourceEmbedding_cyclic_order r himage.symm

end EllipsoidFitting.Graph.CompressedLiftGram
