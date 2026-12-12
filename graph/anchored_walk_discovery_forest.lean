import graph.two.slot_circle_cycle_recovery
import graph.vertical.root.pair.generated.trace_mass

/-!
# Anchored walk discovery forest

This module collects the following parts, each in its own section:

- `cycle_walk_periodic_sequence`: The genuine periodic vertex sequence of a simple cycle
- `anchored_walk_discovery_forest`: A genuine discovery forest rooted at protected walk classes
-/

/-! ## `cycle_walk_periodic_sequence` -/

section

/-! # The genuine periodic vertex sequence of a simple cycle

The literal getVert sequence is repeated modulo its actual positive cycle
length. Its adjacency and nonbacktracking follow from IsCycle, including
wraparound. In a two-regular graph every sequence with the same first edge
agrees with it, and each return time is divisible by that cycle length.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {V : Type*} {G : SimpleGraph V} {u : V}

def cycleWalkSequence (w : G.Walk u u) (t : ℕ) : V :=
  w.getVert (t%w.length)

@[simp] theorem cycleWalkSequence_zero (w : G.Walk u u) : cycleWalkSequence w 0=u := by
  simp [cycleWalkSequence]

theorem cycleWalkSequence_eq_getVert (w : G.Walk u u) (t : ℕ) (ht : t< w.length) :
    cycleWalkSequence w t=w.getVert t := by
  rw [cycleWalkSequence,Nat.mod_eq_of_lt ht]

@[simp] theorem cycleWalkSequence_one (w : G.Walk u u) (hw : w.IsCycle) :
    cycleWalkSequence w 1=w.getVert 1 :=
  cycleWalkSequence_eq_getVert w 1 (by have hh:=hw.three_le_length;omega)

theorem cycleWalkSequence_periodic (w : G.Walk u u) :
    Function.Periodic (cycleWalkSequence w) w.length := by
  intro t
  simp only [cycleWalkSequence,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

/-- Adjacency at the wrap uses the genuine closing edge of the walk. -/
theorem cycleWalkSequence_adj (w : G.Walk u u) (hw : w.IsCycle) (t : ℕ) :
    G.Adj (cycleWalkSequence w t) (cycleWalkSequence w (t+1)) := by
  have hthree := hw.three_le_length
  have hpos : 0< w.length := by omega
  let r := t%w.length
  have hr : r< w.length := Nat.mod_lt t hpos
  have hm : (t+1)%w.length=(r+1)%w.length := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1< w.length)]
  change G.Adj (w.getVert r) (w.getVert ((t+1)%w.length))
  rw [hm]
  by_cases hrl : r+1< w.length
  · rw [Nat.mod_eq_of_lt hrl]
    exact w.adj_getVert_succ hr
  · have he : r+1=w.length := by omega
    rw [he,Nat.mod_self,w.getVert_zero]
    have hh := w.adj_getVert_succ hr
    rw [he,w.getVert_length] at hh
    exact hh

/-- Injectivity on the actual cycle rules out backtracking even across
the last/first boundary. No unwrapped endpoint is identified prematurely. -/
theorem cycleWalkSequence_nonbacktracking (w : G.Walk u u) (hw : w.IsCycle) (t : ℕ) :
    cycleWalkSequence w (t+2)≠cycleWalkSequence w t := by
  have hthree := hw.three_le_length
  have hpos : 0< w.length := by omega
  intro he
  change w.getVert ((t+2)%w.length)=w.getVert (t%w.length) at he
  have hi : (t+2)%w.length=t%w.length := hw.getVert_injOn'
    (by have hh:=Nat.mod_lt (t+2) hpos;change (t+2)%w.length≤ w.length-1;omega)
    (by have hh:=Nat.mod_lt t hpos;change t%w.length≤ w.length-1;omega) he
  let r := t%w.length
  have hr : r< w.length := Nat.mod_lt t hpos
  rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 2< w.length)] at hi
  change (r+2)%w.length=r at hi
  by_cases hrl : r+2< w.length
  · rw [Nat.mod_eq_of_lt hrl] at hi
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : w.length≤ r+2),
      Nat.mod_eq_of_lt (by omega : r+2-w.length< w.length)] at hi
    omega

theorem cycleWalkSequence_return_iff_dvd (w : G.Walk u u) (hw : w.IsCycle) (t : ℕ) :
    cycleWalkSequence w t=u ↔ w.length∣t := by
  have hpos : 0< w.length := by have hh:=hw.three_le_length;omega
  change w.getVert (t%w.length)=u ↔ _
  rw [hw.getVert_endpoint_iff (Nat.mod_lt t hpos).le]
  constructor
  · rintro (h|h)
    · exact Nat.dvd_of_mod_eq_zero h
    · have hh := Nat.mod_lt t hpos
      omega
  · intro h
    exact .inl (Nat.mod_eq_zero_of_dvd h)

/-- This is an equality of the actual original sequences, with the
orientation fixed solely by their first directed edge. -/
theorem twoRegular_sequence_eq_cycleWalkSequence (hcyc : G.IsCycles)
    (w : G.Walk u u) (hw : w.IsCycle) (f : ℕ→ V)
    (hf : ∀t,G.Adj (f t) (f (t+1))) (hfn : ∀t,f (t+2)≠f t)
    (h0 : f 0=u) (h1 : f 1=w.getVert 1) : ∀t,f t=cycleWalkSequence w t := by
  apply twoRegular_nonbacktracking_sequence_eq hcyc f (cycleWalkSequence w) hf
    (cycleWalkSequence_adj w hw) hfn (cycleWalkSequence_nonbacktracking w hw)
  · simpa only [cycleWalkSequence_zero] using h0
  · simpa only [cycleWalkSequence_one w hw] using h1

/-- A closed original sequence has length an integer multiple of the
actual covering simple cycle. No finiteness or cardinal claim is assumed. -/
theorem twoRegular_closed_sequence_cycle_length_dvd (hcyc : G.IsCycles)
    (w : G.Walk u u) (hw : w.IsCycle) (f : ℕ→ V)
    (hf : ∀t,G.Adj (f t) (f (t+1))) (hfn : ∀t,f (t+2)≠f t)
    (h0 : f 0=u) (h1 : f 1=w.getVert 1) (T : ℕ) (hT : f T=f 0) : w.length∣T := by
  have he := twoRegular_sequence_eq_cycleWalkSequence hcyc w hw f hf hfn h0 h1 T
  exact (cycleWalkSequence_return_iff_dvd w hw T).mp (he.symm.trans (hT.trans h0))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `anchored_walk_discovery_forest` -/

section

/-! # A genuine discovery forest rooted at protected walk classes

Every free class chooses its occurrence of least reversed walk depth.
The preceding position has strictly smaller rank. Chosen incoming edges
therefore form a forest with exactly one edge per free class, without
requiring any walk injectivity.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph

structure AnchoredWalkSystem (B R : Type*) where
  length : B→ℕ
  row : ∀b,Fin (length b+1)→ R
  roots : Set R
  anchor : ∀b,row b (Fin.last (length b))∈roots
  cover : ∀r,r∉roots→∃b q,row b q=r

namespace AnchoredWalkSystem
variable {B R : Type*} (S : AnchoredWalkSystem B R)

abbrev FreeRow:= {r : R // r∉S.roots}
abbrev Occurrence:=Σb : B,Fin (S.length b+1)
abbrev Edge:=Σb : B,Fin (S.length b)

 theorem exists_depth (r : R) (hr : r∉S.roots) :
    ∃n : ℕ,∃b q,S.row b q=r ∧ S.length b-q.val=n:=by
  obtain ⟨b,q,hq⟩:=S.cover r hr
  exact ⟨S.length b-q.val,b,q,hq,rfl⟩

noncomputable def rank (r : R) : ℕ:=
  if hr:r∈S.roots then 0 else Nat.find (S.exists_depth r hr)

 theorem rank_le_depth (b : B) (q : Fin (S.length b+1)) :
    S.rank (S.row b q)≤ S.length b-q.val:=by
  classical
  by_cases hr:S.row b q∈S.roots
  · simp only [rank,dite_eq_left hr]
    omega
  · simp only [rank,dite_eq_right hr]
    exact Nat.find_min' (S.exists_depth (S.row b q) hr) ⟨b,q,rfl,rfl⟩

 theorem rank_spec (r : S.FreeRow) :
    ∃x : S.Occurrence,S.row x.1 x.2=r.val ∧ S.length x.1-x.2.val=S.rank r.val:=by
  have h:=Nat.find_spec (S.exists_depth r.val r.property)
  obtain ⟨b,q,hq,hn⟩:=h
  exact ⟨⟨b,q⟩,hq,by simpa only [rank,dite_eq_right r.property] using hn⟩

noncomputable def firstOccurrence (r : S.FreeRow) : S.Occurrence:=Classical.choose (S.rank_spec r)

 theorem firstOccurrence_spec (r : S.FreeRow) :
    S.row (S.firstOccurrence r).1 (S.firstOccurrence r).2=r.val ∧
      S.length (S.firstOccurrence r).1-(S.firstOccurrence r).2.val=S.rank r.val:=
  Classical.choose_spec (S.rank_spec r)

 theorem firstOccurrence_lt_last (r : S.FreeRow) :
    (S.firstOccurrence r).2.val < S.length (S.firstOccurrence r).1:=by
  have hl:=(S.firstOccurrence r).2.isLt
  by_contra hn
  have he : (S.firstOccurrence r).2=Fin.last (S.length (S.firstOccurrence r).1):=
    Fin.ext (by simp only [Fin.val_last];omega)
  apply r.property
  rw [←(S.firstOccurrence_spec r).1,he]
  exact S.anchor _

noncomputable def incoming (r : S.FreeRow) : S.Edge:=
  ⟨(S.firstOccurrence r).1,⟨(S.firstOccurrence r).2.val,S.firstOccurrence_lt_last r⟩⟩

def target (e : S.Edge) : R:=S.row e.1 e.2.castSucc
def source (e : S.Edge) : R:=S.row e.1 e.2.succ

 theorem incoming_target (r : S.FreeRow) : S.target (S.incoming r)=r.val:=by
  exact (S.firstOccurrence_spec r).1

 theorem incoming_rank_lt (r : S.FreeRow) :
    S.rank (S.source (S.incoming r)) < S.rank (S.target (S.incoming r)):=by
  have hprev:=S.rank_le_depth (S.incoming r).1 (S.incoming r).2.succ
  have hfirst:=(S.firstOccurrence_spec r).2
  have hlt:=S.firstOccurrence_lt_last r
  rw [S.incoming_target]
  dsimp only [incoming,source,Fin.val_succ] at hprev ⊢
  omega

 theorem incoming_injective : Function.Injective S.incoming:=by
  intro r t h
  apply Subtype.ext
  have hh:=congrArg S.target h
  simpa only [incoming_target] using hh

noncomputable def discoveryEdges [Fintype B] [Fintype R] : Finset S.Edge:=by
  classical
  exact Finset.univ.image S.incoming

 theorem discoveryEdges_card [Fintype B] [Fintype R] :
    S.discoveryEdges.card=Nat.card S.FreeRow:=by
  classical
  rw [discoveryEdges,Finset.card_image_of_injective _ S.incoming_injective,Finset.card_univ,
    Nat.card_eq_fintype_card]

 theorem discovery_edge_rank_lt [Fintype B] [Fintype R] (e : S.Edge)
    (he : e∈S.discoveryEdges) : S.rank (S.source e) < S.rank (S.target e):=by
  classical
  obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp he
  exact S.incoming_rank_lt r

 theorem discovery_target_injective [Fintype B] [Fintype R]
    (e f : S.Edge) (he : e∈S.discoveryEdges) (hf : f∈S.discoveryEdges)
    (ht : S.target e=S.target f) : e=f:=by
  classical
  obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hf
  have hrt : r=t:=Subtype.ext (by simpa only [incoming_target] using ht)
  exact congrArg S.incoming hrt

end AnchoredWalkSystem
end EllipsoidFitting.Graph

end
