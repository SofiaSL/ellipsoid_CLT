import graph.stationary.open_clean

/-! A literal interval containing both fresh edges compresses to the
old interval [start,stop-2). If the genuine gaps differ, that interval is
positive. This includes initial/terminal gaps and assumes no raw kernel. -/
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
open StationaryGramSource.LeadingInterval StationaryGramSource.OpenClean.Interval
namespace ContainingInterval
variable {n : ℕ} (L : Layout n) (I : Site (n+2))
  (h0 : ContainsEdge I (left L)) (h1 : ContainsEdge I (right L))
  (hgap : L.leftGap≠L.rightGap)

include h0 h1 hgap in
theorem compressed_positive : I.start< I.stop-2 := by
  have hleft:=(containsEdge_iff I (left L)).mp h0
  have hright:=(containsEdge_iff I (right L)).mp h1
  have hs : L.leftGap.val≤ L.rightGap.val:=L.ordered
  have hn : L.leftGap.val≠L.rightGap.val:=fun h=>hgap (Fin.ext h)
  change I.start≤ L.leftGap.val ∧ L.leftGap.val< I.stop at hleft
  change I.start≤ L.rightGap.val+1 ∧ L.rightGap.val+1< I.stop at hright
  omega

def compressedSite : Site n :=
  ⟨(),⟨(⟨I.start,by
    change I.start< n+1
    have h:=(containsEdge_iff I (left L)).mp h0
    have hb:=L.leftGap.isLt
    change I.start≤ L.leftGap.val ∧ _ at h
    omega⟩,⟨I.stop-2,by
    change I.stop-2< n+1
    have h:=I.2.val.2.isLt
    change I.stop< n+3 at h
    omega⟩),compressed_positive L I h0 h1 hgap⟩⟩

@[simp] theorem compressedSite_start : (compressedSite L I h0 h1 hgap).start=I.start := rfl
@[simp] theorem compressedSite_stop : (compressedSite L I h0 h1 hgap).stop=I.stop-2 := rfl

theorem compressedSite_length : (compressedSite L I h0 h1 hgap).length+2=I.length := by
  have hp:=compressed_positive L I h0 h1 hgap
  change (I.stop-2-I.start)+2=I.stop-I.start
  omega

include h0 h1 hgap in
theorem contains_old_iff (e : Fin n) :
    ContainsEdge I (old L e)↔ContainsEdge (compressedSite L I h0 h1 hgap) e := by
  have hleft:=(containsEdge_iff I (left L)).mp h0
  have hright:=(containsEdge_iff I (right L)).mp h1
  have hs : L.leftGap.val≤ L.rightGap.val:=L.ordered
  change I.start≤ L.leftGap.val ∧ L.leftGap.val< I.stop at hleft
  change I.start≤ L.rightGap.val+1 ∧ L.rightGap.val+1< I.stop at hright
  rw [containsEdge_iff,containsEdge_iff]
  change (I.start≤ oldValue L e.val ∧ oldValue L e.val< I.stop)↔
    (I.start≤ e.val ∧ e.val< I.stop-2)
  unfold oldValue
  split_ifs <;> omega

def localLayout : Layout (compressedSite L I h0 h1 hgap).length where
  leftGap:=⟨L.leftGap.val-I.start,by
    have hp:=compressed_positive L I h0 h1 hgap
    have hleft:=(containsEdge_iff I (left L)).mp h0
    have hright:=(containsEdge_iff I (right L)).mp h1
    have hs : L.leftGap.val≤ L.rightGap.val:=L.ordered
    change I.start≤ L.leftGap.val ∧ L.leftGap.val< I.stop at hleft
    change I.start≤ L.rightGap.val+1 ∧ L.rightGap.val+1< I.stop at hright
    change L.leftGap.val-I.start<(I.stop-2-I.start)+1
    omega⟩
  rightGap:=⟨L.rightGap.val-I.start,by
    have hp:=compressed_positive L I h0 h1 hgap
    have hleft:=(containsEdge_iff I (left L)).mp h0
    have hright:=(containsEdge_iff I (right L)).mp h1
    change I.start≤ L.leftGap.val ∧ L.leftGap.val< I.stop at hleft
    change I.start≤ L.rightGap.val+1 ∧ L.rightGap.val+1< I.stop at hright
    have hs : L.leftGap.val≤ L.rightGap.val:=L.ordered
    change L.rightGap.val-I.start<(I.stop-2-I.start)+1
    omega⟩
  ordered:=by change L.leftGap.val-I.start≤ L.rightGap.val-I.start;exact Nat.sub_le_sub_right L.ordered _

/-- Old local edge addresses commute with the actual global insertion. -/
theorem local_old_edge (e : Fin (compressedSite L I h0 h1 hgap).length) :
    StationaryGramSource.LeadingInterval.edge I (Fin.cast (compressedSite_length L I h0 h1 hgap)
      (old (localLayout L I h0 h1 hgap) e))=
        old L (StationaryGramSource.LeadingInterval.edge (compressedSite L I h0 h1 hgap) e) := by
  apply Fin.ext
  have hleft:=(containsEdge_iff I (left L)).mp h0
  have hs : I.start≤ L.leftGap.val:=hleft.1
  have hord : L.leftGap.val≤ L.rightGap.val:=L.ordered
  change I.start+oldValue (localLayout L I h0 h1 hgap) e.val=oldValue L (I.start+e.val)
  unfold oldValue
  change I.start+(if e.val< L.leftGap.val-I.start then e.val
    else if e.val< L.rightGap.val-I.start then e.val+1 else e.val+2)=
    if I.start+e.val< L.leftGap.val then I.start+e.val
    else if I.start+e.val< L.rightGap.val then I.start+e.val+1 else I.start+e.val+2
  split_ifs <;> omega

theorem local_left_edge :
    StationaryGramSource.LeadingInterval.edge I (Fin.cast (compressedSite_length L I h0 h1 hgap) (left (localLayout L I h0 h1 hgap)))=left L := by
  apply Fin.ext
  have hs:=(containsEdge_iff I (left L)).mp h0
  change I.start≤ L.leftGap.val ∧ L.leftGap.val< I.stop at hs
  change I.start+(L.leftGap.val-I.start)=L.leftGap.val
  omega

theorem local_right_edge :
    StationaryGramSource.LeadingInterval.edge I (Fin.cast (compressedSite_length L I h0 h1 hgap) (right (localLayout L I h0 h1 hgap)))=right L := by
  apply Fin.ext
  have hs:=(containsEdge_iff I (left L)).mp h0
  change I.start≤ L.leftGap.val ∧ L.leftGap.val< I.stop at hs
  have hord : L.leftGap.val≤ L.rightGap.val:=L.ordered
  change I.start+(L.rightGap.val-I.start+1)=L.rightGap.val+1
  omega

end ContainingInterval
end EllipsoidFitting.Graph.FiniteOpenDoubleGap
