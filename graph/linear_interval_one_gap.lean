import graph.rooted.open_stem_payload_mass
import graph.stationary.source_leading

/-!
# Linear interval one gap

This module collects the following parts, each in its own section:

- `literal_open_stem_runs`: Literal complete four-port runs inside an original stem
- `linear_interval_one_gap`: Exact positive linear intervals disjoint from one inserted edge. Only the actual finite chronology is used; local edge order is preserved.
-/

/-! ## `literal_open_stem_runs` -/

section

/-! # Literal complete four-port runs inside an original stem

A consecutive introduced-row run is an actual induced embedding of the
four-port open stem. Every positive incidence of each retained row is in
this run's literal circle image. This supplies the concrete source chart
needed before extracting a rooted clean-piece payload from actual mates.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.RootedStemPayload
open BipartiteShape

theorem stem_circle_count (r : ℕ) (σ : FramedShape) :
    (FramedShape.stem r σ).interior+2=2*r+σ.interior+2 := by
  induction r with
  | zero=>simp [FramedShape.stem]
  | succ r ih=>simp only [FramedShape.stem,FramedShape.wrap];omega

/-- Each introduced row has exactly four literal first-Hermite columns. -/
theorem stem_backbone_edge_eq (σ : FramedShape) (r a c : ℕ) (ha : a< r)
    (hc : c<(FramedShape.stem r σ).interior+2) :
    (FramedShape.stem r σ).edge a c=
      if 2*a≤ c ∧ c<2*a+4 then 1 else 0 := by
  induction r generalizing a c with
  | zero=>omega
  | succ r ih=>
    change (if a=0 then if c<4 then 1 else 0 else
      if 2≤ c then (FramedShape.stem r σ).value (a-1) (c-2) else 0)=_
    have hc' : c<(FramedShape.stem r σ).interior+4:=by
      simpa only [FramedShape.stem,FramedShape.wrap,Nat.add_assoc] using hc
    by_cases ha0 : a=0
    · subst a
      simp
    · rw [ite_eq_right ha0]
      by_cases hc2 : 2≤ c
      · have har : a-1< r:=by omega
        have hrow : a-1<(FramedShape.stem r σ).squares:=by
          rw [FramedShape.stem_squares]
          omega
        have hcol : c-2<(FramedShape.stem r σ).interior+2:=by omega
        rw [ite_eq_left hc2,FramedShape.value,ite_eq_left ⟨hrow,hcol⟩,ih (a-1) (c-2) har hcol]
        split_ifs <;> omega
      · rw [ite_eq_right hc2]
        split_ifs <;> omega

@[simp] theorem openStem_squares (n : ℕ) : (openStem n).squares=n := by
  simp [openStem,FramedShape.stem_squares,emptyFrame]

@[simp] theorem openStem_circles (n : ℕ) : (openStem n).interior+2=2*n+2 := by
  simpa only [openStem,emptyFrame,Nat.add_zero] using stem_circle_count n emptyFrame

/-- Actual row and circle addresses of a complete consecutive run. Its two
boundary pairs are kept as distinct incoming and outgoing ports. -/
def stemRunEmbedding (σ : FramedShape) (R offset n : ℕ) (hbudget : offset+n≤ R) :
    Embedding (openStem n).toShape (FramedShape.stem R σ).toShape where
  square:=⟨fun a=>⟨offset+a.val,by
    have ha : a.val< n:=by simpa only [FramedShape.toShape_squares,openStem_squares] using a.isLt
    change offset+a.val<(FramedShape.stem R σ).squares
    rw [FramedShape.stem_squares]
    omega⟩,by
    intro a b h
    apply Fin.ext
    have hh:=congrArg Fin.val h
    change offset+a.val=offset+b.val at hh
    omega⟩
  circle:=⟨fun c=>⟨2*offset+c.val,by
    have hc : c.val<2*n+2:=by simpa only [FramedShape.toShape_circles,openStem_circles] using c.isLt
    change 2*offset+c.val<(FramedShape.stem R σ).interior+2
    rw [stem_circle_count]
    omega⟩,by
    intro a b h
    apply Fin.ext
    have hh:=congrArg Fin.val h
    change 2*offset+a.val=2*offset+b.val at hh
    omega⟩
  edge:=by
    intro a c
    have ha : a.val< n:=by simpa only [FramedShape.toShape_squares,openStem_squares] using a.isLt
    have hc : c.val<2*n+2:=by simpa only [FramedShape.toShape_circles,openStem_circles] using c.isLt
    have htarget : 2*offset+c.val<(FramedShape.stem R σ).interior+2:=by
      rw [stem_circle_count]
      omega
    change (FramedShape.stem R σ).edge (offset+a.val) (2*offset+c.val)=
      (FramedShape.stem n emptyFrame).edge a.val c.val
    rw [stem_backbone_edge_eq σ R _ _ (by omega) htarget,
      stem_backbone_edge_eq emptyFrame n _ _ ha (by simpa only [stem_circle_count,emptyFrame,Nat.add_zero] using hc)]
    split_ifs <;> omega

@[simp] theorem stemRunEmbedding_square_val (σ : FramedShape) (R offset n : ℕ)
    (hbudget : offset+n≤ R) (a : Fin (openStem n).toShape.squares) :
    ((stemRunEmbedding σ R offset n hbudget).square a).val=offset+a.val := rfl

@[simp] theorem stemRunEmbedding_circle_val (σ : FramedShape) (R offset n : ℕ)
    (hbudget : offset+n≤ R) (c : Fin (openStem n).toShape.circles) :
    ((stemRunEmbedding σ R offset n hbudget).circle c).val=2*offset+c.val := rfl

/-- A run never drops any of its squares' original Gaussian factors. -/
theorem stemRunEmbedding_rowSurjective (σ : FramedShape) (R offset n : ℕ)
    (hbudget : offset+n≤ R) : (stemRunEmbedding σ R offset n hbudget).RowSurjective := by
  intro a c hpos
  have ha : a.val< n:=by simpa only [FramedShape.toShape_squares,openStem_squares] using a.isLt
  change (FramedShape.stem R σ).edge (offset+a.val) c.val≠0 at hpos
  rw [stem_backbone_edge_eq σ R _ _ (by omega) c.isLt] at hpos
  have hb : 2*(offset+a.val)≤ c.val ∧ c.val<2*(offset+a.val)+4 := by
    by_contra hn
    simp only [hn,ite_false] at hpos
    exact hpos rfl
  let j : Fin (openStem n).toShape.circles:=⟨c.val-2*offset,by
    change c.val-2*offset<(openStem n).interior+2
    rw [openStem_circles]
    omega⟩
  refine ⟨j,?_⟩
  apply Fin.ext
  change 2*offset+(c.val-2*offset)=c.val
  omega

end EllipsoidFitting.Graph.RootedStemPayload

end

/-! ## `linear_interval_one_gap` -/

section

/-! Exact positive linear intervals disjoint from one inserted edge.
Only the actual finite chronology is used; local edge order is preserved. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.LeadingInterval
variable {n : ℕ}

noncomputable def liftSiteAway (p : Fin (n+1)) (J : Site n)
    (h : J.stop≤ p.val ∨ p.val≤ J.start) : Site (n+1) :=
  if hb : J.stop≤ p.val then beforeGraftSite (t:=1) J p hb
    else afterGraftSite (t:=1) J p (h.resolve_left hb)

 theorem liftSiteAway_length (p : Fin (n+1)) (J : Site n)
    (h : J.stop≤ p.val ∨ p.val≤ J.start) : (liftSiteAway p J h).length=J.length := by
  unfold liftSiteAway
  split_ifs with hb
  · exact beforeGraftSite_length J p hb
  · exact afterGraftSite_length J p (h.resolve_left hb)

 theorem liftSiteAway_edge (p : Fin (n+1)) (J : Site n)
    (h : J.stop≤ p.val ∨ p.val≤ J.start) (i : Fin (liftSiteAway p J h).length) :
    edge (liftSiteAway p J h) i=p.succAbove (edge J (Fin.cast (liftSiteAway_length p J h) i)) := by
  apply Fin.ext
  have hi:=i.isLt
  have hs:=start_add_length J
  by_cases hb : J.stop≤ p.val
  · have hl : (liftSiteAway p J h).length=J.length:=liftSiteAway_length p J h
    have ha : (liftSiteAway p J h).start=J.start:=by simp only [liftSiteAway,dite_eq_left hb];rfl
    change (liftSiteAway p J h).start+i.val=
      (p.succAbove (edge J (Fin.cast (liftSiteAway_length p J h) i))).val
    rw [ha]
    have hij : i.val< J.length:=by simpa only [hl] using hi
    simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc,edge,Fin.val_cast]
    rw [ite_eq_left (by omega)]
    rfl
  · have hp:=h.resolve_left hb
    have ha : (liftSiteAway p J h).start=J.start+1:=by simp only [liftSiteAway,dite_eq_right hb];rfl
    change (liftSiteAway p J h).start+i.val=
      (p.succAbove (edge J (Fin.cast (liftSiteAway_length p J h) i))).val
    rw [ha]
    simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc,edge,Fin.val_cast]
    rw [ite_eq_right (by omega)]
    change J.start+1+i.val=J.start+i.val+1
    omega

noncomputable def lowerSiteBefore (p : Fin (n+1)) (J : Site (n+1)) (hb : J.stop≤ p.val) : Site n :=
  ⟨(),⟨(⟨J.start,by change J.start< n+1;have hp:=p.isLt;have hs:=J.2.property;change J.start< J.stop at hs;omega⟩,
    ⟨J.stop,by change J.stop< n+1;have hp:=p.isLt;omega⟩),J.2.property⟩⟩

noncomputable def lowerSiteAfter (p : Fin (n+1)) (J : Site (n+1)) (ha : p.val< J.start) : Site n :=
  ⟨(),⟨(⟨J.start-1,by change J.start-1< n+1;have h:=J.2.val.1.isLt;change J.start< n+2 at h;omega⟩,
    ⟨J.stop-1,by change J.stop-1< n+1;have h:=J.2.val.2.isLt;change J.stop< n+2 at h;omega⟩),by
      have hs:=J.2.property;change J.start< J.stop at hs
      change J.start-1< J.stop-1;omega⟩⟩

noncomputable def lowerSiteAway (p : Fin (n+1)) (J : Site (n+1))
    (h : ¬(J.start≤ p.val ∧ p.val< J.stop)) : Site n :=
  if hb : J.stop≤ p.val then lowerSiteBefore p J hb
    else lowerSiteAfter p J (by omega)

 theorem lowerSiteAway_length (p : Fin (n+1)) (J : Site (n+1))
    (h : ¬(J.start≤ p.val ∧ p.val< J.stop)) : (lowerSiteAway p J h).length=J.length := by
  by_cases hb : J.stop≤ p.val
  · simp only [lowerSiteAway,dite_eq_left hb]
    rfl
  · have ha : p.val< J.start:=by omega
    simp only [lowerSiteAway,dite_eq_right hb]
    change (J.stop-1)-(J.start-1)=J.stop-J.start
    omega

 theorem lowerSiteAway_edge (p : Fin (n+1)) (J : Site (n+1))
    (h : ¬(J.start≤ p.val ∧ p.val< J.stop)) (i : Fin J.length) :
    p.succAbove (edge (lowerSiteAway p J h) (Fin.cast (lowerSiteAway_length p J h).symm i))=edge J i := by
  apply Fin.ext
  have hi:=i.isLt
  have hs:=start_add_length J
  by_cases hb : J.stop≤ p.val
  · have ha : (lowerSiteAway p J h).start=J.start:=by simp only [lowerSiteAway,dite_eq_left hb];rfl
    change (p.succAbove (edge (lowerSiteAway p J h)
      (Fin.cast (lowerSiteAway_length p J h).symm i))).val=J.start+i.val
    simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc,edge,Fin.val_cast,ha]
    rw [ite_eq_left (by omega)]
    rfl
  · have hp : p.val< J.start:=by omega
    have ha : (lowerSiteAway p J h).start=J.start-1:=by simp only [lowerSiteAway,dite_eq_right hb];rfl
    change (p.succAbove (edge (lowerSiteAway p J h)
      (Fin.cast (lowerSiteAway_length p J h).symm i))).val=J.start+i.val
    simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc,edge,Fin.val_cast,ha]
    rw [ite_eq_right (by omega)]
    change J.start-1+i.val+1=J.start+i.val
    omega

 theorem exists_edge_iff (J : Site n) (e : Fin n) :
    (∃i : Fin J.length,edge J i=e)↔J.start≤ e.val ∧ e.val< J.stop := by
  constructor
  · rintro ⟨i,rfl⟩
    have hi:=i.isLt
    have hs:=start_add_length J
    change J.start≤ J.start+i.val ∧ J.start+i.val< J.stop
    omega
  · rintro ⟨h0,h1⟩
    have hs:=start_add_length J
    refine ⟨⟨e.val-J.start,by omega⟩,?_⟩
    apply Fin.ext
    change J.start+(e.val-J.start)=e.val
    omega

end EllipsoidFitting.Graph.StationaryGramSource.LeadingInterval

end
