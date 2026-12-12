import graph.vertical.root.pair.backbone.slot_chart

/-! The original source survives every literal wrap with its row shifted
by r+1 and its circle shifted by 2r+2. Every positive slot on an original
row is in this exact column image; zero-degree off-image colors have no
Gaussian slots. No shape or numerical-label premise is used. -/
namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit
open RootedStemPayload VerticalRootPairGramWick

private theorem stem_old_row_edge_shift (σ : FramedShape) (n q c : ℕ)
    (hq : q<σ.squares) (hc : c<σ.interior+2) :
    (FramedShape.stem n σ).edge (n+q) (2*n+c)=σ.edge q c := by
  induction n with
  | zero=>simp only [FramedShape.stem,Nat.zero_add,Nat.mul_zero]
  | succ n ih=>
    have hrow : n+q<(FramedShape.stem n σ).squares:=by
      rw [FramedShape.stem_squares]
      omega
    have hcol : 2*n+c<(FramedShape.stem n σ).interior+2:=by
      rw [stem_circle_count]
      omega
    have hr : n+1+q-1=n+q:=by omega
    have hcc : 2*(n+1)+c-2=2*n+c:=by omega
    change (if n+1+q=0 then if 2*(n+1)+c<4 then 1 else 0 else
      if 2≤2*(n+1)+c then (FramedShape.stem n σ).value (n+1+q-1) (2*(n+1)+c-2)
      else 0)=σ.edge q c
    rw [ite_eq_right (by omega),ite_eq_left (by omega),hr,hcc,FramedShape.value,ite_eq_left ⟨hrow,hcol⟩]
    exact ih

private theorem stem_old_row_positive_column (σ : FramedShape) (n q c : ℕ)
    (hq : q<σ.squares) (hc : c<(FramedShape.stem n σ).interior+2)
    (hp : 0<(FramedShape.stem n σ).edge (n+q) c) : 2*n≤ c := by
  induction n generalizing c with
  | zero=>omega
  | succ n ih=>
    change 0<(if n+1+q=0 then if c<4 then 1 else 0 else
      if 2≤ c then (FramedShape.stem n σ).value (n+1+q-1) (c-2) else 0) at hp
    rw [ite_eq_right (by omega)] at hp
    have hc2 : 2≤ c:=by
      by_contra hn
      rw [ite_eq_right hn] at hp
      omega
    rw [ite_eq_left hc2] at hp
    have hrow : n+q<(FramedShape.stem n σ).squares:=by
      rw [FramedShape.stem_squares]
      omega
    have hcol : c-2<(FramedShape.stem n σ).interior+2:=by
      change c<(FramedShape.stem n σ).interior+2+2 at hc
      omega
    have hr : n+1+q-1=n+q:=by omega
    rw [hr,FramedShape.value,ite_eq_left ⟨hrow,hcol⟩] at hp
    have h:=ih (c-2) hcol hp
    omega

def stemOriginalSourceColumn (σ : FramedShape) (r : ℕ) :
    Fin (σ.interior+2)↪Fin ((FramedShape.stem r σ.wrap).interior+2) where
  toFun c:=⟨2*r+2+c.val,by
    have h:=stem_circle_count r σ.wrap
    change (FramedShape.stem r σ.wrap).interior+2=2*r+(σ.interior+2)+2 at h
    have hc:=c.isLt
    omega⟩
  inj' := by
    intro c c' he
    have h:=congrArg Fin.val he
    apply Fin.ext
    change 2*r+2+c.val=2*r+2+c'.val at h
    omega

@[simp] theorem stemOriginalSourceColumn_val (σ : FramedShape) (r : ℕ) (c : Fin (σ.interior+2)) :
    (stemOriginalSourceColumn σ r c).val=2*r+2+c.val:=rfl

theorem stemOriginalSource_edge (σ : FramedShape) (r : ℕ)
    (q : Fin σ.squares) (c : Fin (σ.interior+2)) :
    (FramedShape.stem r σ.wrap).edge (stemOriginalSourceRow σ r q)
      (stemOriginalSourceColumn σ r c)=σ.edge q c := by
  change (FramedShape.stem r σ.wrap).edge (r+1+q.val) (2*r+2+c.val)=σ.edge q.val c.val
  rw [stem_wrap_eq_succ]
  have h:=stem_old_row_edge_shift σ (r+1) q.val c.val q.isLt c.isLt
  have hc : 2*(r+1)+c.val=2*r+2+c.val:=by omega
  simpa only [hc] using h

theorem stemOriginalSourceColumn_covers_positive (σ : FramedShape) (r : ℕ)
    (q : Fin σ.squares) (c : Fin ((FramedShape.stem r σ.wrap).interior+2))
    (hp : 0<(FramedShape.stem r σ.wrap).edge (stemOriginalSourceRow σ r q) c) :
    ∃c₀ : Fin (σ.interior+2),stemOriginalSourceColumn σ r c₀=c := by
  have hc : c.val<(FramedShape.stem (r+1) σ).interior+2:=by
    rw [←stem_wrap_eq_succ]
    exact c.isLt
  have hp' : 0<(FramedShape.stem (r+1) σ).edge (r+1+q.val) c.val:=by
    rw [←stem_wrap_eq_succ]
    exact hp
  have hmin:=stem_old_row_positive_column σ (r+1) q.val c.val q.isLt hc hp'
  have hsize:=stem_circle_count (r+1) σ
  let c₀ : Fin (σ.interior+2):=⟨c.val-(2*r+2),by omega⟩
  refine ⟨c₀,?_⟩
  apply Fin.ext
  change 2*r+2+(c.val-(2*r+2))=c.val
  omega

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit
