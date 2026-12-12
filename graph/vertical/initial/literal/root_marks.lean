import graph.vertical.initial.minimal.rooted_quotient

/-! # Sparse literal root marks from the actual five collision sectors

A repeated sector stores one old row; an unmatched fresh sector stores one
actual outer/source circle collision; a matched sector stores its orientation.
At most two generators per original copy are retained. No deficit is supplied.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof FreshBoundaryPairContractions

abbrev LiteralMark (τ : FramedShape) :=
  Fin τ.squares ⊕ ((Fin 2 × Fin (τ.interior+2)) ⊕ Bool)

def matchedPort (τ : FramedShape) (rev : Bool) : Fin 2 → Fin (τ.interior+2) :=
  if rev then ![τ.toShape.right,τ.toShape.left] else ![τ.toShape.left,τ.toShape.right]

def ValidLiteralMark {d m : ℕ} (τ : FramedShape) (k : Fin 5) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) :
    LiteralMark τ → Prop
  | Sum.inl u => k=0 ∧ a=s u
  | Sum.inr (Sum.inl z) => k=4 ∧ ![i,j] z.1=c z.2
  | Sum.inr (Sum.inr rev) => k ≠ 0 ∧ k ≠ 4 ∧
      i=c (matchedPort τ rev 0) ∧ j=c (matchedPort τ rev 1)

/-- Every actually marked sector supplies a finite literal packet. No
root/source injectivity beyond the original source embeddings is added. -/
theorem exists_validLiteralMark {d m : ℕ} (τ : FramedShape) (k : Fin 5) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d)
    (hm : Marked τ k a s c i j) :
    ∃ z : LiteralMark τ,ValidLiteralMark τ k a s c i j z := by
  by_cases h0 : k=0
  · have hr : a∈Set.range s := by simpa only [Marked,h0,ite_true] using hm
    obtain ⟨u,hu⟩ := hr
    exact ⟨Sum.inl u,h0,hu.symm⟩
  · by_cases h4 : k=4
    · have hr : i∈Set.range c ∨ j∈Set.range c := by
        have hh : a∉Set.range s ∧ (i∈Set.range c ∨ j∈Set.range c) ∧
            ¬boundaryPairMatch τ c i j := by
          simpa only [Marked,h4,show (4 : Fin 5) ≠ 0 by decide,ite_false,ite_true] using hm
        exact hh.2.1
      rcases hr with ⟨u,hu⟩ | ⟨u,hu⟩
      · exact ⟨Sum.inr (Sum.inl (0,u)),h4,hu.symm⟩
      · exact ⟨Sum.inr (Sum.inl (1,u)),h4,hu.symm⟩
    · have hp : boundaryPairMatch τ c i j := by
        have hh : a∉Set.range s ∧ boundaryPairMatch τ c i j := by
          simpa only [Marked,h0,h4,ite_false] using hm
        exact hh.2
      rcases hp with hp | hp
      · exact ⟨Sum.inr (Sum.inr false),h0,h4,hp.1.symm,hp.2.symm⟩
      · exact ⟨Sum.inr (Sum.inr true),h0,h4,hp.2.symm,hp.1.symm⟩

def rowMarks {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) : LiteralMark (τ b) →
    Finset (RowOccurrence τ × RowOccurrence τ)
  | Sum.inl u => {(Sum.inr b,Sum.inl ⟨b,u⟩)}
  | Sum.inr _ => ∅

def circleMarks {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) : LiteralMark (τ b) →
    Finset (CircleOccurrence τ × CircleOccurrence τ)
  | Sum.inl _ => ∅
  | Sum.inr (Sum.inl z) => {(outerCircle τ b z.1,sourceCircle τ b z.2)}
  | Sum.inr (Sum.inr rev) =>
      {(outerCircle τ b 0,sourceCircle τ b (matchedPort (τ b) rev 0)),
       (outerCircle τ b 1,sourceCircle τ b (matchedPort (τ b) rev 1))}

theorem rowMarks_copy {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K)
    (z : LiteralMark (τ b)) (x : RowOccurrence τ × RowOccurrence τ) (hx : x∈rowMarks τ b z) :
    rowCopy τ x.1=rowCopy τ x.2 := by
  rcases z with u | z
  · have he : x=(Sum.inr b,Sum.inl ⟨b,u⟩) := Finset.mem_singleton.mp hx
    subst x
    rfl
  · simp [rowMarks] at hx

theorem circleMarks_copy {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K)
    (z : LiteralMark (τ b)) (x : CircleOccurrence τ × CircleOccurrence τ) (hx : x∈circleMarks τ b z) :
    x.1.1=x.2.1 := by
  rcases z with u | z
  · simp [circleMarks] at hx
  · rcases z with z | rev
    · have he := Finset.mem_singleton.mp hx
      subst x
      rfl
    · rcases Finset.mem_insert.mp hx with he | hx
      · subst x
        rfl
      · have he := Finset.mem_singleton.mp hx
        subst x
        rfl

noncomputable def literalMarks {K : ℕ} (τ : Fin K → FramedShape)
    (z : ∀ b,LiteralMark (τ b)) : CollisionMarks τ where
  square := Finset.univ.biUnion (fun b => rowMarks τ b (z b))
  circle := Finset.univ.biUnion (fun b => circleMarks τ b (z b))
  square_copy x hx := by
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hx
    exact rowMarks_copy τ b (z b) x hb
  circle_copy x hx := by
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hx
    exact circleMarks_copy τ b (z b) x hb

theorem literalMarks_card_le {K : ℕ} (τ : Fin K → FramedShape)
    (z : ∀ b,LiteralMark (τ b)) :
    (literalMarks τ z).square.card+(literalMarks τ z).circle.card ≤ 2*K := by
  have hlocal (b : Fin K) : (rowMarks τ b (z b)).card+(circleMarks τ b (z b)).card ≤ 2 := by
    generalize z b=w
    rcases w with u | z
    · simp [rowMarks,circleMarks]
    · rcases z with z | rev
      · simp [rowMarks,circleMarks]
      · simp only [rowMarks,Finset.card_empty,zero_add,circleMarks]
        change Finset.card {(outerCircle τ b 0,sourceCircle τ b (matchedPort (τ b) rev 0)),
          (outerCircle τ b 1,sourceCircle τ b (matchedPort (τ b) rev 1))} ≤ 2
        exact (Finset.card_insert_le _ {(outerCircle τ b 1,
          sourceCircle τ b (matchedPort (τ b) rev 1))}).trans (by simp)
  calc
    _ ≤ (∑ b : Fin K,(rowMarks τ b (z b)).card)+
        (∑ b : Fin K,(circleMarks τ b (z b)).card) :=
      add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ = ∑ b : Fin K,((rowMarks τ b (z b)).card+(circleMarks τ b (z b)).card) :=
      (Finset.sum_add_distrib).symm
    _ ≤ ∑ _b : Fin K,2 := Finset.sum_le_sum (fun b _ => hlocal b)
    _ = 2*K := by simp [Nat.mul_comm]

/-- These sparse packets are realized in the actual numerical kernels. -/
theorem literalMarks_realized {K d m : ℕ} (τ : Fin K → FramedShape) (k : Fin K → Fin 5)
    (a : Fin K → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (hij : ∀ b,i b ≠ j b) (ht : ∀ b,j b=i (nextIndex b))
    (z : ∀ b,LiteralMark (τ b)) (hz : ∀ b,ValidLiteralMark (τ b) (k b) (a b) (s b) (c b) (i b) (j b) (z b)) :
    (literalMarks τ z).Realized (actualPattern τ a s c i j hij ht) := by
  constructor
  · intro x hx
    obtain ⟨b,_,hx⟩ := Finset.mem_biUnion.mp hx
    have hv := hz b
    rcases hez : z b with u | z
    · simp only [hez,rowMarks,ValidLiteralMark] at hx hv
      have he := Finset.mem_singleton.mp hx
      subst x
      exact hv.2
    · simp [hez,rowMarks] at hx
  · intro x hx
    obtain ⟨b,_,hx⟩ := Finset.mem_biUnion.mp hx
    have hv := hz b
    rcases hez : z b with u | z
    · simp [hez,circleMarks] at hx
    · rcases hez' : z with z | rev
      · simp only [hez,hez',circleMarks,ValidLiteralMark] at hx hv
        have he := Finset.mem_singleton.mp hx
        subst x
        exact hv.2
      · simp only [hez,hez',circleMarks,ValidLiteralMark] at hx hv
        rcases Finset.mem_insert.mp hx with he | hx
        · subst x
          exact hv.2.2.1
        · have he := Finset.mem_singleton.mp hx
          subst x
          exact hv.2.2.2

/-- The finite literal packet alphabet is independent of the ambient label
pools and of an auxiliary inverse cutoff. -/
theorem literalMark_card (τ : FramedShape) :
    Nat.card (LiteralMark τ)=τ.squares+2*(τ.interior+2)+2 := by
  simp only [LiteralMark,Nat.card_sum,Nat.card_prod,Nat.card_fin,show Nat.card Bool=2 by simp only [Nat.card_eq_fintype_card,Fintype.card_bool]]
  omega

theorem literalMark_packets_card_le {K Dv : ℕ} (τ : Fin K → FramedShape)
    (hsize : ∀ b,(τ b).toShape.vertexCount ≤ Dv) :
    Nat.card (∀ b,LiteralMark (τ b)) ≤ (2*Dv+2)^K := by
  classical
  have hb (b : Fin K) : Nat.card (LiteralMark (τ b)) ≤ 2*Dv+2 := by
    rw [literalMark_card]
    have hs := hsize b
    change (τ b).squares+((τ b).interior+2) ≤ Dv at hs
    omega
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  calc
    _ ≤ ∏ _b : Fin K,(2*Dv+2) := by
      apply Finset.prod_le_prod (fun b _ => ?_)
      simpa only [Nat.card_eq_fintype_card] using hb b
    _ = _ := by simp

/-- Literal sector markers supply actual sparse realized generators, rather
than a presumed marked graph deficit. -/
theorem exists_sparse_actual_literal_marks {K d m : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (a : Fin K → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (hij : ∀ b,i b ≠ j b) (ht : ∀ b,j b=i (nextIndex b))
    (hm : ∀ b,Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b)) :
    ∃ z : (∀ b,LiteralMark (τ b)),
      (∀ b,ValidLiteralMark (τ b) (k b) (a b) (s b) (c b) (i b) (j b) (z b)) ∧
      (literalMarks τ z).Realized (actualPattern τ a s c i j hij ht) ∧
      (literalMarks τ z).square.card+(literalMarks τ z).circle.card ≤ 2*K := by
  classical
  choose z hz using (fun b => exists_validLiteralMark (τ b) (k b) (a b) (s b) (c b) (i b) (j b) (hm b))
  exact ⟨z,hz,literalMarks_realized τ k a s c i j hij ht z hz,literalMarks_card_le τ z⟩

end EllipsoidFitting.Graph.InitialRootedWick
