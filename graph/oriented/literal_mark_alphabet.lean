import graph.walk_bridge_single_excursion

/-! # A universal literal mark decoder for a fixed source endpoint -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

def endpointSource {k : ℕ} (lo hi : Fin k) (flip : Bool) : Fin k :=
  if flip then hi else lo

def EndpointTarget {k : ℕ} (lo hi : Fin k) (flip : Bool) (t : Fin k) : Prop :=
  if flip then lo ≤ t ∧ t < hi else lo < t ∧ t ≤ hi

def EndpointCodeMatches {k B D : ℕ} {v : Fin k → ℕ}
    (lo hi : Fin k) (flip : Bool) (code : LiteralIntervalMarkCode B D)
    (z : (Σ t : Fin k,Fin (v t)) × (Σ t : Fin k,Fin (v t))) : Prop :=
  z.1.1=endpointSource lo hi flip ∧
    z.2.1.val=lo.val+code.2.1.val+(if flip then 0 else 1) ∧
    EndpointTarget lo hi flip z.2.1 ∧
    z.1.2.val=code.2.2.1.val ∧ z.2.2.val=code.2.2.2.val

private theorem endpoint_source_mem {k : ℕ} (lo hi : Fin k) (flip : Bool)
    (h : lo ≤ hi) : lo ≤ endpointSource lo hi flip ∧ endpointSource lo hi flip ≤ hi := by
  cases flip <;> simp only [endpointSource,Bool.false_eq_true,ite_false,ite_true] <;> exact ⟨by omega,by omega⟩

private theorem endpoint_target_mem {k : ℕ} {lo hi t : Fin k} {flip : Bool}
    (h : EndpointTarget lo hi flip t) : lo ≤ t ∧ t ≤ hi := by
  cases flip <;> simp only [EndpointTarget,Bool.false_eq_true,ite_false,ite_true] at h <;> exact ⟨by omega,by omega⟩

private theorem endpoint_source_ne_target {k : ℕ} {lo hi t : Fin k} {flip : Bool}
    (h : EndpointTarget lo hi flip t) : endpointSource lo hi flip ≠ t := by
  cases flip <;> simp only [EndpointTarget,endpointSource,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

/-- Every code decodes within its own copy, for every input tree word. -/
noncomputable def endpointCodeMarks {k B D : ℕ} {C : Type*} [Fintype C]
    (τ : Fin k → BipartiteShape) (copy : Fin k → C) (lo hi : C → Fin k)
    (flip : C → Bool) (hlo : ∀ c,lo c ≤ hi c)
    (hcopy : ∀ c t,lo c ≤ t → t ≤ hi c → copy t=c)
    (code : C → LiteralIntervalMarkCode B D) : WithinCopyCollisionMarks τ copy where
  square := Finset.univ.filter (fun z => ∃ c,(code c).1=false ∧ EndpointCodeMatches (lo c) (hi c) (flip c) (code c) z)
  circle := Finset.univ.filter (fun z => ∃ c,(code c).1=true ∧ EndpointCodeMatches (lo c) (hi c) (flip c) (code c) z)
  square_copy := by
    intro z hz
    obtain ⟨c,_,hs,_,ht,_,_⟩ := (Finset.mem_filter.mp hz).2
    have hsrc := endpoint_source_mem (lo c) (hi c) (flip c) (hlo c)
    have htgt := endpoint_target_mem ht
    exact (hcopy c z.1.1 (hs.symm ▸ hsrc.1) (hs.symm ▸ hsrc.2)).trans
      (hcopy c z.2.1 htgt.1 htgt.2).symm
  circle_copy := by
    intro z hz
    obtain ⟨c,_,hs,_,ht,_,_⟩ := (Finset.mem_filter.mp hz).2
    have hsrc := endpoint_source_mem (lo c) (hi c) (flip c) (hlo c)
    have htgt := endpoint_target_mem ht
    exact (hcopy c z.1.1 (hs.symm ▸ hsrc.1) (hs.symm ▸ hsrc.2)).trans
      (hcopy c z.2.1 htgt.1 htgt.2).symm
  square_blocks_ne := by
    intro z hz
    obtain ⟨c,_,hs,_,ht,_,_⟩ := (Finset.mem_filter.mp hz).2
    intro he
    exact endpoint_source_ne_target ht (hs.symm.trans he)
  circle_blocks_ne := by
    intro z hz
    obtain ⟨c,_,hs,_,ht,_,_⟩ := (Finset.mem_filter.mp hz).2
    intro he
    exact endpoint_source_ne_target ht (hs.symm.trans he)

noncomputable def encodeEndpointPair {k B D : ℕ} {v : Fin k → ℕ}
    (lo hi : Fin k) (flip kind : Bool)
    (z : (Σ t : Fin k,Fin (v t)) × (Σ t : Fin k,Fin (v t)))
    (hs : z.1.1=endpointSource lo hi flip) (ht : EndpointTarget lo hi flip z.2.1)
    (hwidth : hi.val ≤ lo.val+B) (ha : z.1.2.val < D) (hb : z.2.2.val < D) :
    LiteralIntervalMarkCode B D :=
  (kind,⟨z.2.1.val-lo.val-(if flip then 0 else 1),by
    cases flip <;> simp only [EndpointTarget,Bool.false_eq_true,ite_false,ite_true] at ht ⊢
    · have hlo : lo.val < z.2.1.val := ht.1
      have hhi : z.2.1.val ≤ hi.val := ht.2
      omega
    · have hlo : lo.val ≤ z.2.1.val := ht.1
      have hhi : z.2.1.val < hi.val := ht.2
      omega⟩,⟨z.1.2.val,ha⟩,⟨z.2.2.val,hb⟩)

private theorem endpoint_occurrence_eq {k : ℕ} {v : Fin k → ℕ}
    (a b : Σ t : Fin k,Fin (v t)) (hb : a.1=b.1) (hv : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i=j at hb
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hv)

theorem encodeEndpointPair_matches_iff {k B D : ℕ} {v : Fin k → ℕ}
    (lo hi : Fin k) (flip kind : Bool)
    (z : (Σ t : Fin k,Fin (v t)) × (Σ t : Fin k,Fin (v t)))
    (hs : z.1.1=endpointSource lo hi flip) (ht : EndpointTarget lo hi flip z.2.1)
    (hwidth : hi.val ≤ lo.val+B) (ha : z.1.2.val < D) (hb : z.2.2.val < D)
    (w : (Σ t : Fin k,Fin (v t)) × (Σ t : Fin k,Fin (v t))) :
    EndpointCodeMatches lo hi flip (encodeEndpointPair lo hi flip kind z hs ht hwidth ha hb) w ↔ w=z := by
  have hn : lo.val+(z.2.1.val-lo.val-(if flip then 0 else 1))+(if flip then 0 else 1)=z.2.1.val := by
    cases flip <;> simp only [EndpointTarget,Bool.false_eq_true,ite_false,ite_true] at ht ⊢
    · have h : lo.val < z.2.1.val := ht.1
      omega
    · have h : lo.val ≤ z.2.1.val := ht.1
      omega
  constructor
  · rintro ⟨hws,hwt,_,hwa,hwb⟩
    exact Prod.ext
      (endpoint_occurrence_eq w.1 z.1 (hws.trans hs.symm) hwa)
      (endpoint_occurrence_eq w.2 z.2 (Fin.ext (hwt.trans hn)) hwb)
  · rintro rfl
    exact ⟨hs,hn.symm,ht,rfl,rfl⟩

/-- Literal location only: either actual endpoint orientation is permitted. -/
def LiteralCollisionMark.EndpointLocated {k : ℕ} {τ : Fin k → BipartiteShape}
    (a : LiteralCollisionMark τ) (lo hi : Fin k) (flip : Bool) : Prop :=
  match a with
  | .inl z => z.1.1=endpointSource lo hi flip ∧ EndpointTarget lo hi flip z.2.1
  | .inr z => z.1.1=endpointSource lo hi flip ∧ EndpointTarget lo hi flip z.2.1

noncomputable def encodeEndpointLiteralMark {k B D : ℕ} {τ : Fin k → BipartiteShape}
    (lo hi : Fin k) (flip : Bool) (a : LiteralCollisionMark τ)
    (ha : a.EndpointLocated lo hi flip) (hwidth : hi.val ≤ lo.val+B)
    (hrow : ∀ t,(τ t).squares ≤ D) (hcircle : ∀ t,(τ t).circles ≤ D) : LiteralIntervalMarkCode B D := by
  cases a with
  | inl z =>
    exact encodeEndpointPair lo hi flip false z ha.1 ha.2 hwidth
      (lt_of_lt_of_le z.1.2.isLt (hrow _)) (lt_of_lt_of_le z.2.2.isLt (hrow _))
  | inr z =>
    exact encodeEndpointPair lo hi flip true z ha.1 ha.2 hwidth
      (lt_of_lt_of_le z.1.2.isLt (hcircle _)) (lt_of_lt_of_le z.2.2.isLt (hcircle _))

theorem encodeEndpointLiteralMark_square_iff {k B D : ℕ} {τ : Fin k → BipartiteShape}
    (lo hi : Fin k) (flip : Bool) (a : LiteralCollisionMark τ)
    (ha : a.EndpointLocated lo hi flip) (hwidth : hi.val ≤ lo.val+B)
    (hrow : ∀ t,(τ t).squares ≤ D) (hcircle : ∀ t,(τ t).circles ≤ D)
    (z : SquareOccurrence τ × SquareOccurrence τ) :
    (encodeEndpointLiteralMark lo hi flip a ha hwidth hrow hcircle).1=false ∧
      EndpointCodeMatches lo hi flip (encodeEndpointLiteralMark lo hi flip a ha hwidth hrow hcircle) z ↔ a=Sum.inl z := by
  cases a with
  | inl u =>
    change (false=false ∧ EndpointCodeMatches lo hi flip (encodeEndpointPair lo hi flip false u ha.1 ha.2 hwidth _ _) z) ↔ Sum.inl u=Sum.inl z
    rw [encodeEndpointPair_matches_iff]
    simp only [true_and,Sum.inl.injEq]
    exact eq_comm
  | inr u =>
    change (true=false ∧ _) ↔ Sum.inr u=Sum.inl z
    simp

theorem encodeEndpointLiteralMark_circle_iff {k B D : ℕ} {τ : Fin k → BipartiteShape}
    (lo hi : Fin k) (flip : Bool) (a : LiteralCollisionMark τ)
    (ha : a.EndpointLocated lo hi flip) (hwidth : hi.val ≤ lo.val+B)
    (hrow : ∀ t,(τ t).squares ≤ D) (hcircle : ∀ t,(τ t).circles ≤ D)
    (z : CircleOccurrence τ × CircleOccurrence τ) :
    (encodeEndpointLiteralMark lo hi flip a ha hwidth hrow hcircle).1=true ∧
      EndpointCodeMatches lo hi flip (encodeEndpointLiteralMark lo hi flip a ha hwidth hrow hcircle) z ↔ a=Sum.inr z := by
  cases a with
  | inl u =>
    change (false=true ∧ _) ↔ Sum.inl u=Sum.inr z
    simp
  | inr u =>
    change (true=true ∧ EndpointCodeMatches lo hi flip (encodeEndpointPair lo hi flip true u ha.1 ha.2 hwidth _ _) z) ↔ Sum.inr u=Sum.inr z
    rw [encodeEndpointPair_matches_iff]
    simp only [true_and,Sum.inr.injEq]
    exact eq_comm

/-- All chosen native endpoint pairs lie in one fixed finite mark family.
The right side is literal equality to the chosen pairs, independent of labels. -/
theorem exists_endpointCodeMarks_with_literal_membership {k B D : ℕ}
    {τ : Fin k → BipartiteShape} {C : Type*} [Fintype C]
    (copy : Fin k → C) (lo hi : C → Fin k) (flip : C → Bool)
    (hlo : ∀ c,lo c ≤ hi c) (hcopy : ∀ c t,lo c ≤ t → t ≤ hi c → copy t=c)
    (mark : C → LiteralCollisionMark τ) (hmark : ∀ c,(mark c).EndpointLocated (lo c) (hi c) (flip c))
    (hwidth : ∀ c,(hi c).val ≤ (lo c).val+B)
    (hrow : ∀ t,(τ t).squares ≤ D) (hcircle : ∀ t,(τ t).circles ≤ D) :
    ∃ code : C → LiteralIntervalMarkCode B D,
      (∀ z,z ∈ (endpointCodeMarks τ copy lo hi flip hlo hcopy code).square ↔ ∃ c,mark c=Sum.inl z) ∧
      (∀ z,z ∈ (endpointCodeMarks τ copy lo hi flip hlo hcopy code).circle ↔ ∃ c,mark c=Sum.inr z) := by
  let code : C → LiteralIntervalMarkCode B D := fun c =>
    encodeEndpointLiteralMark (lo c) (hi c) (flip c) (mark c) (hmark c) (hwidth c) hrow hcircle
  refine ⟨code,?_,?_⟩
  · intro z
    change (z ∈ Finset.univ.filter _) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact exists_congr (fun c => encodeEndpointLiteralMark_square_iff
      (lo c) (hi c) (flip c) (mark c) (hmark c) (hwidth c) hrow hcircle z)
  · intro z
    change (z ∈ Finset.univ.filter _) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact exists_congr (fun c => encodeEndpointLiteralMark_circle_iff
      (lo c) (hi c) (flip c) (mark c) (hmark c) (hwidth c) hrow hcircle z)

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick
