import graph.offdiag.schur.source.clean
import graph.offdiag.schur.stationary.source
import graph.offdiag.schur.singleton.admissible
import graph.offdiag.schur.terminal
import graph.stationary.source_maximal_forest_gap_arrays
import graph.offdiag.schur.singleton.profile

open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.BlockSupport
open InitialWrapHermite CompressedLiftGram
variable {F K : Type} [Fintype K]

private def factorBlock (φ : F  →  K) (b : K) (n : ℕ) : Factor F n  →  K
  | .inl f => φ f
  | .inr _ => b

def slotBlock (r : F  →  ℕ) (φ : F  →  K) (b : K) (n : ℕ)
    (z : GlobalSlots (degree r n)) : K := factorBlock φ b n z.1

/-- Literal old/fresh raw decomposition. This private helper is applied
below only to the concrete existing slot permutations and mate formulas. -/
private theorem isolatedCopies_closed_sum
    {A B C α β : Type} {ca : A  →  α} {cc : C  →  β}
    (P : Wick.Pairing ca) (Q : Wick.Pairing cc) (E : A⊕B ≃ C)
    (f : A  →  K) (g : C  →  K) (b : K)
    (hold : ∀z,Q.val (E (.inl z))=E (.inl (P.val z)))
    (hnew : ∀z,∃w,Q.val (E (.inr z))=E (.inr w))
    (hcold : ∀z,g (E (.inl z))=f z) (hcnew : ∀z,g (E (.inr z))=b) :
    Wick.isolatedCopies g Q=Wick.isolatedCopies f P := by
  have hi (k : K) : Wick.CopyIsolated g Q k  ↔  Wick.CopyIsolated f P k := by
    constructor
    · intro h z hz
      have hh := h (E (.inl z)) ((hcold z).trans hz)
      rwa [hold,hcold] at hh
    · intro h z hz
      obtain ⟨w,rfl⟩ := E.surjective z
      cases w with
      | inl w =>
        rw [hold,hcold]
        apply h w
        rwa [hcold] at hz
      | inr w =>
        obtain ⟨w',hw⟩ := hnew w
        rw [hw,hcnew]
        rwa [hcnew] at hz
  ext k
  simp only [Wick.isolatedCopies,Finset.mem_filter,Finset.mem_univ,true_and,hi]

section Leading
variable {n t : ℕ}

theorem rawInsert_isolatedCopies (r : F  →  ℕ) (φ : F  →  K) (b : K)
    (p : Fin (n+1)) (L : GramRawPairing t) (P : RawPairing r n) :
    Wick.isolatedCopies (slotBlock r φ b (n+t)) (rawInsert r p L P)=
      Wick.isolatedCopies (slotBlock r φ b n) P := by
  apply isolatedCopies_closed_sum P (rawInsert r p L P) (slotEquiv (t:=t) r p)
    (slotBlock r φ b n) (slotBlock r φ b (n+t)) b
  · exact rawInsert_old r p L P
  · intro z
    exact ⟨L.val z,rawInsert_new r p L P z⟩
  · rintro ⟨f,u⟩
    change factorBlock φ b (n+t) (factorEquiv (t:=t) p (.inl f))=factorBlock φ b n f
    cases f with
    | inl f => rw [factorEquiv_source];rfl
    | inr f => rcases f with ⟨e,v⟩;rw [factorEquiv_old];rfl
  · rintro ⟨⟨e,u⟩,v⟩
    change factorBlock φ b (n+t) (factorEquiv (t:=t) p (.inr (e,u)))=b
    rw [factorEquiv_new]
    rfl

theorem rawLengthCast_isolatedCopies (r : F  →  ℕ) (φ : F  →  K) (b : K)
    {n N : ℕ} (h : n=N) (P : RawPairing r n) :
    Wick.isolatedCopies (slotBlock r φ b N) (LeadingInterval.rawLengthCast r h P)=
      Wick.isolatedCopies (slotBlock r φ b n) P := by cases h;rfl

theorem leadingRawGraft_isolatedCopies (r : F  →  ℕ) (φ : F  →  K) (b : K)
    (n : ℕ) (p : Fin (n+1)) (t : ℕ) (L : GramRootedLeadingWord t) (P : RawPairing r n) :
    Wick.isolatedCopies (slotBlock r φ b (n+t))
      (LeadingInterval.leadingRawGraft r n p t L P)=
        Wick.isolatedCopies (slotBlock r φ b n) P := by
  cases t with
  | zero => exact rawLengthCast_isolatedCopies r φ b (Nat.add_zero n).symm P
  | succ t => exact rawInsert_isolatedCopies r φ b p (gramMinimalConfigurationRaw L.val) P

theorem leadingRawGapArrayInsert_isolatedCopies (r : F  →  ℕ) (φ : F  →  K) (b : K)
    (g total n : ℕ) (hg : g  ≤  n+1) (A : VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapArray g total) (P : RawPairing r n) :
    Wick.isolatedCopies (slotBlock r φ b (n+total))
      (LeadingInterval.leadingRawGapArrayInsert r g total n hg A P)=
        Wick.isolatedCopies (slotBlock r φ b n) P := by
  induction g generalizing total n with
  | zero =>
    cases total with
    | zero => exact rawLengthCast_isolatedCopies r φ b (Nat.add_zero n).symm P
    | succ total => exact Empty.elim A
  | succ g ih =>
    let h := LeadingInterval.length_comp n total A.1.val (by have h := A.1.isLt;omega)
    change Wick.isolatedCopies _ (LeadingInterval.rawLengthCast r h _)=_
    rw [rawLengthCast_isolatedCopies]
    exact (ih (total-A.1.val) (n+A.1.val) (by omega) A.2.2
      (LeadingInterval.leadingRawGraft r n ⟨g,by omega⟩ A.1.val A.2.1 P)).trans
        (leadingRawGraft_isolatedCopies r φ b n ⟨g,by omega⟩ A.1.val A.2.1 P)
end Leading

section Singleton
variable {n : ℕ}

theorem singletonRawInsert_isolatedCopies (r : F  →  ℕ) (φ : F  →  K) (b : K)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    Wick.isolatedCopies (slotBlock r φ b (n+1)) (singletonRawInsert r e π P)=
      Wick.isolatedCopies (slotBlock r φ b n) P := by
  apply isolatedCopies_closed_sum P (singletonRawInsert r e π P) (singletonSlotEquiv r e π)
    (slotBlock r φ b n) (slotBlock r φ b (n+1)) b
  · exact singletonRawInsert_old r e π P
  · intro z
    exact ⟨gramOneLoopRawPairing.val z,singletonRawInsert_new r e π P z⟩
  · rintro ⟨f,u⟩
    change factorBlock φ b (n+1) (singletonFactorEquiv e π (.inl f))=factorBlock φ b n f
    cases f with
    | inl f => rw [singletonFactorEquiv_source];rfl
    | inr f => rfl
  · rintro ⟨f,u⟩
    change factorBlock φ b (n+1) (singletonFactorEquiv e π (.inr f))=b
    rfl

omit [Fintype K] in
private theorem terminalOld_block (r : F  →  ℕ) (φ : F  →  K) (b : K)
    (β : Fin 2 ↪ F) (hβ : ∀u,r (β u)=1) (hblock : ∀u,φ (β u)=b)
    (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (degree r n)) :
    slotBlock r φ b (n+1) (terminalSlotEquiv r β hβ π (.inl z))=slotBlock r φ b n z := by
  rcases z with ⟨f,v⟩
  change factorBlock φ b (n+1) (terminalFactorEquiv β π (.inl f))=factorBlock φ b n f
  cases f with
  | inl f =>
    by_cases hf : f ∈ Set.range β
    · obtain ⟨u,rfl⟩ := hf
      rw [terminalFactorEquiv_boundary]
      exact (hblock u).symm
    · rw [terminalFactorEquiv_source_other β π f hf]
      rfl
  | inr f =>
    rcases f with ⟨e,u⟩
    rw [terminalFactorEquiv_old_gram]
    rfl

omit [Fintype K] in
private theorem terminalNew_block (r : F  →  ℕ) (φ : F  →  K) (b : K)
    (β : Fin 2 ↪ F) (hβ : ∀u,r (β u)=1) (hblock : ∀u,φ (β u)=b)
    (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    slotBlock r φ b (n+1) (terminalSlotEquiv r β hβ π (.inr z))=b := by
  rcases z with ⟨⟨e,u⟩,v⟩
  have he : e=(0 : Fin 1) := Subsingleton.elim _ _
  subst e
  have hv : v=(0 : Fin 1) := Subsingleton.elim _ _
  subst v
  fin_cases u
  · have h := terminalSlotEquiv_new_outgoing (n:=n) r β hβ π (0 : Fin 2)
    exact (congrArg (slotBlock r φ b (n+1)) h).trans (hblock (π.symm 0))
  · have h := terminalSlotEquiv_new_outgoing (n:=n) r β hβ π (1 : Fin 2)
    exact (congrArg (slotBlock r φ b (n+1)) h).trans (hblock (π.symm 1))
  · have h := terminalSlotEquiv_new_incoming (n:=n) r β hβ π (0 : Fin 2)
    exact (congrArg (slotBlock r φ b (n+1)) h).trans rfl
  · have h := terminalSlotEquiv_new_incoming (n:=n) r β hβ π (1 : Fin 2)
    exact (congrArg (slotBlock r φ b (n+1)) h).trans rfl

/-- Terminal factor swapping is honest only when the two ORIGINAL
selected boundary factors have the selected block. This holds literally
for the Schur source rightBoundaryEmbedding, including n=0. -/
theorem terminalRawInsert_isolatedCopies (r : F  →  ℕ) (φ : F  →  K) (b : K)
    (β : Fin 2 ↪ F) (hβ : ∀u,r (β u)=1) (hblock : ∀u,φ (β u)=b)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) :
    Wick.isolatedCopies (slotBlock r φ b (n+1)) (terminalRawInsert r β hβ π P)=
      Wick.isolatedCopies (slotBlock r φ b n) P := by
  apply isolatedCopies_closed_sum P (terminalRawInsert r β hβ π P) (terminalSlotEquiv r β hβ π)
    (slotBlock r φ b n) (slotBlock r φ b (n+1)) b
  · exact terminalRawInsert_old r β hβ π P
  · intro z
    exact ⟨gramOneLoopRawPairing.val z,terminalRawInsert_new r β hβ π P z⟩
  · exact terminalOld_block r φ b β hβ hblock π
  · exact terminalNew_block r φ b β hβ hblock π
end Singleton
end EllipsoidFitting.Graph.StationaryGramSource.BlockSupport

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.BlockSupport
open InitialWrapHermite
variable {I K : Type} [Fintype I] [Fintype K]

/-- Original physical copy ownership; this has no numerical content. -/
def actualSlotBlock (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2) (κ : I  →  K)
    (z : GlobalSlots (sectorDegree τ l s)) : K := κ (factorCopy τ l z.1)

private noncomputable def retainedBlock (τ : I  →  FramedShape) (l : I  →  ℕ) (b : I) (κ : I  →  K)
    (f : RetainedFactor τ l b) : K := κ (factorCopy τ (setLength l b 0) f)

omit [Fintype I] [Fintype K] in
private theorem factorEquiv_block (τ : I  →  FramedShape) (l : I  →  ℕ) (b : I) (κ : I  →  K)
    (n : ℕ) (f : StationaryGramSource.Factor (RetainedFactor τ l b) n) :
    κ (factorCopy τ (setLength l b n) (factorEquiv τ l b n f))=
      Sum.elim (retainedBlock τ l b κ) (fun _=>κ b) f := by
  cases f with
  | inr f => rfl
  | inl f =>
    cases f with
    | inr c => rfl
    | inl f =>
      rcases f with ⟨c,f⟩
      cases f with
      | inl f => rfl
      | inr f =>
        rcases f with ⟨e,u⟩
        by_cases hc : c=b
        · have he : False := by simpa only [setLength,hc,ite_true,Nat.not_lt_zero] using e.isLt
          exact he.elim
        · change κ (factorCopy τ (setLength l b n)
            (factorForward τ l b n (.inl (.inl ⟨c,.inr (e,u)⟩))))=_
          rw [factorForward,dite_eq_right hc]
          rfl

omit [Fintype I] [Fintype K] in
private theorem chart_block (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (b : I) (κ : I  →  K) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n)) :
    actualSlotBlock τ (setLength l b n) s κ (slotEquiv τ l s b n z)=
      StationaryGramSource.BlockSupport.slotBlock (retainedDegree τ l s b)
        (retainedBlock τ l b κ) (κ b) n z := by
  change κ (factorCopy τ (setLength l b n) (slotEquiv τ l s b n z).1)=_
  rw [slotEquiv_factor]
  have h := factorEquiv_block τ l b κ n z.1
  rcases z with ⟨f,v⟩
  cases f <;> exact h

omit [Fintype I] in
/-- Original full-color stationary chart preserves the ACTUAL isolated
blocks, including all retained other-copy Gram factors and output roots. -/
private theorem chart_isolatedCopies_eq (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (b : I) (κ : I  →  K) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Wick.isolatedCopies (actualSlotBlock τ (setLength l b n) s κ) (rawPairingEquiv τ l s b n P)=
      Wick.isolatedCopies (StationaryGramSource.BlockSupport.slotBlock (retainedDegree τ l s b)
        (retainedBlock τ l b κ) (κ b) n) P := by
  have hi (k : K) : Wick.CopyIsolated (actualSlotBlock τ (setLength l b n) s κ)
      (rawPairingEquiv τ l s b n P) k  ↔ 
        Wick.CopyIsolated (StationaryGramSource.BlockSupport.slotBlock (retainedDegree τ l s b)
          (retainedBlock τ l b κ) (κ b) n) P k := by
    constructor
    · intro h z hz
      have hm := h (slotEquiv τ l s b n z) ((chart_block τ l s b κ n z).trans hz)
      simpa only [rawPairingEquiv_mate,chart_block] using hm
    · intro h z hz
      obtain ⟨z,rfl⟩ := (slotEquiv τ l s b n).surjective z
      have hm := h z ((chart_block τ l s b κ n z).symm.trans hz)
      simpa only [rawPairingEquiv_mate,chart_block] using hm
  ext k
  simp only [Wick.isolatedCopies,Finset.mem_filter,Finset.mem_univ,true_and,hi]

omit [Fintype I] [Fintype K] in
private theorem rightBoundary_block (τ : I  →  FramedShape) (l : I  →  ℕ) (b : I) (κ : I  →  K)
    (u : Fin 2) : retainedBlock τ l b κ (rightBoundaryEmbedding τ l b u)=κ b := rfl

omit [Fintype I] in
theorem graftRaw_isolatedCopies (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (b : I) (κ : I  →  K) {n t : ℕ} (p : Fin (n+1)) (Q : GramRawPairing t)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Wick.isolatedCopies (actualSlotBlock τ (setLength l b (n+t)) s κ) (graftRaw τ l s b p Q P)=
      Wick.isolatedCopies (actualSlotBlock τ (setLength l b n) s κ) (rawPairingEquiv τ l s b n P) := by
  change Wick.isolatedCopies _ (rawPairingEquiv τ l s b (n+t) _)=_
  rw [chart_isolatedCopies_eq,chart_isolatedCopies_eq]
  exact StationaryGramSource.BlockSupport.rawInsert_isolatedCopies
    (retainedDegree τ l s b) (retainedBlock τ l b κ) (κ b) p Q P

omit [Fintype I] in
theorem singletonGraftRaw_isolatedCopies (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (b : I) (κ : I  →  K) {n : ℕ} (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Wick.isolatedCopies (actualSlotBlock τ (setLength l b (n+1)) s κ) (singletonGraftRaw τ l s b e π P)=
      Wick.isolatedCopies (actualSlotBlock τ (setLength l b n) s κ) (rawPairingEquiv τ l s b n P) := by
  change Wick.isolatedCopies _ (rawPairingEquiv τ l s b (n+1) _)=_
  rw [chart_isolatedCopies_eq,chart_isolatedCopies_eq]
  exact StationaryGramSource.BlockSupport.singletonRawInsert_isolatedCopies
    (retainedDegree τ l s b) (retainedBlock τ l b κ) (κ b) e π P

omit [Fintype I] in
theorem terminalSingletonGraftRaw_isolatedCopies (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (b : I) (κ : I  →  K) {n : ℕ} (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Wick.isolatedCopies (actualSlotBlock τ (setLength l b (n+1)) s κ) (terminalSingletonGraftRaw τ l s b π P)=
      Wick.isolatedCopies (actualSlotBlock τ (setLength l b n) s κ) (rawPairingEquiv τ l s b n P) := by
  change Wick.isolatedCopies _ (rawPairingEquiv τ l s b (n+1) _)=_
  rw [chart_isolatedCopies_eq,chart_isolatedCopies_eq]
  exact StationaryGramSource.BlockSupport.terminalRawInsert_isolatedCopies
    (retainedDegree τ l s b) (retainedBlock τ l b κ) (κ b)
      (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b)
        (rightBoundary_block τ l b κ) π P

omit [Fintype I] in
/-- Every independent local leading word, and the zero-local-length
case, retain the exact original whole-block selector. -/
theorem leadingArray_isolatedCopies (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (b : I) (κ : I  →  K) (g total n : ℕ) (hg : g  ≤  n+1)
    (A : VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Wick.isolatedCopies (actualSlotBlock τ (setLength l b (n+total)) s κ)
      (rawPairingEquiv τ l s b (n+total)
        (StationaryGramSource.LeadingInterval.leadingRawGapArrayInsert (retainedDegree τ l s b)
          g total n hg A P))=
      Wick.isolatedCopies (actualSlotBlock τ (setLength l b n) s κ) (rawPairingEquiv τ l s b n P) := by
  rw [chart_isolatedCopies_eq,chart_isolatedCopies_eq]
  exact StationaryGramSource.BlockSupport.leadingRawGapArrayInsert_isolatedCopies
    (retainedDegree τ l s b) (retainedBlock τ l b κ) (κ b) g total n hg A P

section ProperWord
variable {d m n : ℕ} (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
  (b : I) (κ : I  →  K)

noncomputable def chartWordIsolatedBlocks {n : ℕ} (X : ProperChartWord τ l s b n d m) : Finset K :=
  Wick.isolatedCopies (StationaryGramSource.BlockSupport.slotBlock (retainedDegree τ l s b)
    (retainedBlock τ l b κ) (κ b) n) X.1

omit [Fintype I] in
/-- Both actual numerical singleton primitives retain the same raw gate;
the proper labels only select the existing true word equivalence domain. -/
theorem unifiedSingletonWord_isolatedCopies (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    chartWordIsolatedBlocks τ l s b κ (unifiedSingletonWord τ l s b i X)=chartWordIsolatedBlocks τ l s b κ X.2.1 := by
  by_cases hi : i.val < n
  · rw [unifiedSingletonWord_internal τ l s b i hi]
    change Wick.isolatedCopies _ (StationaryGramSource.singletonRawInsert
      (retainedDegree τ l s b) (⟨i.val,hi⟩ : Fin n) X.1 X.2.1.1)=_
    exact StationaryGramSource.BlockSupport.singletonRawInsert_isolatedCopies
      (retainedDegree τ l s b) (retainedBlock τ l b κ) (κ b) ⟨i.val,hi⟩ X.1 X.2.1.1
  · rw [unifiedSingletonWord_terminal τ l s b i hi]
    change Wick.isolatedCopies _ (StationaryGramSource.terminalRawInsert
      (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b)
        X.1 X.2.1.1)=_
    exact StationaryGramSource.BlockSupport.terminalRawInsert_isolatedCopies
      (retainedDegree τ l s b) (retainedBlock τ l b κ) (κ b)
        (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b)
          (rightBoundary_block τ l b κ) X.1 X.2.1.1

omit [Fintype I] in
/-- A complete chronological Option profile, including its terminal
some site and the zero-length profile, has exactly the residual raw gate. -/
theorem singletonProfileWriter_isolatedCopies (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) :
    chartWordIsolatedBlocks τ l s b κ (singletonProfileWriter τ l s b i xs X)=chartWordIsolatedBlocks τ l s b κ X.val := by
  induction xs generalizing i with
  | nil => rfl
  | cons t xs ih =>
    cases t with
    | none => exact ih (i+1) X
    | some t =>
      exact (unifiedSingletonWord_isolatedCopies τ l s b κ
        (⟨i,by have h:=singletonProfileLength_ge i xs;omega⟩ : Fin (singletonProfileLength i xs+1))
          (t.1,(singletonProfileWriter τ l s b i xs X,t.2))).trans (ih i X)
omit [Fintype I] in
/-- The complete singleton Option profile on the SAME physical raw
carrier, so this is directly usable by the actual signed family. -/
theorem singletonProfileWriter_actual_isolatedCopies (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) :
    Wick.isolatedCopies (actualSlotBlock τ (setLength l b (singletonProfileLength i xs)) s κ)
      (rawPairingEquiv τ l s b (singletonProfileLength i xs)
        (singletonProfileWriter τ l s b i xs X).1)=
      Wick.isolatedCopies (actualSlotBlock τ (setLength l b (singletonProfileBase i xs)) s κ)
        (rawPairingEquiv τ l s b (singletonProfileBase i xs) X.val.1) := by
  rw [chart_isolatedCopies_eq,chart_isolatedCopies_eq]
  exact singletonProfileWriter_isolatedCopies τ l s b κ i xs X
end ProperWord
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.BlockSupport
