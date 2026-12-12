import graph.offdiag.schur.endpoint.clean
import graph.offdiag.schur.endpoint.terminal
import graph.offdiag.schur.endpoint.signed_root_response_functional
import graph.offdiag.schur.endpoint.bounded_terminal_root_kernel
import graph.mp.orthogonal_window_criterion
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Random centered gaussian moment

This module collects the following parts, each in its own section:

- `clean_terminal_layer_membership`
- `normalized_terminal_finite_mass`
- `random_centered_gaussian_moment`
-/

/-! ## `clean_terminal_layer_membership` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {j N d m : ℕ} {l : Fin j → ℕ}

/-- This is the ACTUAL canonical terminal of the original ALL-labeled
word, in its OWN same-q/u native layer. No replacement label/orientation,
terminal witness, size classifier, or reduction history is an input. -/
noncomputable def endpointOriginalCleanTerminal
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (Xnum : NumericSectorLabels P S d m) (hrows : physicalNoSingletonRows l P)
    (hc : EverySchurEndpointGroupCrosses P)
    (hn : AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P))
    (E : CleanRunLabels (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) N)
    (q u : ℕ) (hΔ : endpointSectorTraceDeficit P S=(q : ℤ)+(u : ℤ)) :
    EndpointTerminalLayer S d m q u N := by
  let A := endpointCleanState P E hrows
  have hnumA : Nonempty (EndpointClean.Numeric A S d m) := by
    change Nonempty (NumericSectorLabels
      ((multiWalkRawEquiv l).symm (multiWalkRawEquiv l P)) S d m)
    rw [Equiv.symm_apply_apply]
    exact ⟨Xnum⟩
  have hcA : EndpointClean.Cross A := by
    change EverySchurEndpointGroupCrosses
      ((multiWalkRawEquiv l).symm (multiWalkRawEquiv l P))
    rw [Equiv.symm_apply_apply]
    exact hc
  have hΔA : EndpointClean.Deficit A S=(q : ℤ)+(u : ℤ) := by
    change endpointSectorTraceDeficit
      ((multiWalkRawEquiv l).symm (multiWalkRawEquiv l P)) S=(q : ℤ)+(u : ℤ)
    rw [Equiv.symm_apply_apply]
    exact hΔ
  have ht := EndpointClean.cleanStream_terminal_own_gates A S hnumA hcA hn
  let T := (cleanStreamEquiv A).1.val
  refine ⟨T,(cleanStreamEquiv A).1.property,?_⟩
  change Nonempty (EndpointClean.Numeric T S d m) ∧
    MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
      T.length T.raw ∧ EndpointClean.Cross T ∧
    AllNoLeading (endpointSourceDegree j) T.length T.raw ∧
      EndpointClean.Deficit T S=(q : ℤ)+(u : ℤ)
  exact ⟨ht.1,T.rows,ht.2.1,ht.2.2.1,ht.2.2.2.2.trans hΔA⟩

/-- Literal canonical-terminal equality: external run index N is preserved
by the result type. There is no all-label multiplicity adjustment here. -/
@[simp] theorem endpointOriginalCleanTerminal_val
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (Xnum : NumericSectorLabels P S d m) (hrows : physicalNoSingletonRows l P)
    (hc : EverySchurEndpointGroupCrosses P)
    (hn : AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P))
    (E : CleanRunLabels (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) N)
    (q u : ℕ) (hΔ : endpointSectorTraceDeficit P S=(q : ℤ)+(u : ℤ)) :
    (endpointOriginalCleanTerminal P S Xnum hrows hc hn E q u hΔ).val=
      (cleanStreamEquiv (endpointCleanState P E hrows)).1.val := rfl

/-- The two finite index ranges are DERIVED on the genuine original
family. The terminal uses its OWN q+u; the original supplies its OWN size
for the finite surplus cap. No bound is asserted on all raw layer members. -/
theorem endpointOriginalCleanTerminal_finite_indices
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (Xnum : NumericSectorLabels P S d m) (hrows : physicalNoSingletonRows l P)
    (hc : EverySchurEndpointGroupCrosses P)
    (hn : AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P))
    (E : CleanRunLabels (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) N)
    (q u : ℕ) (hΔ : endpointSectorTraceDeficit P S=(q : ℤ)+(u : ℤ))
    (hj : 0 < j) (hjq : j=2*q) :
    N ≤16*j+412*u ∧ u ≤4*((∑b,l b)+j) := by
  exact ⟨endpointTerminalLayer_index_le S d m q u N hj hjq
    (endpointOriginalCleanTerminal P S Xnum hrows hc hn E q u hΔ),
    endpointSurplus_le_four_size P S hj q u hΔ⟩

/-- Direct original-profile-code form, using the SAME c and its actual
canonical terminal. This is the version needed pointwise in the finite
clean-stream reindex of the original signed kernel. -/
noncomputable def endpointDecodedCleanTerminal
    (l : Fin j → ℕ) (S : Finset (Fin j))
    (c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l})
    (hnum : Nonempty (NumericSectorLabels (decodedEndpointRaw l c) S d m))
    (hc : EverySchurEndpointGroupCrosses (decodedEndpointRaw l c))
    (hn : AllNoLeading (endpointSourceDegree j) l
      (multiWalkRawEquiv l (decodedEndpointRaw l c)))
    (q u : ℕ) (hΔ : endpointSectorTraceDeficit (decodedEndpointRaw l c) S=(q : ℤ)+(u : ℤ)) :
    EndpointTerminalLayer S d m q u N := by
  have ht := EndpointClean.decodedEndpointRaw_terminal_own_gates l S c hnum hc hn
  refine ⟨c.val.1.val,c.val.1.property,?_⟩
  change Nonempty (EndpointClean.Numeric c.val.1.val S d m) ∧
    MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
      c.val.1.val.length c.val.1.val.raw ∧ EndpointClean.Cross c.val.1.val ∧
    AllNoLeading (endpointSourceDegree j) c.val.1.val.length c.val.1.val.raw ∧
      EndpointClean.Deficit c.val.1.val S=(q : ℤ)+(u : ℤ)
  exact ⟨ht.1,c.val.1.val.rows,ht.2.1,ht.2.2.1,ht.2.2.2.2.trans hΔ⟩

@[simp] theorem endpointDecodedCleanTerminal_val
    (l : Fin j → ℕ) (S : Finset (Fin j))
    (c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l})
    (hnum : Nonempty (NumericSectorLabels (decodedEndpointRaw l c) S d m))
    (hc : EverySchurEndpointGroupCrosses (decodedEndpointRaw l c))
    (hn : AllNoLeading (endpointSourceDegree j) l
      (multiWalkRawEquiv l (decodedEndpointRaw l c)))
    (q u : ℕ) (hΔ : endpointSectorTraceDeficit (decodedEndpointRaw l c) S=(q : ℤ)+(u : ℤ)) :
    (endpointDecodedCleanTerminal l S c hnum hc hn q u hΔ).val=c.val.1.val := rfl

theorem endpointDecodedCleanTerminal_finite_indices
    (l : Fin j → ℕ) (S : Finset (Fin j))
    (c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l})
    (hnum : Nonempty (NumericSectorLabels (decodedEndpointRaw l c) S d m))
    (hc : EverySchurEndpointGroupCrosses (decodedEndpointRaw l c))
    (hn : AllNoLeading (endpointSourceDegree j) l
      (multiWalkRawEquiv l (decodedEndpointRaw l c)))
    (q u : ℕ) (hΔ : endpointSectorTraceDeficit (decodedEndpointRaw l c) S=(q : ℤ)+(u : ℤ))
    (hj : 0 < j) (hjq : j=2*q) :
    N ≤16*j+412*u ∧ u ≤4*((∑b,l b)+j) := by
  exact ⟨endpointTerminalLayer_index_le S d m q u N hj hjq
    (endpointDecodedCleanTerminal l S c hnum hc hn q u hΔ),
    endpointSurplus_le_four_size (decodedEndpointRaw l c) S hj q u hΔ⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end

/-! ## `normalized_terminal_finite_mass` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
variable {j : ℕ}

/-- Every term is an ACTUAL native terminal layer with its own proper
numerical/centering/NoLeading/delta gates and exactly ONE label denominator.
The actual signed-sector stream kernel still has to be inserted separately. -/
theorem endpointTerminal_normalized_finite_mass_le_two
    (d m q E : ℕ) (hj : 0 < j) (hjq : j=2*q) (hd : 0 < (d : ℝ))
    (hsmall : (2 : ℝ)^165664*(endpointTerminalPool j E)^322/(d : ℝ) ≤ 1/2) :
    (∑u : Fin (E+1),
      (∑S : Finset (Fin j),∑n : Fin (16*j+412*u.val+1),
        (Nat.card (EndpointTerminalLayer S d m q u.val n.val) : ℝ)/
          (((2^n.val*n.val.factorial : ℕ) : ℝ)))/(d : ℝ)^u.val) ≤
      2*((2 : ℝ)^6443*(j : ℝ)^2)^j := by
  have hpoint (u : Fin (E+1)) :
      (∑S : Finset (Fin j),∑n : Fin (16*j+412*u.val+1),
        (Nat.card (EndpointTerminalLayer S d m q u.val n.val) : ℝ)/
          (((2^n.val*n.val.factorial : ℕ) : ℝ)))/(d : ℝ)^u.val ≤
      (2 : ℝ)^(402*(16*j+412*u.val))*(32*(j : ℝ))^j*
        (4*(((16*j+412*u.val : ℕ) : ℝ)))^(j+322*u.val)/(d : ℝ)^u.val := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hd.le _)
    have hc := endpointTerminalLayers_normalized_sum_le d m q u.val hj hjq
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hc
  have hrow : 412*402+40=165664 := by decide
  have hbase : 16*402+11=6443 := by decide
  calc
    _ ≤ ∑u : Fin (E+1),(2 : ℝ)^(402*(16*j+412*u.val))*(32*(j : ℝ))^j*
        (4*(((16*j+412*u.val : ℕ) : ℝ)))^(j+322*u.val)/(d : ℝ)^u.val :=
      Finset.sum_le_sum (fun u _ => hpoint u)
    _ ≤ _ := by
      have hh := endpointTerminal_alphabet_finite_mass_le_two 402 j E hj hd
        (by simpa only [hrow] using hsmall)
      simpa only [hbase] using hh

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end

/-! ## `random_centered_gaussian_moment` -/

section

open MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MultiWalkSource MPInverse
open MultiWalkSource.RawCleanUnitState EndpointClean EndpointSelected
variable {j d m : ℕ}

noncomputable local instance round72MomentRawFintype (l : Fin j→ℕ) :
    Fintype (SchurEndpointRawPairing l) := Fintype.ofFinite _
noncomputable local instance round72MomentBoundedTerminalFintype (N M : ℕ) :
    Fintype (BoundedEndpointTerminal j N M) := Fintype.ofFinite _
noncomputable local instance round72MomentStreamFiberFintype (N : ℕ) (l : Fin j→ℕ) :
    Fintype {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l} := Fintype.ofFinite _

/-- Exact residual rows-to-streams identity, with every original gate
inside the SAME native raw kernel. This is the unique label denominator. -/
theorem endpointFullReducedMass_eq_residualStreams
    (S : Finset (Fin j)) (l : Fin j→ℕ) :
    fullReducedEndpointSignedRawMass (d:=d) (m:=m) S l=
      ∑n : Fin ((∑b,l b)+1),
        (∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n.val //
          cleanStreamProfile c=l},endpointResidualSectorKernel (decodedEndpointRaw l c) S d m)/
            (((2^n.val*n.val.factorial : ℕ) : ℝ)) := by
  calc
    _ =∑P : SchurEndpointRawPairing l,if physicalNoSingletonRows l P
        then endpointResidualSectorKernel P S d m else 0 := by
      unfold fullReducedEndpointSignedRawMass endpointResidualSectorKernel LeadingFreeCentered
      apply Finset.sum_congr rfl
      intro P _
      by_cases hr : physicalNoSingletonRows l P <;>
        by_cases hg : EverySchurEndpointGroupCrosses P ∧
          AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P) <;>
        simp only [hr,hg,ite_true,ite_false,and_true,and_false]
    _ =_ := sum_endpoint_rows_eq_complete_cleanStreams l
      (fun P=>endpointResidualSectorKernel P S d m)

/-- A genuine profile fiber beyond its original edge count is empty.
The proof reads its actual reconstructed State and SAME complete labels. -/
theorem endpointStreamProfile_isEmpty_of_large
    (l : Fin j→ℕ) (N : ℕ) (hN : (∑b,l b)< N) :
    IsEmpty {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l} := by
  refine ⟨fun c=>?_⟩
  let Z := (cleanStreamEquiv_fixedLength l).symm c
  have hn := cleanRunLabels_count (endpointSourceDegree j) (endpointSourceAttachment j)
    Z.val.length Z.val.raw Z.val.labels
  have hr := twice_cleanRunCount_le_original_length (endpointSourceDegree j)
    (endpointSourceAttachment j) Z.val.length Z.val.raw
  have he : Z.val.length=l := Z.property
  have hsum : (∑b : Fin j,Z.val.length b)=(∑b : Fin j,l b) :=
    congrArg (fun k : Fin j→ℕ=>∑b,k b) he
  omega

/-- Only empty stream fibers are added when the run sum is extended to a
common ORIGINAL profile-box cap. No arbitrary signed selector is dropped. -/
theorem endpointFullReducedMass_eq_residualStreams_common
    (S : Finset (Fin j)) (l : Fin j→ℕ) (B : ℕ) (hB : (∑b,l b)≤ B) :
    fullReducedEndpointSignedRawMass (d:=d) (m:=m) S l=
      ∑n : Fin (B+1),
        (∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n.val //
          cleanStreamProfile c=l},endpointResidualSectorKernel (decodedEndpointRaw l c) S d m)/
            (((2^n.val*n.val.factorial : ℕ) : ℝ)) := by
  rw [endpointFullReducedMass_eq_residualStreams]
  let f : ℕ→ℝ := fun n=>
    (∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n //
      cleanStreamProfile c=l},endpointResidualSectorKernel (decodedEndpointRaw l c) S d m)/
        (((2^n*n.factorial : ℕ) : ℝ))
  change (∑n : Fin ((∑b,l b)+1),f n.val)=∑n : Fin (B+1),f n.val
  rw [Fin.sum_univ_eq_sum_range f ((∑b,l b)+1),Fin.sum_univ_eq_sum_range f (B+1)]
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hB 1))
  intro n hn hnsmall
  have hlarge : (∑b,l b)< n := by
    have hnot : ¬n<(∑b,l b)+1 := fun h=>hnsmall (Finset.mem_range.mpr h)
    omega
  let := endpointStreamProfile_isEmpty_of_large l n hlarge
  have hz : (∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n //
      cleanStreamProfile c=l},endpointResidualSectorKernel (decodedEndpointRaw l c) S d m)=0 := by
    exact Finset.sum_eq_zero (fun c _=>isEmptyElim c)
  change f n=0
  dsimp only [f]
  rw [hz,zero_div]

/-- Complete finite Fubini from the actual full-reduced root response to
Circle's actual h=0 bounded terminal box. Both original finite cutoffs are
explicit; the run index is extended only by the preceding empty-fiber proof. -/
theorem endpointInverseRootResponseMass_eq_terminalBoxes
    (S : Finset (Fin j)) (γ : ℝ) (L : ℕ) (hd : 0 < d)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    fullReducedEndpointRootResponseMass (d:=d) (m:=m) S (fun _ : Fin j=>mpInversePolynomial γ L)=
      ∑n : Fin (j*(mpInversePolynomial γ L).natDegree+1),
        (∑T : BoundedEndpointTerminal j n.val (mpInversePolynomial γ L).natDegree,
          stateResidualSectorKernel T.val.val S d m*
            endpointTerminalRootBox d m γ (mpInversePolynomial γ L).natDegree L T.val)/
              (((2^n.val*n.val.factorial : ℕ) : ℝ)) := by
  let M := (mpInversePolynomial γ L).natDegree
  let p : Fin j→ℝ[X] := fun _=>mpInversePolynomial γ L
  have hprofile (k : Fin j→ Fin (M+1)) : (∑b : Fin j,(k b).val)≤ j*M := by
    calc
      _ ≤∑_b : Fin j,M := Finset.sum_le_sum (fun b _=>by have h:=(k b).isLt;omega)
      _ =j*M := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  change (∑k : Fin j→ Fin (M+1),
    fullReducedEndpointSignedRawMass (d:=d) (m:=m) S (fun b=>(k b).val)*
      endpointRootResponseProduct (d:=d) (m:=m) p (fun b=>(k b).val))=_
  calc
    _ =∑k : Fin j→ Fin (M+1),
        (∑n : Fin (j*M+1),
          (∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n.val //
            cleanStreamProfile c=(fun b=>(k b).val)},
              endpointResidualSectorKernel (decodedEndpointRaw (fun b=>(k b).val) c) S d m)/
                (((2^n.val*n.val.factorial : ℕ) : ℝ)))*
          endpointRootResponseProduct (d:=d) (m:=m) p (fun b=>(k b).val) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [endpointFullReducedMass_eq_residualStreams_common S _ (j*M) (hprofile k)]
    _ =∑n : Fin (j*M+1),
        (∑k : Fin j→ Fin (M+1),
          endpointRootResponseProduct (d:=d) (m:=m) p (fun b=>(k b).val)*
            ∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) n.val //
              cleanStreamProfile c=(fun b=>(k b).val)},
                endpointResidualSectorKernel (decodedEndpointRaw (fun b=>(k b).val) c) S d m)/
                  (((2^n.val*n.val.factorial : ℕ) : ℝ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ =_ := by
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      have hh := sum_endpointResidual_rootResponses_eq_terminal_fullBoxes (N:=n.val)
        S M p (fun _=>le_rfl) hd hcal
      exact hh

/-- Exact cyclic Gaussian identity to the actual terminal boxes. The
center is still the genuine RANDOM ordinary Gram trace for every sample. -/
theorem integral_schurRandomCenteredInverseProduct_trace_eq_terminalBoxes
    (γ : ℝ) (L : ℕ) (hj : 0 < j) (hd : 0 < d)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun _ : Fin j=>schurRandomCenteredKernel v (mpInversePolynomial γ L))).prod.trace
        ∂gaussianSample d m)=
      ∑S : Finset (Fin j),∑n : Fin (j*(mpInversePolynomial γ L).natDegree+1),
        (∑T : BoundedEndpointTerminal j n.val (mpInversePolynomial γ L).natDegree,
          stateResidualSectorKernel T.val.val S d m*
            endpointTerminalRootBox d m γ (mpInversePolynomial γ L).natDegree L T.val)/
              (((2^n.val*n.val.factorial : ℕ) : ℝ)) := by
  rw [integral_schurRandomCenteredPolynomialProduct_trace_eq_fullReduced_rootResponses
    (Nat.ne_of_gt hd) (fun _ : Fin j=>mpInversePolynomial γ L) hj]
  apply Finset.sum_congr rfl
  intro S _
  exact endpointInverseRootResponseMass_eq_terminalBoxes S γ L hd hcal

private theorem endpoint_inverse_actual_pool_le (j L : ℕ) (γ : ℝ) :
    endpointTerminalPool j (4*j*((mpInversePolynomial γ L).natDegree+1)) ≤
      endpointTerminalPool j (4*j*(L+1)) := by
  have hdeg := mpInversePolynomial_natDegree_le γ L
  have hE : 4*j*((mpInversePolynomial γ L).natDegree+1)≤4*j*(L+1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hdeg 1)
  unfold endpointTerminalPool
  exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left 1648 hE) (64*j)

/-- Actual mixed cyclic product of the same inverse polynomial, with an
explicit finite-cutoff smallness condition. No fixed MP beta is substituted. -/
theorem abs_integral_schurRandomCenteredInverseProduct_trace_le
    (d m q L : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤γ) (hγ1 : γ≤3/4)
    (hsmall : (2 : ℝ)^172668*(endpointTerminalPool j (4*j*(L+1)))^322/(d : ℝ) ≤1/2) :
    |∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun _ : Fin j=>schurRandomCenteredKernel v (mpInversePolynomial γ L))).prod.trace
        ∂gaussianSample d m| ≤
      2*(d : ℝ)^((1 : ℤ)-(q : ℤ))*((2 : ℝ)^6715*(j : ℝ)^2)^j := by
  have hdN : 0 < d := by omega
  have hpool0 : 0 ≤ endpointTerminalPool j (4*j*((mpInversePolynomial γ L).natDegree+1)) := by
    unfold endpointTerminalPool
    positivity
  have hsmallActual : (2 : ℝ)^172668*
      (endpointTerminalPool j (4*j*((mpInversePolynomial γ L).natDegree+1)))^322/(d : ℝ) ≤1/2 := by
    apply le_trans _ hsmall
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ hpool0 (endpoint_inverse_actual_pool_le j L γ) _
  rw [integral_schurRandomCenteredInverseProduct_trace_eq_terminalBoxes γ L hj hdN hcal]
  have hh := endpointBoundedTerminal_rootKernel_signed_sum_abs_le d m q
    (j*(mpInversePolynomial γ L).natDegree) (mpInversePolynomial γ L).natDegree L
    hj hjq hd hm hcal hγ hγ1 hsmallActual
  exact hh

/-- The actual even trace moment of the random-centered Schur polynomial
kernel. This is not centering by beta*P0 and is not the vertical theorem. -/
theorem abs_integral_schurRandomCenteredInverse_even_trace_le
    (d m q L : ℕ) (hq : 0 < q)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤γ) (hγ1 : γ≤3/4)
    (hsmall : (2 : ℝ)^172668*(endpointTerminalPool (2*q) (4*(2*q)*(L+1)))^322/(d : ℝ) ≤1/2) :
    |∫v : Fin m→ Fin d→ℝ,
      ((schurRandomCenteredKernel v (mpInversePolynomial γ L))^(2*q)).trace
        ∂gaussianSample d m| ≤
      2*(d : ℝ)^((1 : ℤ)-(q : ℤ))*((2 : ℝ)^6715*((2*q : ℕ) : ℝ)^2)^(2*q) := by
  have hh := abs_integral_schurRandomCenteredInverseProduct_trace_le (j:=2*q)
    d m q L (by omega) rfl hd hm hcal hγ hγ1 hsmall
  simpa only [List.ofFn_const,List.prod_replicate] using hh

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end
