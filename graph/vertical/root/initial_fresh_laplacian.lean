import graph.vertical.initial.joint.receiver_ward
import graph.root.pair_extension_sum

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof PairLinearization
variable {d m : ℕ}

private theorem sum_except_fixed {α : Type*} [Fintype α] (F : α → ℝ) (a : α) :
    (∑b : α,if a=b then 0 else F a)=((Fintype.card α-1 : ℕ) : ℝ)*F a := by
  have he : (Finset.univ : Finset α).filter (fun b=>¬a=b)=Finset.univ.erase a := by
    ext b
    simp [eq_comm]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero,zero_add,he,Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,nsmul_eq_mul]

/-- Both ordered marks are retained before the unused partner is counted.
The count is natural subtraction, including empty coordinate pools. -/
theorem sum_two_fresh_marks {α : Type*} [Fintype α] (F : α → ℝ) :
    (∑e : Fin 2 ↪ α,(F (e 0)+F (e 1)))=
      2*((Fintype.card α-1 : ℕ) : ℝ)*∑a : α,F a := by
  have hs : (∑a : α,∑b : α,if a=b then 0 else F b)=
      ∑a : α,∑b : α,if a=b then 0 else F a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [eq_comm]
  have h0 : (∑e : Fin 2 ↪ α,F (e 0))=
      ((Fintype.card α-1 : ℕ) : ℝ)*∑a : α,F a := by
    rw [sum_twoCoordinateEmbeddings (fun a _=>F a)]
    simp_rw [sum_except_fixed]
    rw [←Finset.mul_sum]
  have h1 : (∑e : Fin 2 ↪ α,F (e 1))=
      ((Fintype.card α-1 : ℕ) : ℝ)*∑a : α,F a := by
    rw [sum_twoCoordinateEmbeddings (fun _ b=>F b),hs]
    simp_rw [sum_except_fixed]
    rw [←Finset.mul_sum]
  rw [Finset.sum_add_distrib,h0,h1]
  ring

/-- The original old-column injection survives the two-mark reindexing.
Only the unused fresh partner is summed out. -/
theorem sum_root_two_fresh_marks (n d : ℕ) (F : (Fin n ↪ Fin d) → Fin d → ℝ) :
    (∑C : Fin (n+2) ↪ Fin d,
      (F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 0)+
      F (Fin.Embedding.tail (Fin.Embedding.tail C)) (C 1)))=
      2*((d-n-1 : ℕ) : ℝ)*
        ∑c : Fin n ↪ Fin d,∑a : ↥(Set.range c)ᶜ,F c a.val := by
  calc
    _=∑p : Σ c : Fin n ↪ Fin d,Fin 2 ↪ ↥(Set.range c)ᶜ,
        (F p.1 (p.2 0).val+F p.1 (p.2 1).val) := by
      apply Fintype.sum_equiv (rootTwoExtensionEquiv n d)
      intro C
      rw [rootTwoExtensionEquiv_zero,rootTwoExtensionEquiv_one,rootTwoExtensionEquiv_source]
    _=∑c : Fin n ↪ Fin d,
        2*((Fintype.card ↥(Set.range c)ᶜ-1 : ℕ) : ℝ)*
          ∑a : ↥(Set.range c)ᶜ,F c a.val := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      exact sum_two_fresh_marks (fun a : ↥(Set.range c)ᶜ=>F c a.val)
    _=_ := by
      simp only [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin]
      rw [←Finset.mul_sum]

noncomputable def rootInitialOldBasePolynomial (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) : SamplePoly d m :=
  MvPolynomial.X (S 0,c 0)*MvPolynomial.X (S 0,c 1)*
    sourceLabelPolynomial τ (Fin.Embedding.tail S) c

theorem rootSingleBasePolynomial_eq_old_base (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d) :
    rootSingleBasePolynomial τ S C=
      rootInitialOldBasePolynomial τ S (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  have h0 : (Fin.Embedding.tail (Fin.Embedding.tail C)) 0=C 2 := by
    apply congrArg C
    apply Fin.ext
    change 2=2%(τ.interior+4)
    rw [Nat.mod_eq_of_lt (by omega)]
  have h1 : (Fin.Embedding.tail (Fin.Embedding.tail C)) 1=C 3 := by
    apply congrArg C
    apply Fin.ext
    change 3=3%(τ.interior+4)
    rw [Nat.mod_eq_of_lt (by omega)]
  simp only [rootSingleBasePolynomial,rootInitialOldBasePolynomial,h0,h1]

/-- Two actual fresh-Hermite marks become a fresh-column Laplacian with
exact factor2*(d-oldColumns-1), not a root-return falling factorial. -/
theorem sum_rootSingle_mark_derivatives_eq_fresh_laplacian (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (R : SamplePoly d m) :
    (∑C : Fin (τ.interior+4) ↪ Fin d,
      (expectation d m (rootSingleBasePolynomial τ S C*
        MvPolynomial.pderiv (S 0,C 0) (MvPolynomial.pderiv (S 0,C 0) R))+
       expectation d m (rootSingleBasePolynomial τ S C*
        MvPolynomial.pderiv (S 0,C 1) (MvPolynomial.pderiv (S 0,C 1) R))))=
      2*((d-(τ.interior+2)-1 : ℕ) : ℝ)*
        ∑c : Fin (τ.interior+2) ↪ Fin d,∑a : ↥(Set.range c)ᶜ,
          expectation d m (rootInitialOldBasePolynomial τ S c*
            MvPolynomial.pderiv (S 0,a.val) (MvPolynomial.pderiv (S 0,a.val) R)) := by
  have hh:=sum_root_two_fresh_marks (τ.interior+2) d
    (fun c a=>expectation d m (rootInitialOldBasePolynomial τ S c*
      MvPolynomial.pderiv (S 0,a) (MvPolynomial.pderiv (S 0,a) R)))
  simpa only [Nat.add_assoc,show 2+2=4 by omega,rootSingleBasePolynomial_eq_old_base] using hh

/-- The exact natural finite-exclusion factor remains inside each original
signed source coefficient. The complete receiver and outer contacts stay
inside the fresh-column second derivatives. -/
noncomputable def initialRootFreshLaplacianWard (H : FramedCombination) (p : ℝ[X])
    (ij : Fin d×Fin d) (Q : SamplePoly d m) : ℝ :=
  ∑ab : Fin d×Fin d,∑τ∈H.support,H τ*(if ab.1=ab.2 then 0 else
    2*((d-(τ.interior+2)-1 : ℕ) : ℝ)*(d : ℝ)⁻¹^3*
      ∑S : Fin (τ.squares+1) ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,∑a : ↥(Set.range c)ᶜ,
        expectation d m (rootInitialOldBasePolynomial τ S c*
          MvPolynomial.pderiv (S 0,a.val) (MvPolynomial.pderiv (S 0,a.val)
            (MvPolynomial.X (S 0,ab.1)*MvPolynomial.X (S 0,ab.2)*
              (actualConstraintReceiverPolynomial p ij ab*Q)))))

theorem initialRootReceiverWard_eq_fresh_laplacian (H : FramedCombination) (p : ℝ[X])
    (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    initialRootReceiverWard H p ij Q=initialRootFreshLaplacianWard H p ij Q := by
  unfold initialRootReceiverWard initialRootFreshLaplacianWard
  apply Finset.sum_congr rfl
  intro ab _
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  split_ifs
  · rfl
  · simp_rw [sum_rootSingle_mark_derivatives_eq_fresh_laplacian]
    rw [←Finset.mul_sum]
    ring

/-- The literal actual root initial response at any finite polynomial
cutoff has the same exact fresh-column Laplacian Ward identity. -/
theorem integral_actual_initialRoot_response_eq_fresh_laplacian (H : FramedCombination)
    (p : ℝ[X]) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,
      aeval (WrapTelescope.offdiagLiftConstraint v) p (VerticalLongNormalOccupied.rootSingleCombinedInitial H v)
        ij.1 ij.2*MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      initialRootFreshLaplacianWard H p ij Q := by
  rw [integral_actual_initialRoot_response_mul_test,initialRootReceiverWard_eq_fresh_laplacian]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
