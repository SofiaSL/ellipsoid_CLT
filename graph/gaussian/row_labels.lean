import graph.gaussian.fourier

/-! # Labels retained after deleting one Gaussian sample row -/

open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
variable {d m n k : ℕ}

/-- Delete the specified sample row, with its literal order-preserving labels. -/
def deleteRow (r : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun j => v (r.succAbove j)

/-- Embeddings using only the prescribed inactive rows factor through their enumeration. -/
noncomputable def passiveEmbeddingEquiv (e : Fin n ↪ Fin m)
    (b : Fin m → Bool) (he : ∀i,b i=false ↔ i∈Set.range e) :
    (Fin k ↪ Fin n) ≃ {s : Fin k ↪ Fin m // ∀i,b (s i)=false} where
  toFun s := ⟨s.trans e,fun i=>(he _).mpr ⟨s i,rfl⟩⟩
  invFun s := ⟨fun i=>(Equiv.ofInjective e e.injective).symm
    ⟨s.val i,(he _).mp (s.property i)⟩,by
      intro i j hij
      have hh := congrArg (fun t=>((Equiv.ofInjective e e.injective) t).val) hij
      apply s.val.injective
      simpa only [Equiv.apply_symm_apply] using hh⟩
  left_inv s := by
    apply Function.Embedding.ext
    intro i
    change (Equiv.ofInjective e e.injective).symm
      ((Equiv.ofInjective e e.injective) (s i))=s i
    exact (Equiv.ofInjective e e.injective).symm_apply_apply (s i)
  right_inv s := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply _)

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
