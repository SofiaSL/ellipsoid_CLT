import graph.root.pair_extension_sum
import graph.vertical.root.pair.sample_wick

/-!
# Survival

This module collects the following parts, each in its own section:

- `norm_response`: The actual root-pair response after summing both new coordinates
- `survival`: A retained root-pair h2 has an actual external mate
-/

/-! ## `norm_response` -/

section

/-! # The actual root-pair response after summing both new coordinates

All original source rows, source-coordinate injections and coefficients
remain literal. Only the two higher-Hermite root coordinates have been
summed. Their signed factor is the exact complementary sample-norm
polynomial, including its finite exclusion constant.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open PairLinearization VerticalRepeatedRowSplit InitialWrapHermite

noncomputable def rootPairComplementFactor {n d : ℕ} (x : Fin d → ℝ)
    (c : Fin n ↪ Fin d) : ℝ :=
  (∑ a : ↥(Set.range c)ᶜ, x a.val^2)^2-
    (∑ a : ↥(Set.range c)ᶜ, x a.val^4)-
    ((d-n : ℕ) : ℝ)*(((d-n : ℕ) : ℝ)-1)/(d : ℝ)^2

noncomputable def rootPairFreshScalar {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares+1) ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) : ℝ :=
  v (S 0) (c 0)*v (S 0) (c 1)*τ.toShape.labelingWeight v (Fin.Embedding.tail S) c

 theorem rootPairScalar_eq_freshScalar {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares+1) ↪ Fin m)
    (C : Fin (τ.interior+4) ↪ Fin d) :
    rootPairScalar τ v S C=
      pairRemainder d (v (S 0) (C 0)) (v (S 0) (C 1))*
        rootPairFreshScalar τ v S (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  have h0 : (Fin.Embedding.tail (Fin.Embedding.tail C)) 0=C 2 := by
    apply congrArg C
    apply Fin.ext
    change 0+1+1=2%(τ.interior+4)
    rw [Nat.mod_eq_of_lt (by omega : 2 < τ.interior+4)]
  have h1 : (Fin.Embedding.tail (Fin.Embedding.tail C)) 1=C 3 := by
    apply congrArg C
    apply Fin.ext
    change (1%(τ.interior+2))+1+1=3%(τ.interior+4)
    rw [Nat.mod_eq_of_lt (by omega : 1 < τ.interior+2),
      Nat.mod_eq_of_lt (by omega : 3 < τ.interior+4)]
  unfold rootPairScalar rootPairFreshScalar
  rw [h0,h1]
  simp only [mul_assoc]
  congr 3

 theorem rootPairScalar_sum_eq_complement_response {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares+1) ↪ Fin m) :
    (∑ C : Fin (τ.interior+4) ↪ Fin d, rootPairScalar τ v S C)=
      ∑ c : Fin (τ.interior+2) ↪ Fin d,
        rootPairComplementFactor (v (S 0)) c * rootPairFreshScalar τ v S c := by
  simp only [rootPairScalar_eq_freshScalar]
  exact sum_root_pair_extensions (v (S 0)) (rootPairFreshScalar τ v S)

 theorem rootPairSampleWeight_eq_complement_response {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootPairSampleWeight τ v=
      ∑ S : Fin (τ.squares+1) ↪ Fin m,
        (∑ c : Fin (τ.interior+2) ↪ Fin d,
          rootPairComplementFactor (v (S 0)) c * rootPairFreshScalar τ v S c) •
            Pi.single (S 0) 1 := by
  unfold rootPairSampleWeight
  apply Finset.sum_congr rfl
  intro S _
  rw [rootPairScalar_sum_eq_complement_response]

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `survival` -/

section

/-! # A retained root-pair h2 has an actual external mate

An injective original source has no occurrence at the repeated root sample.
Among the other root factors at most one h1 slot can share its retained h2
coordinate. Two h2 slots therefore cannot both be paired inside the copy.
Every mate and factor color here is the original numeric Wick witness.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open InitialWrapHermite

variable {B : Type*} {d m : ℕ}

def highPort (k : Fin 3) : Fin 6:=if k=2 then 3 else 2

theorem highPort_degree (k : Fin 3) : extraDegree k (highPort k)=2 := by
  fin_cases k <;> rfl

def markedSlot (τ : B→ FramedShape) (k : B→ Fin 3) (b : B) (r : Fin 2) :
    GlobalSlots (productDegree τ k) :=
  ⟨⟨b,Sum.inr (highPort (k b))⟩,⟨r.val,by
    change r.val< extraDegree (k b) (highPort (k b))
    rw [highPort_degree]
    exact r.isLt⟩⟩

private theorem extraCoordinate_fst (τ : FramedShape)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d)
    (i j : Fin d) (u : Fin 6) : (extraCoordinate τ S C i j u).1=S 0 := by
  fin_cases u <;> rfl

private theorem compatible_other_port_lt_two (τ : FramedShape) (k : Fin 3)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d)
    (i j : Fin d) (v : Fin 6) (hne : v≠highPort k)
    (hc : extraCoordinate τ S C i j v=extraCoordinate τ S C i j (highPort k)) :
    v.val<2 := by
  have h:=congrArg Prod.snd hc
  fin_cases k <;> fin_cases v <;>
    simp_all [highPort,extraCoordinate,C.injective.eq_iff]
  all_goals
    have hh:=congrArg Fin.val hc
    norm_num at hh
    simp only [Nat.mod_eq_of_lt (show 2<τ.interior+4 by omega),
      Nat.mod_eq_of_lt (show 3<τ.interior+4 by omega)] at hh
    omega

private theorem low_ports_eq_of_coordinate (τ : FramedShape)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d)
    (i j : Fin d) (hij : i≠j) (v w : Fin 6) (hv : v.val<2) (hw : w.val<2)
    (hc : extraCoordinate τ S C i j v=extraCoordinate τ S C i j w) : v=w := by
  have h:=congrArg Prod.snd hc
  fin_cases v <;> fin_cases w <;> simp_all [extraCoordinate]

private theorem low_port_degree (k : Fin 3) (v : Fin 6) (hv : v.val<2) :
    extraDegree k v=1 := by
  fin_cases v <;> simp_all [extraDegree]

private theorem same_copy_mate_is_low_port (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (b : B) (r : Fin 2)
    (hcopy : (W.val.val (markedSlot τ k b r)).1.1=b) :
    ∃v : Fin 6,∃z : Fin (extraDegree (k b) v),
      W.val.val (markedSlot τ k b r)=⟨⟨b,Sum.inr v⟩,z⟩ ∧ v.val<2 := by
  have hcoord:=W.property (markedSlot τ k b r)
  have hcolor:=W.val.property.2 (markedSlot τ k b r)
  rcases hm : W.val.val (markedSlot τ k b r) with ⟨⟨b',f⟩,z⟩
  rw [hm] at hcopy hcoord hcolor
  change b'=b at hcopy
  subst b'
  cases f with
  | inl x=>
    have hs : (S b) x.1.succ=(S b) 0 := by
      have h:=congrArg Prod.fst hcoord
      change Fin.Embedding.tail (S b) x.1=(extraCoordinate (τ b) (S b) (C b)
        (i b) (j b) (highPort (k b))).1 at h
      rw [extraCoordinate_fst] at h
      change (S b) x.1.succ=(S b) 0 at h
      exact h
    have h:=congrArg Fin.val ((S b).injective hs)
    change x.1.val+1=0 at h
    omega
  | inr v=>
    have hv : v≠highPort (k b) := by
      intro hh
      subst v
      exact hcolor rfl
    have hc : extraCoordinate (τ b) (S b) (C b) (i b) (j b) v=
        extraCoordinate (τ b) (S b) (C b) (i b) (j b) (highPort (k b)) := hcoord
    exact ⟨v,z,rfl,compatible_other_port_lt_two (τ b) (k b) (S b) (C b) (i b) (j b) v hv hc⟩

/-- A higher-Hermite root-pair slot has a genuine mate outside its copy.
Neither graph minimality nor a source grammar is assumed. -/
theorem root_pair_has_external_marked_slot (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (b : B) (hij : i b≠j b) :
    ∃r : Fin 2,(W.val.val (markedSlot τ k b r)).1.1≠b := by
  by_contra h
  push Not at h
  obtain ⟨v,z,hv,hvlt⟩:=same_copy_mate_is_low_port τ k S C i j W b 0 (h 0)
  obtain ⟨w,z',hw,hwlt⟩:=same_copy_mate_is_low_port τ k S C i j W b 1 (h 1)
  have hc0:=W.property (markedSlot τ k b 0)
  have hc1:=W.property (markedSlot τ k b 1)
  rw [hv] at hc0
  rw [hw] at hc1
  change extraCoordinate (τ b) (S b) (C b) (i b) (j b) v=
    extraCoordinate (τ b) (S b) (C b) (i b) (j b) (highPort (k b)) at hc0
  change extraCoordinate (τ b) (S b) (C b) (i b) (j b) w=
    extraCoordinate (τ b) (S b) (C b) (i b) (j b) (highPort (k b)) at hc1
  have hvw:=low_ports_eq_of_coordinate (τ b) (S b) (C b) (i b) (j b) hij v w hvlt hwlt
    (hc0.trans hc1.symm)
  subst w
  have hdeg:=low_port_degree (k b) v hvlt
  have hz : z=z' := by
    apply Fin.ext
    have hz0:=lt_of_lt_of_eq z.isLt hdeg
    have hz1:=lt_of_lt_of_eq z'.isLt hdeg
    omega
  cases hz
  have hsame : W.val.val (markedSlot τ k b 0)=W.val.val (markedSlot τ k b 1):=hv.trans hw.symm
  have hslot:=(W.val.val).injective hsame
  have hh:=congrArg (fun x : GlobalSlots (productDegree τ k)=>x.2.val) hslot
  change (0 : ℕ)=1 at hh
  omega

/-- The actual repeated root sample is represented in another copy. -/
theorem root_pair_sample_occurs_externally (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (b : B) (hij : i b≠j b) :
    ∃x : GlobalSlots (productDegree τ k),
      (productCoordinate τ S C i j x.1).1=S b 0 ∧ x.1.1≠b := by
  obtain ⟨r,hr⟩:=root_pair_has_external_marked_slot τ k S C i j W b hij
  refine ⟨W.val.val (markedSlot τ k b r),?_,hr⟩
  have h:=congrArg Prod.fst (W.property (markedSlot τ k b r))
  exact h.trans (extraCoordinate_fst (τ b) (S b) (C b) (i b) (j b) _)

end EllipsoidFitting.Graph.VerticalRootPairWick

end
