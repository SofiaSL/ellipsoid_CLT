import graph.polynomial.vertical.initial
import graph.polynomial.horizontal.profile
import graph.low
import graph.vertical.initial.trace.moment

/-!
# Initial expansion

This module collects the following parts, each in its own section:

- `initial_normalization`: The normalized contribution of an actual marked vertical witness
- `initial_profiles`: Literal four-source pin membership, placements, and exceptional tables
- `initial_budget`: Summing the exceptional profiles of the four initial rooted wraps
- `initial_cover`: Canonical sparse profiles for the actual rooted labels
- `initial_labels`: Reconstructing the original four source words and all root labels
- `initial_expansion`: Expansion of the one-arity initial operator into actual rooted labels
-/

/-! ## `initial_normalization` -/

section

/-! # The normalized contribution of an actual marked vertical witness -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport BipartiteShape
variable {K d m : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
variable (hshape : ∀ b,ProfileShape (τ b))
variable (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)

private theorem sourceFactorial_product (b : Fin K) :
    (∏ q : Coord p,(sourceFrequency p k q b).factorial) =
      ∏ a : Fin (τ b).squares, ∏ c : Fin ((τ b).interior+2), ((τ b).edge a c).factorial := by
  rw [Fintype.prod_prod_type]
  symm
  apply Fintype.prod_of_injective (sourceRow p b) (sourceRow_injective p b)
  · intro r hr
    apply Finset.prod_eq_one
    intro c _
    have hf : sourceFrequency p k (r,c) b=0 := by_contra (fun hn =>
      hr ((rowGroups_mem p).mp (sourceFrequency_active p k (r,c) b hn).1))
    rw [hf];rfl
  · intro a
    apply Fintype.prod_of_injective (sourceCol p b) (sourceCol_injective p b)
    · intro c hc
      have hf : sourceFrequency p k (sourceRow p b a,c) b = 0 := by_contra (fun hn =>
        hc ((colGroups_mem p).mp (sourceFrequency_active p k (sourceRow p b a,c) b hn).2))
      rw [hf];rfl
    · intro c
      rw [sourceFrequency_placed]

theorem source_fourier_weight (b : Fin K) :
    fourierWeight (sourceTable p hshape rs cs b) =
      ((∏ q : Coord p, (sourceFrequency p k q b).factorial : ℕ) : ℝ) * (d:ℝ)⁻¹^(4*(τ b).squares) := by
  have hw : fourierWeight (sourceTable p hshape rs cs b) = (τ b).toShape.hermiteNorm d :=
    fourierWeight_placedIndex (τ b).toShape _ (rowPlacement p rs b) (colPlacement p cs b)
  rw [hw,hermiteNorm_eq_factorial_mul_pow,sourceFactorial_product]
  have hrow (a : Fin (τ b).squares) : ∑ c : Fin ((τ b).interior+2), (τ b).edge a c = 4 :=
    ProfileShape.rows (hshape b) a a.isLt
  change (∏ a : Fin (τ b).squares, ∏ c : Fin ((τ b).interior+2), _) *
    (1/(d:ℝ))^(∑ a : Fin (τ b).squares, ∑ c : Fin ((τ b).interior+2), (τ b).edge a c) = _
  simp only [hrow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_prod,one_div]
  rw [Nat.mul_comm]
  rfl

/-- The full colored pairing count, with all coordinate-variance factors,
is dominated by the four source Fourier weights times a pinned-incidence
constant and the explicit d⁻² per new wrap. -/
theorem normalized_pairing (hK : 2 ≤ K) (W : Pairing p k) (hm : AllSectorMarked p k) :
    (Nat.card (Pairing p k):ℝ) * (d:ℝ)⁻¹^(2*∑ b,((τ b).squares+1)) ≤
      ((8*K:ℕ):ℝ)^(4*pinnedRows p+4*K) * (∏ b,Real.sqrt (fourierWeight (sourceTable p hshape rs cs b))) *
        (d:ℝ)⁻¹^(2*K) := by
  let A := ((8*K:ℕ):ℝ)^(4*pinnedRows p+4*K)
  let S := ∑ b,(τ b).squares
  have hsum : (∑ b,((τ b).squares+1))=S+K := by simp [S,Finset.sum_add_distrib]
  have hfour : (∏ b, Real.sqrt (fourierWeight (sourceTable p hshape rs cs b)))^2 =
      ((∏ q, ∏ b,(sourceFrequency p k q b).factorial : ℕ):ℝ) * (d:ℝ)⁻¹^(4*S) := by
    rw [←Finset.prod_pow]
    simp_rw [Real.sq_sqrt (fourierWeight_nonneg _),source_fourier_weight p k hshape rs cs]
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,←Finset.mul_sum]
    simp only [Nat.cast_prod]
    rw [Finset.prod_comm (f := fun b q => ((sourceFrequency p k q b).factorial : ℝ))]
  have hn : (Nat.card (Pairing p k):ℝ) * (d:ℝ)⁻¹^(2*S) ≤
      A * ∏ b,Real.sqrt (fourierWeight (sourceTable p hshape rs cs b)) := by
    apply (sq_le_sq₀ (by positivity) (by dsimp only [A]; positivity)).mp
    rw [mul_pow,mul_pow,hfour,←pow_mul,show (2*S)*2=4*S by omega,mul_left_comm]
    dsimp only [A]
    rw [←pow_mul,Nat.mul_comm (4*pinnedRows p+4*K) 2]
    have hB : (Nat.card (Pairing p k):ℝ)^2 ≤ ((8*K:ℕ):ℝ)^(2*(4*pinnedRows p+4*K)) *
        ((∏ q, ∏ b,(sourceFrequency p k q b).factorial : ℕ):ℝ) := by
      exact_mod_cast pairing_fourier_bound p k hK W hshape hm
    nlinarith only [mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (d:ℝ)⁻¹^(4*S))]
  rw [hsum,Nat.mul_add,pow_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_profiles` -/

section

/-! # Literal four-source pin membership, placements, and exceptional tables -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport HorizontalPins
abbrev Membership (r c : ℕ) := (Fin r → Finset (Fin 4)) × (Fin c → Finset (Fin 4))
abbrev Row {r c : ℕ} (M : Membership r c) (u : Fin 4) := {i // u∈M.1 i}
abbrev Col {r c : ℕ} (M : Membership r c) (u : Fin 4) := {i // u∈M.2 i}
abbrev Tables {r c : ℕ} (M : Membership r c) := ∀ u, Col M u → ProfileColumn (Row M u)

noncomputable def rowPin {r c m : ℕ} (M : Membership r c) (rs : Fin r ↪ Fin m) (u : Fin 4) :
    Fin (Fintype.card (Row M u)) ↪ Fin m :=
  ((Fintype.equivFin (Row M u)).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans rs
noncomputable def colPin {r c d : ℕ} (M : Membership r c) (cs : Fin c ↪ Fin d) (u : Fin 4) :
    Fin (Fintype.card (Col M u)) ↪ Fin d :=
  ((Fintype.equivFin (Col M u)).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans cs

noncomputable def placeTables {r c m d : ℕ} (M : Membership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d)
    (T : Tables M) (u : Fin 4) : FourierIndex d m :=
  fun x y => if hx : ∃ i : Row M u, rs i.val=x then
    if hy : ∃ j : Col M u, cs j.val=y then (T u hy.choose).val hx.choose else 0
  else 0

theorem membership_card (r c : ℕ) : Nat.card (Membership r c) = 16^(r+c) := by
  simp [Membership,Nat.card_eq_fintype_card,pow_add]

theorem tables_card {r c : ℕ} (M : Membership r c) :
    Nat.card (Tables M) ≤ ∏ u,(Fintype.card (Row M u)+1)^(2*Fintype.card (Col M u)) := by
  rw [Nat.card_pi]
  apply Finset.prod_le_prod
  intro u _
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=Col M u),pow_mul]
  exact Nat.pow_le_pow_left (profileColumn_card _) _

noncomputable def enumerate {α : Type} (s : Finset α) : Fin s.card ↪ α :=
  ((Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem enumerate_mem {α : Type} (s : Finset α) (i : Fin s.card) : enumerate s i∈s :=
  (((Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))).symm i).property

theorem enumerate_image {α : Type} (s : Finset α) : Finset.univ.map (enumerate s)=s := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact enumerate_mem s i
  · intro hx
    let e := (Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))
    exact Finset.mem_map.mpr ⟨e ⟨x,hx⟩,Finset.mem_univ _,congrArg Subtype.val (e.symm_apply_apply _)⟩

private theorem filtered_enumeration {α : Type} {n : ℕ} (e : Fin n ↪ α) (A : Finset α)
    (he : Finset.univ.map e=A) (G : α → Finset (Fin 4)) (g : Fin n → Finset (Fin 4))
    (hg : ∀ i, g i=G (e i)) (u : Fin 4) :
    let B := {i // u∈g i}
    let E := ((Fintype.equivFin B).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans e
    Finset.univ.map E = A.filter (fun a => u∈G a) := by
  intro B E
  ext x
  simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter]
  constructor
  · rintro ⟨i,rfl⟩
    let j := (Fintype.equivFin B).symm i
    refine ⟨?_,(hg j.val) ▸ j.property⟩
    rw [←he]
    exact Finset.mem_map_of_mem e (Finset.mem_univ j.val)
  · rintro ⟨hx,hu⟩
    rw [←he] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    let j : B := ⟨i,(hg i).symm ▸ hu⟩
    exact ⟨Fintype.equivFin B j,congrArg (fun z : B => e z.val) ((Fintype.equivFin B).symm_apply_apply j)⟩

variable {d m : ℕ} {τ : Fin 4 → FramedShape} (p : Pattern τ)
variable (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)

/-- The physical numbers of the actual globally pinned classes. -/
noncomputable def rootRowPlacement := (enumerate (rowPins p)).trans rs
noncomputable def rootColPlacement := (enumerate (colPins p)).trans cs
noncomputable def actualMembership : Membership (rowPins p).card (colPins p).card :=
  (fun i => rowGroups p (enumerate (rowPins p) i),fun i => colGroups p (enumerate (colPins p) i))

theorem actual_rows_map (u : Fin 4) :
    Finset.univ.map (rowPin (actualMembership p) (rootRowPlacement p rs) u) = localRows p rs u := by
  have he : Finset.univ.map (rootRowPlacement p rs) = (rowPins p).map rs := by
    exact (Finset.map_map _ _ _).symm.trans (congrArg (Finset.map rs) (enumerate_image (rowPins p)))
  exact filtered_enumeration (rootRowPlacement p rs) _ he (rowsAt p rs) (fun i => rowGroups p (enumerate (rowPins p) i))
    (fun i => (rowsAt_on p rs _).symm) u

theorem actual_cols_map (u : Fin 4) :
    Finset.univ.map (colPin (actualMembership p) (rootColPlacement p cs) u) = localCols p cs u := by
  have he : Finset.univ.map (rootColPlacement p cs) = (colPins p).map cs := by
    exact (Finset.map_map _ _ _).symm.trans (congrArg (Finset.map cs) (enumerate_image (colPins p)))
  exact filtered_enumeration (rootColPlacement p cs) _ he (colsAt p cs) (fun i => colGroups p (enumerate (colPins p) i))
    (fun i => (colsAt_on p cs _).symm) u

private theorem incidence_sum_enum {α : Type} (A : Finset α) (G : α → Finset (Fin 4)) :
    (∑ u : Fin 4, Fintype.card {i // u∈G (enumerate A i)}) = ∑ x∈A,(G x).card := by
  simp only [Fintype.card_subtype,Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [←Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  symm
  calc
    _ = ∑ x ∈ Finset.univ.map (enumerate A), (G x).card := by rw [enumerate_image]
    _ = _ := Finset.sum_map ..

theorem actual_rows_sum :
    (∑ u,Fintype.card (Row (actualMembership p) u)) = pinnedRows p :=
  incidence_sum_enum (rowPins p) (rowGroups p)

theorem actual_cols_sum :
    (∑ u,Fintype.card (Col (actualMembership p) u)) = pinnedCols p :=
  incidence_sum_enum (colPins p) (colGroups p)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_budget` -/

section

/-! # Summing the exceptional profiles of the four initial rooted wraps -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open HorizontalPins

def InitialProfileValid {r c : ℕ} (N z : ℕ) (M : Membership r c) : Prop :=
  let R := fun u => Fintype.card (Row M u)
  let C := fun u => Fintype.card (Col M u)
  2*(∑u,R u)+(∑u,C u)+14=4*r+2*c+2*z ∧
  2*(∑u,R u)+(∑u,C u)≤6*z+102 ∧ (∀u,R u≤ N) ∧ ∀u,C u≤ N

noncomputable def initialProfilePrice (d m N r c : ℕ) (M : Membership r c) : ℝ :=
  (Nat.card (Tables M):ℝ)*(r:ℝ)^4*(c:ℝ)^8*(m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*
  32^(4*(∑u,Fintype.card (Row M u))+16)*(d:ℝ)⁻¹^8*
  Real.sqrt (∏u,sourceSquare 4 d m N (Fintype.card (Row M u)) (Fintype.card (Col M u)))

private theorem desc_half (x a : ℕ) (ha : 2*a≤ x) : x^a≤2^a*x.descFactorial a := by
  calc
    _ ≤ (2*(x+1-a))^a := Nat.pow_le_pow_left (by omega) _
    _ = 2^a*(x+1-a)^a := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial x a)

private theorem square_bound {d m N a b : ℕ} (hm : d^2≤8*m) (ha : 2*a≤ m) (hb : 2*b≤ d) :
    sourceSquare 4 d m N a b*(d:ℝ)^(2*a+b) ≤
      2^(4+16*a+7*b)*(N:ℝ)^(a+b+2)*d := by
  have hA := desc_half m a ha
  have hB := desc_half d b hb
  have hD : d^(2*a+b) ≤ (16^a*2^b)*(m.descFactorial a*d.descFactorial b) := by
    have hh : (d^2)^a ≤ 8^a*(2^a*m.descFactorial a) := by
      apply (Nat.pow_le_pow_left hm a).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ hA
    rw [pow_add,pow_mul]
    apply (Nat.mul_le_mul hh hB).trans_eq
    rw [show 16^a=8^a*2^a by rw [←mul_pow];rfl]
    ring
  have hp : (0:ℝ)<(m.descFactorial a:ℝ)*(d.descFactorial b:ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega : a≤ m)) (Nat.descFactorial_pos.mpr (by omega : b≤ d))
  have hDR : (d:ℝ)^(2*a+b) ≤ ((16:ℝ)^a*2^b)*((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by exact_mod_cast hD
  have hratio := (div_le_iff₀ hp).mpr hDR
  let U := (4:ℝ)^(1+4*a+2*b)*(N:ℝ)^(a+b+2)*(2*d)
  calc
    _ = U*((d:ℝ)^(2*a+b)/((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ))) := by unfold U sourceSquare;push_cast;ring
    _ ≤ U*((16:ℝ)^a*2^b) := mul_le_mul_of_nonneg_left hratio (by dsimp [U]; positivity)
    _ = 2^(3+12*a+5*b)*(N:ℝ)^(a+b+2)*d := by
      unfold U
      rw [show (4:ℝ)=2^2 by norm_num,show (16:ℝ)=2^4 by norm_num,←pow_mul,←pow_mul,
        show 3+12*a+5*b=2*(1+4*a+2*b)+4*a+b+1 by omega]
      simp only [pow_add,pow_one]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)) (by positivity)) (by positivity)

private theorem prod_square {d m N : ℕ} (R C : Fin 4 → ℕ) (hm : d^2≤8*m)
    (hr : ∀ u,2*R u≤ m) (hc : ∀u,2*C u≤ d) :
    (∏u,sourceSquare 4 d m N (R u) (C u)) * (d:ℝ)^(2*(∑u,R u)+(∑u,C u)) ≤
      2^(16+16*(∑u,R u)+7*(∑u,C u))*(N:ℝ)^((∑u,R u)+(∑u,C u)+8)*d^4 := by
  have hh := Finset.prod_le_prod₀ (s:=Finset.univ) (fun u _ => by unfold sourceSquare;positivity)
    (fun u _ => square_bound (N:=N) hm (hr u) (hc u))
  simpa only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.prod_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_assoc,show 4*4=16 by decide,show 4*2=8 by decide] using hh

private theorem choices (z : ℕ) : 2*z+59≤64^(z+1) := by
  induction z with
  | zero => decide
  | succ z ih => rw [pow_succ];omega

private def degreeExponent (z : ℕ) := if z≤60 then 3*z+55 else 15*z+259

private theorem table_bound {N r c z : ℕ} (M : Membership r c) (hN : 1≤ N) (hr : r≤2*z+58)
    (hR : ∀u,Fintype.card (Row M u)≤ N) :
    (Nat.card (Tables M):ℝ) ≤
      (256:ℝ)^(2*∑u,Fintype.card (Col M u))*(N:ℝ)^(if z≤60 then 0 else 2*∑u,Fintype.card (Col M u)) := by
  have ha (u : Fin 4) : Fintype.card (Row M u)≤ r := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => u∈M.1 i)
  have hc := tables_card M
  by_cases hz : z≤60
  · simp only [ite_eq_left hz,pow_zero,mul_one]
    exact_mod_cast hc.trans (show (∏u,(Fintype.card (Row M u)+1)^(2*Fintype.card (Col M u))) ≤
      256^(2*∑u,Fintype.card (Col M u)) from by
        rw [Finset.mul_sum,←Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_le_prod
        intro u _
        exact Nat.pow_le_pow_left (by have := ha u;omega) _)
  · simp only [ite_eq_right hz]
    exact_mod_cast hc.trans (show (∏u,(Fintype.card (Row M u)+1)^(2*Fintype.card (Col M u))) ≤
      256^(2*∑u,Fintype.card (Col M u))*N^(2*∑u,Fintype.card (Col M u)) from by
        rw [←mul_pow,Finset.mul_sum,←Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_le_prod
        intro u _
        exact Nat.pow_le_pow_left (by have := hR u;omega) _)

private theorem profile_price_bound {d m N r c z : ℕ} (M : Membership r c)
    (hd : 1≤ d) (hN : 1≤ N) (hm : d^2≤8*m) (hm' : m≤ d^2) (hNm : 2*N≤ m) (hNd : 2*N≤ d)
    (hr : r≤2*z+58) (hc : c≤2*z+58) (hV : InitialProfileValid N z M) :
    ((2*z+59:ℕ):ℝ)^2*16^(r+c)*initialProfilePrice d m N r c M*(d:ℝ)^z ≤
      2^(10000*(z+1))*(N:ℝ)^(degreeExponent z)*d := by
  let R := fun u => Fintype.card (Row M u)
  let C := fun u => Fintype.card (Col M u)
  let t := ∑u,R u
  let s := ∑u,C u
  let j := if z≤60 then 0 else 2*s
  let L := ∏u,sourceSquare 4 d m N (R u) (C u)
  let g := ((2*z+59:ℕ):ℝ)
  let A := g^2*16^(r+c)*(Nat.card (Tables M):ℝ)*(r:ℝ)^4*(c:ℝ)^8*(m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*32^(4*t+16)
  obtain ⟨hsur,hcap,hR,hC⟩ := hV
  change 2*t+s+14=4*r+2*c+2*z at hsur
  change 2*t+s≤6*z+102 at hcap
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0≤ L := Finset.prod_nonneg fun u _ => by unfold sourceSquare;positivity
  have htab : (Nat.card (Tables M):ℝ) ≤ 256^(2*s)*(N:ℝ)^j := table_bound M hN hr hR
  have hh : g ≤ (2:ℝ)^(6*(z+1)) := by
    rw [pow_mul,show (2:ℝ)^6=64 by norm_num]
    dsimp only [g];exact_mod_cast choices z
  have hr' : (r:ℝ) ≤ (2:ℝ)^(6*(z+1)) := (show (r:ℝ)≤ g by dsimp only [g];exact_mod_cast (by omega : r≤2*z+59)).trans hh
  have hc' : (c:ℝ) ≤ (2:ℝ)^(6*(z+1)) := (show (c:ℝ)≤ g by dsimp only [g];exact_mod_cast (by omega : c≤2*z+59)).trans hh
  have hmP : (m.descFactorial r:ℝ) ≤ ((d:ℝ)^2)^r := by
    exact_mod_cast (Nat.descFactorial_le_pow m r).trans (Nat.pow_le_pow_left hm' _)
  have hdP : (d.descFactorial c:ℝ) ≤ (d:ℝ)^c := by exact_mod_cast Nat.descFactorial_le_pow d c
  let e := 6*(z+1)*2+4*(r+c)+8*(2*s)+6*(z+1)*4+6*(z+1)*8+5*(4*t+16)
  have hA : A ≤ 2^e*(N:ℝ)^j*(d:ℝ)^(2*r+c) := by
    calc
      _ ≤ ((2:ℝ)^(6*(z+1)))^2*16^(r+c)*(256^(2*s)*(N:ℝ)^j)*
          ((2:ℝ)^(6*(z+1)))^4*((2:ℝ)^(6*(z+1)))^8*((d:ℝ)^2)^r*(d:ℝ)^c*32^(4*t+16) := by
        dsimp only [A]
        gcongr
      _ = _ := by
        rw [show (16:ℝ)=2^4 by norm_num,show (256:ℝ)=2^8 by norm_num,show (32:ℝ)=2^5 by norm_num]
        dsimp only [e]
        simp only [pow_add,pow_mul]
        ring
  have hAp : 0≤ A := by dsimp only [A,g];positivity
  have hprod := prod_square (N:=N) R C hm (fun u => (Nat.mul_le_mul_left 2 (hR u)).trans hNm)
    (fun u => (Nat.mul_le_mul_left 2 (hC u)).trans hNd)
  change L*(d:ℝ)^(2*t+s) ≤ 2^(16+16*t+7*s)*(N:ℝ)^(t+s+8)*d^4 at hprod
  have hbig := mul_le_mul (pow_le_pow_left₀ hAp hA 2) hprod (by positivity) (by positivity)
  have hexp : 2*e+(16+16*t+7*s) ≤ 2*(10000*(z+1)) := by dsimp only [e];omega
  have hNexp : 2*j+(t+s+8) ≤ 2*degreeExponent z := by
    dsimp only [j,degreeExponent];split <;> omega
  have hsQ : (A*Real.sqrt L*(d:ℝ)^z)^2*(d:ℝ)^(2*t+s) ≤
      (2^(10000*(z+1))*(N:ℝ)^(degreeExponent z)*(d:ℝ)^9)^2*(d:ℝ)^(2*t+s) := by
    calc
      _ = (A^2*(L*(d:ℝ)^(2*t+s)))*(d:ℝ)^(2*z) := by rw [pow_mul' (d:ℝ) 2 z,mul_pow,mul_pow,Real.sq_sqrt hL];ring
      _ ≤ ((2^e*(N:ℝ)^j*(d:ℝ)^(2*r+c))^2*(2^(16+16*t+7*s)*(N:ℝ)^(t+s+8)*d^4))*(d:ℝ)^(2*z) :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = 2^(2*e+(16+16*t+7*s))*(N:ℝ)^(2*j+(t+s+8))*(d:ℝ)^(2*(2*r+c)+4+2*z) := by
        simp only [pow_add,pow_mul',mul_pow];ring
      _ ≤ 2^(2*(10000*(z+1)))*(N:ℝ)^(2*degreeExponent z)*(d:ℝ)^(18+(2*t+s)) := by
        rw [show 18+(2*t+s)=2*(2*r+c)+4+2*z by omega]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hexp) (pow_le_pow_right₀ hNR hNexp)
          (by positivity) (by positivity)
      _ = _ := by
        rw [pow_mul' (2:ℝ) 2 (10000*(z+1)),pow_mul' (N:ℝ) 2 (degreeExponent z),pow_add (d:ℝ) 18,
          show (d:ℝ)^18=((d:ℝ)^9)^2 by rw [←pow_mul],mul_pow,mul_pow]
        ring
  have hs := (sq_le_sq₀ (mul_nonneg (mul_nonneg hAp (Real.sqrt_nonneg _)) (by positivity))
    (by positivity)).mp ((mul_le_mul_iff_left₀ (pow_pos hd0 (2*t+s))).mp hsQ)
  apply (mul_le_mul_iff_left₀ (pow_pos hd0 8)).mp
  convert hs using 1
  · dsimp only [A,g,initialProfilePrice,L,t,R,C]
    field_simp
  · generalize (2:ℝ)^(10000*(z+1)) = a
    ring

private theorem absorb_price {d N z : ℕ} {v : ℝ} (hz : 2≤ z)
    (hvol : (N:ℝ)≤(d:ℝ)^(1/100:ℝ)) (hlarge : (2:ℝ)^10000≤(d:ℝ)^(1/420:ℝ))
    (hv : v*(d:ℝ)^z ≤ 2^(10000*(z+1))*(N:ℝ)^(degreeExponent z)*d) :
    v ≤ (d:ℝ)^(-(1/3:ℝ))*(1/2:ℝ)^(z-2) := by
  let x := (d:ℝ)^(1/300:ℝ)
  have hd1 : (1:ℝ) ≤ d := by
    by_contra hlt
    have h0 : (d:ℝ) = 0 := by
      have : d = 0 := by
        by_contra hne
        exact hlt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne)
      simp [this]
    rw [h0, Real.zero_rpow (by norm_num)] at hlarge
    exact (not_le.mpr (show (0:ℝ) < _ from by positivity)) hlarge
  have hx10 : (2:ℝ)^10000≤ x := hlarge.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
  have hx2 : (2:ℝ)≤ x := (show (2:ℝ)≤2^10000 by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 1≤10000)).trans hx10
  have hx : 1≤ x := by linarith only [hx2]
  have hxp := zero_lt_one.trans_le hx
  have hd : x^300=(d:ℝ) := by dsimp [x];rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)];norm_num
  have hxp3 : x^3=(d:ℝ)^(1/100:ℝ) := by dsimp [x];rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)];norm_num
  have hroot : x^100=(d:ℝ)^(1/3:ℝ) := by dsimp [x];rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)];norm_num
  have hd0 : (0:ℝ)< d := lt_of_lt_of_le zero_lt_one hd1
  have he : (z+1)+3*degreeExponent z+300+100+(z-2)≤300*z := by
    dsimp only [degreeExponent];split <;> omega
  have hs : v*(d:ℝ)^z*(x^100*2^(z-2)) ≤ (d:ℝ)^z := by
    calc
      _ ≤ (2^(10000*(z+1))*(N:ℝ)^(degreeExponent z)*d)*(x^100*2^(z-2)) :=
        mul_le_mul_of_nonneg_right hv (by positivity)
      _ ≤ (x^(z+1)*(x^3)^(degreeExponent z)*x^300)*(x^100*x^(z-2)) := by
        rw [pow_mul,hd]
        gcongr
        exact hvol.trans_eq hxp3.symm
      _ = x^((z+1)+3*degreeExponent z+300+100+(z-2)) := by simp only [pow_add,pow_mul,mul_assoc]
      _ ≤ x^(300*z) := pow_le_pow_right₀ hx he
      _ = _ := by rw [pow_mul,hd]
  have h := (mul_le_mul_iff_left₀ (pow_pos hd0 z)).mp (show v*(x^100*2^(z-2))*(d:ℝ)^z ≤ 1*(d:ℝ)^z by
    simpa only [one_mul,mul_right_comm v,x] using hs)
  rw [Real.rpow_neg hd0.le,←hroot,one_div,inv_pow,←mul_inv,←one_div]
  exact (le_div_iff₀ (by positivity)).mpr h

noncomputable def initialProfileStratum (d m N z : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (2*z+59), ∑ c ∈ Finset.range (2*z+59),
    ∑ M : Membership r c, if InitialProfileValid N z M then initialProfilePrice d m N r c M else 0

/-- All memberships, tables, root choices, and deficit strata are included. -/
theorem initial_profile_budget {d m N : ℕ} (hd : 1≤ d) (hN : 1≤ N)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hNm : 2*N≤ m) (hNd : 2*N≤ d)
    (hvol : (N:ℝ)≤(d:ℝ)^(1/100:ℝ)) (hlarge : (2:ℝ)^10000≤(d:ℝ)^(1/420:ℝ))
    (Z : Finset ℕ) (hZ : ∀z∈Z,2≤ z) :
    ∑ z∈Z,initialProfileStratum d m N z ≤ 2*(d:ℝ)^(-(1/3:ℝ)) := by
  apply OriginalEstimatesProof.CorePhysical.finite_low_excess_mass_le (by positivity) 2 Z hZ
  intro z hz
  let q := 2*z+59
  let F := (d:ℝ)^(-(1/3:ℝ))*(1/2:ℝ)^(z-2)
  have hq : (0:ℝ)< q := by dsimp [q];positivity
  have hF : 0≤ F := by dsimp only [F];positivity
  have hinner (r c : ℕ) (hr : r< q) (hc : c< q) :
      (∑ M : Membership r c, if InitialProfileValid N z M then initialProfilePrice d m N r c M else 0) ≤ F/(q:ℝ)^2 := by
    have hcard : (Fintype.card (Membership r c):ℝ)=16^(r+c) := by exact_mod_cast ((Nat.card_eq_fintype_card).symm.trans (membership_card r c))
    have hh (M : Membership r c) :
        (if InitialProfileValid N z M then initialProfilePrice d m N r c M else 0) ≤ (F/(q:ℝ)^2)/16^(r+c) := by
      split
      · rename_i hv
        have hb := absorb_price (hZ z hz) hvol hlarge (profile_price_bound M hd hN hm hm' hNm hNd
          (by dsimp [q] at hr;omega) (by dsimp [q] at hc;omega) hv)
        rw [le_div_iff₀ (by positivity),le_div_iff₀ (sq_pos_of_pos hq)]
        convert hb using 1
        dsimp only [q,F]
        ring
      · positivity
    apply (Finset.sum_le_sum (fun M _ => hh M)).trans_eq
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
    field_simp
  unfold initialProfileStratum
  apply (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun c hc =>
    hinner r c (Finset.mem_range.mp hr) (Finset.mem_range.mp hc)).trans_eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (q:ℝ)*((q:ℝ)*(F/(q:ℝ)^2))=F
  field_simp

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_cover` -/

section

/-! # Canonical sparse profiles for the actual rooted labels -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport HorizontalPins
variable {d m : ℕ} {τ : Fin 4 → FramedShape} (p : Pattern τ) (k : Fin 4 → Fin 5)
variable (hshape : ∀ b,ProfileShape (τ b))
variable (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)

include hshape in
theorem column_frequency_bound (u : Fin 4) (c : Quotient p.circle) :
    (∑ r : Quotient p.square, sourceFrequency p k (r,c) u) ≤ 2 := by
  by_cases hc : u∈colGroups p c
  · obtain ⟨y,rfl⟩ := (colGroups_mem p).mp hc
    have hh : (∑ a : Fin (τ u).squares, (τ u).edge a y) =
        ∑ r, sourceFrequency p k (r,sourceCol p u y) u := by
      apply Fintype.sum_of_injective (sourceRow p u) (sourceRow_injective p u)
      · intro r hr
        exact by_contra fun hh => hr ((rowGroups_mem p).mp (sourceFrequency_active p k _ u hh).1)
      · intro a
        exact (sourceFrequency_placed p k u a y).symm
    rw [←hh]
    have hs := sourceCircleSlots_card_column (τ u) y
    rw [Fintype.card_sigma,ProfileShape.cols (hshape u) y,ite_eq_left y.isLt] at hs
    simp only [Fintype.card_fin] at hs
    split at hs <;> omega
  · have hz (r) : sourceFrequency p k (r,c) u = 0 := by_contra fun hh =>
      hc (sourceFrequency_active p k _ u hh).2
    simp [hz]

noncomputable def actualTables : Tables (actualMembership p) := by
  intro u j
  let r := enumerate (rowPins p)
  let c := enumerate (colPins p)
  let E (i : Row (actualMembership p) u) :=
    sourceTable p hshape rs cs u (rs (r i.val)) (cs (c j.val))
  refine ⟨E,?_⟩
  let e : Row (actualMembership p) u ↪ Quotient p.square := (Function.Embedding.subtype _).trans r
  have HH : (∑ i : Row (actualMembership p) u, (E i).val) =
      ∑ x ∈ Finset.univ.map e, sourceFrequency p k (x,c j.val) u := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => sourceTable_on p k hshape rs cs u (r i.val,c j.val)
  exact HH.le.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Nat.zero_le _)).trans (column_frequency_bound p k hshape u (c j.val)))

theorem place_actualTables :
    placeTables (actualMembership p) (rootRowPlacement p rs) (rootColPlacement p cs) (actualTables p k hshape rs cs)
      = exceptionalTable p hshape rs cs := by
  funext u x y
  let M := actualMembership p
  let E := exceptionalTable p hshape rs cs
  have houtside (hh : x∉localRows p rs u ∨ y∉localCols p cs u) : E u x y=0 := by
    by_cases h : x∈(rowPins p).map rs ∧ y∈(colPins p).map cs
    · by_contra hn
      have ht : sourceTable p hshape rs cs u x y≠0 := by simpa only [E,exceptionalTable_on p hshape rs cs u x y h] using hn
      obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp h.1
      obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp h.2
      have ha := sourceFrequency_active p k (r,c) u
        (fun hz => ht (Fin.ext ((sourceTable_on p k hshape rs cs u (r,c)).trans hz)))
      exact hh.elim (fun hr => hr (Finset.mem_filter.mpr ⟨h.1,(rowsAt_on p rs r) ▸ ha.1⟩))
        (fun hc => hc (Finset.mem_filter.mpr ⟨h.2,(colsAt_on p cs c) ▸ ha.2⟩))
    · exact exceptionalTable_off p hshape rs cs u x y h
  unfold placeTables
  split
  next hx =>
    split
    next hy =>
      have hp : x∈(rowPins p).map rs ∧ y∈(colPins p).map cs := by
        rw [←hx.choose_spec,←hy.choose_spec]
        exact ⟨Finset.mem_map_of_mem rs (enumerate_mem _ _),Finset.mem_map_of_mem cs (enumerate_mem _ _)⟩
      change sourceTable p hshape rs cs u ((rootRowPlacement p rs) hx.choose.val) ((rootColPlacement p cs) hy.choose.val) = _
      rw [hx.choose_spec,hy.choose_spec]
      exact (exceptionalTable_on p hshape rs cs u x y hp).symm
    next hy =>
      exact (houtside (Or.inr (fun hh => by
        rw [←actual_cols_map p cs u] at hh
        obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hh
        exact hy ⟨(Fintype.equivFin (Col M u)).symm i,hi⟩))).symm
  next hx =>
    exact (houtside (Or.inl (fun hh => by
      rw [←actual_rows_map p rs u] at hh
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hh
      exact hx ⟨(Fintype.equivFin (Row M u)).symm i,hi⟩))).symm

theorem actual_profile_fits (W : Pairing p k) (hm : AllSectorMarked p k) :
    let M := actualMembership p
    let rows := rootRowPlacement p rs
    let cols := rootColPlacement p cs
    ∃ X : HorizontalNetwork.Edge (Fin 4) → FourierIndex d m,
      ∀ u, Fits (rowPin M rows) (colPin M cols) (placeTables M rows cols (actualTables p k hshape rs cs))
        (fun u => 1+4*Fintype.card (Row M u)+2*Fintype.card (Col M u)) u
        (sourceTable p hshape rs cs u) (HorizontalNetwork.row (Fin 4) X u) := by
  dsimp only
  rw [place_actualTables]
  exact actual_network_fits p k hshape rs cs (by decide) W hm _ _ (actual_rows_map p rs) (actual_cols_map p cs)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_labels` -/

section

/-! # Reconstructing the original four source words and all root labels

An actual trace labeling consists of four independent labeled horizontal
words and the four root rows and two outer columns of each copy.
The recorded symbolic root indices recover these remaining physical labels.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport HorizontalPins OriginalEstimatesProof
open Quantitative
variable {d m j : ℕ} {f : DerivationTree →₀ ℝ}

def framedWord (w : Fin j → f.support) : FramedShape :=
  FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))

abbrev Raw (f : DerivationTree →₀ ℝ) (j d m : ℕ) :=
  Σ w : Fin 4 → Fin j → f.support, Labeling (fun b => framedWord (w b)) d m

def words (x : Raw f j d m) (b : Fin 4) : HorizontalLabeledWord f j d m :=
  ⟨x.1 b,x.2.sourceRows b,x.2.sourceCircles b⟩

abbrev RootData (r c : ℕ) := (Fin 4 → Fin r) × (Fin 4 → Fin c) × (Fin 4 → Fin c)

def roots (x : Raw f j d m) : RootData m d := (x.2.rootRow,x.2.outerLeft,x.2.outerRight)

theorem words_and_roots_injective : Function.Injective (fun x : Raw f j d m => (words x, roots x)) := by
  rintro ⟨w,l⟩ ⟨v,s⟩ he
  have hw := congrArg Prod.fst he
  have hwv : w=v := funext (fun b => congrArg Sigma.fst (congrFun hw b))
  subst v
  have hr := congrArg Prod.snd he
  congr 1
  apply Labeling.ext
  · funext x
    cases x with
    | inr b => exact congrFun (congrArg Prod.fst hr) b
    | inl x =>
      obtain ⟨b,a⟩ := x
      have hl : (l.sourceRows b,l.sourceCircles b) = (s.sourceRows b,s.sourceCircles b) :=
        eq_of_heq ((Sigma.mk.inj (congrFun hw b)).2)
      exact DFunLike.congr_fun (congrArg Prod.fst hl) a
  · funext x
    obtain ⟨b,c⟩ := x
    cases c with
    | inl c =>
      have hl : (l.sourceRows b,l.sourceCircles b) = (s.sourceRows b,s.sourceCircles b) :=
        eq_of_heq ((Sigma.mk.inj (congrFun hw b)).2)
      exact DFunLike.congr_fun (congrArg Prod.snd hl) c
    | inr c =>
      fin_cases c
      · exact congrFun (congrArg (fun q : RootData m d => q.2.1) hr) b
      · exact congrFun (congrArg (fun q : RootData m d => q.2.2) hr) b

def placeRoots {r c : ℕ} (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (a : RootData r c) : RootData m d :=
  (rs ∘ a.1,cs ∘ a.2.1,cs ∘ a.2.2)

theorem rootData_card (r c : ℕ) : Nat.card (RootData r c)=r^4*c^8 := by
  simp only [RootData,Nat.card_prod,Nat.card_fun,Nat.card_fin]
  ring

theorem actual_root_data (w : Fin 4 → Fin j → f.support) (p : Pattern (fun b => framedWord (w b)))
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    ∃ a : RootData (rowPins p).card (colPins p).card,
      placeRoots (rootRowPlacement p rs) (rootColPlacement p cs) a = roots (⟨w,p.ofClassLabels rs cs⟩ : Raw f j d m) := by
  have enum {α : Type} (A : Finset α) (x : α) (hx : x∈A) : ∃ i,enumerate A i=x := by
    have he := enumerate_image A
    rw [←he] at hx
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
    exact ⟨i,hi⟩
  let l := p.ofClassLabels rs cs
  have hr (b : Fin 4) : ∃ i, rootRowPlacement p rs i=l.rootRow b := by
    let x := Quotient.mk p.square (Sum.inr b)
    obtain ⟨i,hi⟩ := enum (rowPins p) x (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
    exact ⟨i,congrArg rs hi⟩
  have hc (b : Fin 4) (t : Fin 2) : ∃ i, rootColPlacement p cs i = l.circle (outerCircle _ b t) := by
    let x := Quotient.mk p.circle (outerCircle _ b t)
    have hx : x∈rootCols p := by
      fin_cases t
      · exact Finset.mem_image.mpr ⟨(b,0),Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨(b,1),Finset.mem_univ _,rfl⟩
    obtain ⟨i,hi⟩ := enum (colPins p) x (Finset.mem_union_left _ hx)
    exact ⟨i,congrArg cs hi⟩
  exact ⟨(fun b => (hr b).choose,fun b => (hc b 0).choose,fun b => (hc b 1).choose),
    Prod.ext (funext fun b => (hr b).choose_spec) (Prod.ext (funext fun b => (hc b 0).choose_spec)
      (funext fun b => (hc b 1).choose_spec))⟩

theorem words_table_actual (w : Fin 4 → Fin j → f.support) (p : Pattern (fun b => framedWord (w b)))
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (hshape : ∀ b,ProfileShape (framedWord (w b))) (hj : 0< j) (u : Fin 4) :
    labeledWordTable hj (words (⟨w,p.ofClassLabels rs cs⟩ : Raw f j d m) u) = sourceTable p hshape rs cs u := rfl

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_expansion` -/

section

/-! # Expansion of the one-arity initial operator into actual rooted labels -/

open scoped BigOperators Classical Matrix.Norms.L2Operator
open MeasureTheory
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport HorizontalPins OriginalEstimatesProof Quantitative
open ProperRecursion VerticalMPCollision HorizontalMPEvolution
variable {d m j : ℕ} {f : DerivationTree →₀ ℝ}

noncomputable def coeff (w : Fin j → f.support) : ℝ := ∏ i,|f (w i).val|

private theorem chain_coeff (s : FramedShape) :
    |properHorizontalChain f j s| ≤ ∑ w : Fin j → f.support, if framedWord w=s then coeff w else 0 := by
  classical
  unfold properHorizontalChain
  rw [Finsupp.finsetSum_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro w _
  by_cases he : framedWord w=s
  · rw [ite_eq_left he]
    change |(Finsupp.single (framedWord w) (∏ i,f (w i).val)) s| ≤ _
    rw [he,Finsupp.single_eq_same,Finset.abs_prod]
    rfl
  · rw [ite_eq_right he]
    change |(Finsupp.single (framedWord w) (∏ i,f (w i).val)) s| ≤ 0
    rw [Finsupp.single_eq_of_ne (Ne.symm he),abs_zero]

theorem chain_pushforward (G : (Fin 4 → FramedShape) → ℝ) (hn : ∀ t,0≤ G t) :
    (∑ t : Fin 4 → (properHorizontalChain f j).support,
      (∏ b,|(properHorizontalChain f j) (t b).val|)*G (fun b => (t b).val)) ≤
      ∑ w : Fin 4 → Fin j → f.support,(∏ b,coeff (w b))*G (fun b => framedWord (w b)) := by
  classical
  let H := properHorizontalChain f j
  let V := fun t : Fin 4 → H.support => fun b => (t b).val
  let S := fun w : Fin 4 → Fin j → f.support => fun b => framedWord (w b)
  let term := fun t (w : Fin 4 → Fin j → f.support) => if S w=V t then (∏ b,coeff (w b))*G (V t) else 0
  have exp (t : Fin 4 → H.support) : (∏ b,|H (t b).val|)*G (V t) ≤ ∑ w,term t w := by
    let g := fun b (v : Fin j → f.support) => if framedWord v=(t b).val then coeff v else 0
    calc
      _ ≤ (∏ b,∑ v,g b v)*G (V t) := mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
        (fun _ _ => abs_nonneg _) (fun b _ => chain_coeff (t b).val)) (hn _)
      _ = ∑ w : Fin 4 → Fin j → f.support, (∏ b,g b (w b))*G (V t) := by rw [Fintype.prod_sum,Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases he : S w=V t
        · rw [show term t w=(∏ b,coeff (w b))*G (V t) from ite_eq_left he]
          exact congrArg (fun x => x*G (V t)) (Finset.prod_congr rfl (fun b _ => ite_eq_left (congrFun he b)))
        · obtain ⟨b,hb⟩ : ∃ b,framedWord (w b)≠(t b).val := by
            by_contra! hh
            exact he (funext hh)
          rw [show term t w=0 from ite_eq_right he,Finset.prod_eq_zero (Finset.mem_univ b) (show g b (w b)=0 from ite_eq_right hb),zero_mul]
  apply (Finset.sum_le_sum (fun t _ => exp t)).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  by_cases he : ∃ t,S w=V t
  · obtain ⟨t,ht⟩ := he
    rw [Finset.sum_eq_single t]
    · dsimp only [term]
      rw [ite_eq_left ht]
      exact le_of_eq (congrArg (fun x => (∏ b,coeff (w b))*G x) ht.symm)
    · intro s _ hs
      exact ite_eq_right fun h => hs (funext (fun b => Subtype.ext (congrFun (h.symm.trans ht) b)))
    · simp
  · rw [Finset.sum_eq_zero (fun t _ => ite_eq_right (fun ht => he ⟨t,ht⟩))]
    exact mul_nonneg (Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))) (hn _)

noncomputable def rawTerm (k : Fin 4 → Fin 5) (x : Raw f j d m) : ℝ :=
  if AllSectorMarked x.2.pattern k then (∏ b,coeff (x.1 b)) *
    (Nat.card (Pairing x.2.pattern k):ℝ) * (d:ℝ)⁻¹^(2*∑ b,((framedWord (x.1 b)).squares+1)) else 0

theorem rawTerm_nonneg (k : Fin 4 → Fin 5) (x : Raw f j d m) : 0≤ rawTerm k x := by
  unfold rawTerm
  split
  · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))) (Nat.cast_nonneg _)) (by positivity)
  · exact le_rfl

theorem exact_labeled_mass (τ : Fin 4 → FramedShape) :
    initialTraceMass τ (fun _ => false) d m =
      (∑ k : Fin 4 → Fin 5,∑ l : Labeling τ d m,
        if AllSectorMarked l.pattern k then (Nat.card (Pairing l.pattern k):ℝ) else 0) *
        (d:ℝ)⁻¹^(2*(∑ b,((τ b).squares+1))) := by
  rw [initialTraceMass_eq_rooted_sum]
  refine congrArg (fun x : ℝ => x * (d:ℝ)⁻¹^(2*(∑ b,((τ b).squares+1)))) ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [sum_labelings_eq_class_labels τ d m (fun p =>
    if AllSectorMarked p k then (Nat.card (Pairing p k):ℝ) else 0)]
  simp only [mul_ite,mul_zero]

theorem word_price_sum :
    (∑ w : Fin 4 → Fin j → f.support,(∏ b,coeff (w b)) *
      initialTraceMass (fun b => framedWord (w b)) (fun _ => false) d m) =
        ∑ k : Fin 4 → Fin 5,∑ x : Raw f j d m,rawTerm k x := by
  simp_rw [exact_labeled_mass]
  rw [Finset.sum_comm (f:=fun k => fun x : Raw f j d m => rawTerm k x),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [←mul_assoc,Finset.mul_sum,Finset.sum_mul,Finset.sum_comm]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  dsimp only [rawTerm]
  split <;> simp_all [Finset.mul_sum]

theorem integral_chain_le_raw (hj : 2 ≤ j) (hf : ∀ t ∈ f.support,Cactus.Proper t) :
    (∫ v : Fin m → Fin d → ℝ,‖horizontalPositiveInitialCollision (properHorizontalChain f j) v‖^4
      ∂gaussianSample d m) ≤ ∑ k : Fin 4 → Fin 5,∑ x : Raw f j d m,rawTerm k x := by
  have hh := integral_horizontalPositiveInitialCollision_norm_even_le_count (d:=d) (m:=m)
    (properHorizontalChain f j) (properHorizontalChain_mem_horizontalSpace f j hf hj) (q:=2) (by decide)
  apply hh.trans
  apply (chain_pushforward (fun τ => initialTraceMass τ (fun _ => false) d m)
    (fun τ => initialTraceMass_nonneg _ _ _ _)).trans_eq
  exact word_price_sum

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end
