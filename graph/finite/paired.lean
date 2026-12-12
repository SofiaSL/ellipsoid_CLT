import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.SetTheory.Cardinal.Finite
import graph.finite.uniform_coordinate_restriction
import Mathlib.Data.Fin.Tuple.Basic
import graph.mp.weighted_binomial_bound

/-!
# Paired

This module collects the following parts, each in its own section:

- `incidence_count`: Exact coordinate multiplicity for a paired tensor graph. A self loop occurs in one factor's local coordinate set, so it contributes one explicit missing incidence; all other shared indices contribute 
- `incidence_modes`: Literal copy-length multiplicities and exact dimension accounting. A returning edge uses one local coordinate twice. Ordinary edges use one coordinate at each of their two endpoint copies.
- `tag_count`: All labels of genuine paired components, with both orientations. A bijection commuting with the literal two-port flip consists of one permutation of pairs and one orientation bit per pair. The exact f
- `tensor_step`: One genuine shared index may occur in at most its two endpoint factors. Summing it by Cauchy--Schwarz replaces each active factor by its root mean square and preserves its complete square norm exactly
- `tensor_finner`: A genuine finite Finner inequality for paired coordinate networks. Each coordinate has its literal two endpoint factors; repeated endpoints (self loops) are allowed. Only actual coordinate dependence 
- `tensor_counting`: Whole paired-index contraction in unnormalized square-sum form. Every ordinary edge cancels its coordinate dimension exactly. A genuine self loop pays precisely one explicit coordinate-alphabet factor
- `geometric_contraction`: Deterministic paired contraction from a geometric LOCAL weighted coefficient bound. Every shared coordinate is summed once. There is no Finner incidence loss, loop loss, cutoff factor, or actual analy
-/

/-! ## `incidence_count` -/

section

/-! Exact coordinate multiplicity for a paired tensor graph. A self
loop occurs in one factor's local coordinate set, so it contributes one
explicit missing incidence; all other shared indices contribute two. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {E V : Type*} [Fintype E] [Fintype V]

noncomputable def incidentCoordinates (src tgt : E → V) (v : V) : Finset E:=by
  classical
  exact Finset.univ.filter (fun e=>src e=v ∨ tgt e=v)

noncomputable def loopCoordinates (src tgt : E → V) : Finset E:=by
  classical
  exact Finset.univ.filter (fun e=>src e=tgt e)

 theorem sum_incident_card_add_loop_card (src tgt : E → V) :
    (∑v : V,(incidentCoordinates src tgt v).card)+(loopCoordinates src tgt).card=
      2*Fintype.card E:=by
  classical
  have hcount (e : E) :
      (∑v : V,if src e=v ∨ tgt e=v then (1 : ℕ) else 0)+
        (if src e=tgt e then 1 else 0)=2:=by
    have hs : (Finset.univ.filter (fun v : V=>src e=v ∨ tgt e=v))={src e,tgt e}:=by
      ext v
      simp [eq_comm]
    have he : (∑v : V,if src e=v ∨ tgt e=v then (1 : ℕ) else 0)=
        (Finset.univ.filter (fun v : V=>src e=v ∨ tgt e=v)).card:=by simp
    rw [he,hs]
    by_cases hab : src e=tgt e <;> simp [hab]
  have hd : (∑v : V,(incidentCoordinates src tgt v).card)=
      ∑e : E,∑v : V,if src e=v ∨ tgt e=v then (1 : ℕ) else 0:=by
    unfold incidentCoordinates
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  have hl : (loopCoordinates src tgt).card=
      ∑e : E,if src e=tgt e then (1 : ℕ) else 0:=by
    unfold loopCoordinates
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [hd,hl,←Finset.sum_add_distrib]
  calc
    _=∑_e : E,(2 : ℕ):=Finset.sum_congr rfl (fun e _=>hcount e)
    _=_:=by simp [Nat.mul_comm]

 theorem sum_incident_card_of_no_loops (src tgt : E → V) (hne : ∀e,src e≠tgt e) :
    (∑v : V,(incidentCoordinates src tgt v).card)=2*Fintype.card E:=by
  classical
  have he : loopCoordinates src tgt=∅:=by
    ext e
    simp [loopCoordinates,hne e]
  simpa only [he,Finset.card_empty,Nat.add_zero] using sum_incident_card_add_loop_card src tgt

end EllipsoidFitting.Graph.FiniteUniformAverage

end

/-! ## `incidence_modes` -/

section

/-! Literal copy-length multiplicities and exact dimension accounting.
A returning edge uses one local coordinate twice. Ordinary edges use
one coordinate at each of their two endpoint copies. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {E V : Type*} [Fintype E] [Fintype V]

omit [Fintype V] in
noncomputable def incidentMultiplicity (src tgt : E → V) (v : V) (e : E) : ℕ:=by
  classical
  exact (if src e=v then 1 else 0)+(if tgt e=v then 1 else 0)

 omit [Fintype V] in
 theorem incidentMultiplicity_pos (src tgt : E → V) (v : V)
    (e : incidentCoordinates src tgt v) : 0 < incidentMultiplicity src tgt v e:=by
  classical
  have h : src e=v ∨ tgt e=v:=by
    simpa only [incidentCoordinates,Finset.mem_filter,Finset.mem_univ,true_and] using e.property
  rcases h with h|h <;> simp [incidentMultiplicity,h]

noncomputable def incidentMode (src tgt : E → V) (base : V → ℕ) (v : V)
    (r : incidentCoordinates src tgt v → ℕ) : ℕ:=
  base v+∑e : incidentCoordinates src tgt v,incidentMultiplicity src tgt v e*r e

 theorem sum_incident_modes (src tgt : E → V) (base : V → ℕ) (r : E → ℕ) :
    (∑v : V,incidentMode src tgt base v (fun e=>r e))=
      (∑v : V,base v)+2*(∑e : E,r e):=by
  classical
  have hv (v : V) : (∑e : incidentCoordinates src tgt v,
      incidentMultiplicity src tgt v e*r e)=
        ∑e : E,((if src e=v then r e else 0)+(if tgt e=v then r e else 0)):=by
    rw [Finset.sum_coe_sort (incidentCoordinates src tgt v)
      (fun e : E=>incidentMultiplicity src tgt v e*r e)]
    unfold incidentCoordinates
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : src e=v <;> by_cases ht : tgt e=v <;>
      simp [incidentMultiplicity,hs,ht,two_mul]
  unfold incidentMode
  rw [Finset.sum_add_distrib]
  simp_rw [hv]
  rw [Finset.sum_comm]
  have he (e : E) : (∑v : V,((if src e=v then r e else 0)+(if tgt e=v then r e else 0)))=
      2*r e:=by simp [Finset.sum_add_distrib,eq_comm,two_mul]
  simp_rw [he]
  rw [Finset.mul_sum]

noncomputable def activeVertices (src tgt : E → V) : Finset V:=by
  classical
  exact Finset.univ.filter (fun v=>0<(incidentCoordinates src tgt v).card)

 theorem paired_cap_exponent_ledger (src tgt : E → V) :
    (loopCoordinates src tgt).card+
      (∑v : V,((incidentCoordinates src tgt v).card-1))+
        (activeVertices src tgt).card=2*Fintype.card E:=by
  classical
  have ha : (activeVertices src tgt).card=
      ∑v : V,if 0<(incidentCoordinates src tgt v).card then (1 : ℕ) else 0:=by
    simp only [activeVertices,Finset.card_eq_sum_ones,Finset.sum_filter]
  have hv (v : V) : (incidentCoordinates src tgt v).card-1+
      (if 0<(incidentCoordinates src tgt v).card then (1 : ℕ) else 0)=
        (incidentCoordinates src tgt v).card:=by split_ifs <;> omega
  have hh : (∑v : V,((incidentCoordinates src tgt v).card-1))+
      (activeVertices src tgt).card=∑v : V,(incidentCoordinates src tgt v).card:=by
    rw [ha,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _=>hv v)
  have hc:=sum_incident_card_add_loop_card src tgt
  omega

 theorem prod_incident_mode_sqrt_weights (src tgt : E → V) (base : V → ℕ)
    (r : E → ℕ) {W : ℝ} (hW : 0≤ W) :
    (∏v : V,(Real.sqrt W)^(incidentMode src tgt base v (fun e=>r e)))=
      (Real.sqrt W)^(∑v : V,base v)*W^(∑e : E,r e):=by
  rw [Finset.prod_pow_eq_pow_sum,sum_incident_modes,pow_add,pow_mul,Real.sq_sqrt hW]

end EllipsoidFitting.Graph.FiniteUniformAverage

end

/-! ## `tag_count` -/

section

/-! All labels of genuine paired components, with both orientations.
A bijection commuting with the literal two-port flip consists of one
permutation of pairs and one orientation bit per pair. The exact factor
2^N*N! is counted, including the empty family. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FinitePairedInvolution
variable {S : Type*}

abbrev PairTag (S : Type*) := {E : Equiv.Perm (S×Fin 2) //
  ∀i t,E (i,t.rev)=((E (i,t)).1,(E (i,t)).2.rev)}

def portTwist (o t : Fin 2) : Fin 2:=if o=0 then t else t.rev

@[simp] theorem portTwist_zero (o : Fin 2) : portTwist o 0=o :=by
  fin_cases o <;> rfl
@[simp] theorem portTwist_one (o : Fin 2) : portTwist o 1=o.rev :=by
  fin_cases o <;> rfl
@[simp] theorem portTwist_involutive (o : Fin 2) : Function.Involutive (portTwist o) :=by
  intro t
  fin_cases o <;> fin_cases t <;> rfl
@[simp] theorem portTwist_rev (o t : Fin 2) : portTwist o t.rev=(portTwist o t).rev :=by
  fin_cases o <;> fin_cases t <;> rfl

noncomputable def tagOfData (p : Equiv.Perm S) (o : S→ Fin 2) : PairTag S := by
  refine ⟨{
    toFun:=fun z=>(p z.1,portTwist (o z.1) z.2)
    invFun:=fun z=>(p.symm z.1,portTwist (o (p.symm z.1)) z.2)
    left_inv:=?_
    right_inv:=?_ },?_⟩
  · rintro ⟨i,t⟩
    simp only [Equiv.symm_apply_apply]
    rw [portTwist_involutive (o i) t]
  · rintro ⟨i,t⟩
    simp only [Equiv.apply_symm_apply]
    rw [portTwist_involutive (o (p.symm i)) t]
  · intro i t
    simp only [Equiv.coe_fn_mk,portTwist_rev]

private theorem tag_one (E : PairTag S) (i : S) :
    E.val (i,1)=((E.val (i,0)).1,(E.val (i,0)).2.rev) := E.property i 0

noncomputable def tagBase (E : PairTag S) : S→ S:=fun i=>(E.val (i,0)).1

private theorem tagBase_bijective (E : PairTag S) : Function.Bijective (tagBase E) :=by
  constructor
  · intro i j hij
    have hfirst : (E.val (i,0)).1=(E.val (j,0)).1:=hij
    by_cases hport : (E.val (i,0)).2=(E.val (j,0)).2
    · have hh:=E.val.injective (Prod.ext hfirst hport)
      exact congrArg Prod.fst hh
    · have hrev : (E.val (i,0)).2=(E.val (j,0)).2.rev:=by
        have hh (a b : Fin 2) (hne : a≠b) : a=b.rev:=by
          fin_cases a <;> fin_cases b <;> norm_num at *
        exact hh _ _ hport
      have hh : E.val (i,0)=E.val (j,1):=by
        rw [tag_one]
        exact Prod.ext hfirst hrev
      exact congrArg Prod.fst (E.val.injective hh)
  · intro j
    obtain ⟨⟨i,t⟩,hh⟩:=E.val.surjective (j,0)
    refine ⟨i,?_⟩
    fin_cases t
    · exact congrArg Prod.fst hh
    · change E.val (i,1)=(j,0) at hh
      rw [tag_one] at hh
      exact congrArg Prod.fst hh

noncomputable def pairTagDataEquiv : PairTag S≃(Equiv.Perm S)×(S→ Fin 2) where
  toFun E:=(Equiv.ofBijective (tagBase E) (tagBase_bijective E),fun i=>(E.val (i,0)).2)
  invFun z:=tagOfData z.1 z.2
  left_inv E:=by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,t⟩
    fin_cases t
    · change ((E.val (i,0)).1,portTwist (E.val (i,0)).2 0)=E.val (i,0)
      rw [portTwist_zero]
    · change ((E.val (i,0)).1,portTwist (E.val (i,0)).2 1)=E.val (i,1)
      rw [portTwist_one,tag_one]
  right_inv z:=by
    rcases z with ⟨p,o⟩
    apply Prod.ext
    · apply Equiv.ext
      intro i
      rfl
    · funext i
      exact portTwist_zero (o i)

theorem pairTag_card [Fintype S] : Nat.card (PairTag S)=2^(Fintype.card S)*(Fintype.card S).factorial :=by
  rw [Nat.card_congr (pairTagDataEquiv (S:=S)),Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_comm _ _

end EllipsoidFitting.Graph.FinitePairedInvolution

end

/-! ## `tensor_step` -/

section

/-! One genuine shared index may occur in at most its two endpoint
factors. Summing it by Cauchy--Schwarz replaces each active factor by
its root mean square and preserves its complete square norm exactly. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {V A : Type*} [Fintype V] [Fintype A] [Nonempty A]

 theorem prod_split_one (f : V → ℝ) (u : V) :
    (∏v : V,f v)=f u*∏v∈Finset.univ.erase u,f v:=by
  classical
  exact (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ u)).symm

 theorem prod_split_two (f : V → ℝ) (u v : V) (huv : u≠v) :
    (∏w : V,f w)=f u*f v*∏w∈(Finset.univ.erase u).erase v,f w:=by
  classical
  rw [prod_split_one f u,←Finset.mul_prod_erase (Finset.univ.erase u) f (a:=v)
    (by simp [Ne.symm huv])]
  ring

omit [Fintype V] [Nonempty A] in
omit [Fintype V] in
omit [Nonempty A] in
noncomputable def pairedRmsStep (u v : V) (F : V → A → ℝ) (a0 : A) (w : V) : ℝ:=by
  classical
  exact if w=u ∨ w=v then Real.sqrt (uniformAverage (fun a=>(F w a)^2)) else |F w a0|

 omit [Fintype V] [Nonempty A] in
 theorem pairedRmsStep_nonneg (u v : V) (F : V → A → ℝ) (a0 : A) (w : V) :
    0≤ pairedRmsStep u v F a0 w:=by
  classical
  unfold pairedRmsStep
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact abs_nonneg _

 omit [Fintype V] in
 theorem pairedRmsStep_square (u v : V) (F : V → A → ℝ) (a0 : A)
    (hconst : ∀w,w≠u→ w≠v→∀a,F w a=F w a0) (w : V) :
    (pairedRmsStep u v F a0 w)^2=uniformAverage (fun a=>(F w a)^2):=by
  classical
  by_cases hw : w=u ∨ w=v
  · simp only [pairedRmsStep,ite_eq_left hw,Real.sq_sqrt (uniformAverage_nonneg (fun a=>sq_nonneg (F w a)))]
  · have hu : w≠u:=fun h=>hw (Or.inl h)
    have hv : w≠v:=fun h=>hw (Or.inr h)
    simp only [pairedRmsStep,ite_eq_right hw,sq_abs]
    simp_rw [hconst w hu hv]
    rw [uniformAverage_const]

 theorem uniformAverage_prod_abs_le_pairedRms (u v : V) (F : V → A → ℝ) (a0 : A)
    (hconst : ∀w,w≠u→ w≠v→∀a,F w a=F w a0) :
    uniformAverage (fun a=>∏w : V,|F w a|)≤∏w : V,pairedRmsStep u v F a0 w:=by
  classical
  by_cases huv : u=v
  · subst v
    let E:=∏w∈Finset.univ.erase u,|F w a0|
    have hE : 0≤ E:=Finset.prod_nonneg (fun w _=>abs_nonneg _)
    have hp (a : A) : (∏w : V,|F w a|)=|F u a| * E:=by
      rw [prod_split_one _ u]
      congr 1
      apply Finset.prod_congr rfl
      intro w hw
      rw [hconst w (Finset.mem_erase.mp hw).1 (Finset.mem_erase.mp hw).1]
    have hs : (∏w : V,pairedRmsStep u u F a0 w)=
        Real.sqrt (uniformAverage (fun a=>(F u a)^2))*E:=by
      rw [prod_split_one _ u]
      simp only [pairedRmsStep,true_or,ite_true]
      congr 1
      apply Finset.prod_congr rfl
      intro w hw
      simp [(Finset.mem_erase.mp hw).1]
    have hc:=abs_uniformAverage_le_sqrt_square (fun a=>|F u a|)
    simp only [sq_abs,abs_of_nonneg (uniformAverage_nonneg (fun a=>abs_nonneg (F u a)))] at hc
    simp_rw [hp]
    rw [hs,uniformAverage_mul_const]
    exact mul_le_mul_of_nonneg_right hc hE
  · let E:=∏w∈(Finset.univ.erase u).erase v,|F w a0|
    have hE : 0≤ E:=Finset.prod_nonneg (fun w _=>abs_nonneg _)
    have hp (a : A) : (∏w : V,|F w a|)=|F u a| * |F v a| * E:=by
      rw [prod_split_two _ u v huv]
      congr 1
      apply Finset.prod_congr rfl
      intro w hw
      have hwv:=(Finset.mem_erase.mp hw).1
      have hwu:=(Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [hconst w hwu hwv]
    have hs : (∏w : V,pairedRmsStep u v F a0 w)=
        Real.sqrt (uniformAverage (fun a=>(F u a)^2))*
          Real.sqrt (uniformAverage (fun a=>(F v a)^2))*E:=by
      rw [prod_split_two _ u v huv]
      simp only [pairedRmsStep,true_or,or_true,ite_true]
      congr 1
      apply Finset.prod_congr rfl
      intro w hw
      have hwv:=(Finset.mem_erase.mp hw).1
      have hwu:=(Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp [hwu,hwv]
    have hc:=abs_uniformAverage_mul_le (fun a=>|F u a|) (fun a=>|F v a|)
    have hn : 0≤ uniformAverage (fun a=>|F u a| * |F v a|):=
      uniformAverage_nonneg (fun a=>mul_nonneg (abs_nonneg _) (abs_nonneg _))
    simp only [sq_abs,abs_of_nonneg hn] at hc
    simp_rw [hp]
    rw [hs,uniformAverage_mul_const]
    exact mul_le_mul_of_nonneg_right hc hE

 omit [Nonempty A] in
 theorem uniformAverage_fin_cons (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    uniformAverage f=uniformAverage (fun x : Fin n → A=>
      uniformAverage (fun a : A=>f (Fin.cons a x))):=by
  let e : ((Fin n → A)×A)≃(Fin (n+1) → A):=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _=>A))
  calc
    _=uniformAverage (fun z : (Fin n → A)×A=>f (e z)):=(uniformAverage_equiv e f).symm
    _=_:=uniformAverage_prod _

end EllipsoidFitting.Graph.FiniteUniformAverage

end

/-! ## `tensor_finner` -/

section

/-! A genuine finite Finner inequality for paired coordinate networks.
Each coordinate has its literal two endpoint factors; repeated endpoints
(self loops) are allowed. Only actual coordinate dependence is required,
and all signed local responses are formed before this contraction. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {V A : Type*} [Fintype V] [Fintype A] [Nonempty A]

 def PairedCoordinateDepends {n : ℕ} (src tgt : Fin n → V)
    (F : V → (Fin n → A) → ℝ) : Prop:=
  ∀v x y,(∀e,src e=v ∨ tgt e=v→ x e=y e)→ F v x=F v y

 theorem uniformAverage_prod_paired_le (n : ℕ) (src tgt : Fin n → V)
    (F : V → (Fin n → A) → ℝ) (hdep : PairedCoordinateDepends src tgt F) :
    |uniformAverage (fun x : Fin n → A=>∏v : V,F v x)|≤
      ∏v : V,Real.sqrt (uniformAverage (fun x : Fin n → A=>(F v x)^2)):=by
  classical
  induction n with
  | zero=>
    let x0 : Fin 0 → A:=fun e=>Fin.elim0 e
    have hs (f : (Fin 0 → A) → ℝ) : uniformAverage f=f x0:=by
      have he : f=(fun _=>f x0):=funext (fun x=>congrArg f (Subsingleton.elim x x0))
      rw [he,uniformAverage_const]
    simp_rw [hs,Real.sqrt_sq_eq_abs]
    exact (Finset.abs_prod _ _).le
  | succ n ih=>
    let a0 : A:=Classical.choice (inferInstance : Nonempty A)
    let G : V → (Fin n → A) → ℝ:=fun v x=>
      pairedRmsStep (src 0) (tgt 0) (fun w a=>F w (Fin.cons a x)) a0 v
    have hconst (x : Fin n → A) (v : V) (hvs : v≠src 0) (hvt : v≠tgt 0) (a : A) :
        F v (Fin.cons a x)=F v (Fin.cons a0 x):=by
      apply hdep v
      intro e
      refine Fin.cases ?_ (fun j=>?_) e
      · intro he
        rcases he with he|he
        · exact False.elim (hvs he.symm)
        · exact False.elim (hvt he.symm)
      · intro _
        rfl
    have hGdep : PairedCoordinateDepends (fun e=>src e.succ) (fun e=>tgt e.succ) G:=by
      intro v x y hxy
      have he (a : A) : F v (Fin.cons a x)=F v (Fin.cons a y):=by
        apply hdep v
        intro e
        refine Fin.cases ?_ (fun j=>?_) e
        · intro _;rfl
        · intro hj
          exact hxy j hj
      unfold G pairedRmsStep
      split_ifs <;> simp_rw [he]
    have hGnonneg (v : V) (x : Fin n → A) : 0≤ G v x:=pairedRmsStep_nonneg _ _ _ _ _
    have hnorm (v : V) : uniformAverage (fun x : Fin n → A=>(G v x)^2)=
        uniformAverage (fun x : Fin (n+1) → A=>(F v x)^2):=by
      calc
        _=uniformAverage (fun x : Fin n → A=>uniformAverage (fun a : A=>(F v (Fin.cons a x))^2)):=by
          apply congrArg uniformAverage
          funext x
          exact pairedRmsStep_square (src 0) (tgt 0) (fun w a=>F w (Fin.cons a x)) a0 (hconst x) v
        _=_:=(uniformAverage_fin_cons n (fun x : Fin (n+1) → A=>(F v x)^2)).symm
    calc
      _≤ uniformAverage (fun x : Fin (n+1) → A=>|∏v : V,F v x|):=abs_uniformAverage_le _
      _=uniformAverage (fun x : Fin (n+1) → A=>∏v : V,|F v x|):=by
        apply congrArg uniformAverage
        funext x
        exact Finset.abs_prod _ _
      _=uniformAverage (fun x : Fin n → A=>uniformAverage (fun a : A=>∏v : V,|F v (Fin.cons a x)|)):=
        uniformAverage_fin_cons n _
      _≤ uniformAverage (fun x : Fin n → A=>∏v : V,G v x):=by
        apply uniformAverage_mono
        intro x
        exact uniformAverage_prod_abs_le_pairedRms (src 0) (tgt 0)
          (fun w a=>F w (Fin.cons a x)) a0 (hconst x)
      _=|uniformAverage (fun x : Fin n → A=>∏v : V,G v x)|:=by
        rw [abs_of_nonneg (uniformAverage_nonneg (fun x=>Finset.prod_nonneg (fun v _=>hGnonneg v x)))]
      _≤∏v : V,Real.sqrt (uniformAverage (fun x : Fin n → A=>(G v x)^2)):=
        ih _ _ G hGdep
      _=_:=by simp_rw [hnorm]

end EllipsoidFitting.Graph.FiniteUniformAverage

end

/-! ## `tensor_counting` -/

section

/-! Whole paired-index contraction in unnormalized square-sum form.
Every ordinary edge cancels its coordinate dimension exactly. A genuine
self loop pays precisely one explicit coordinate-alphabet factor. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {V A : Type*} [Fintype V] [Fintype A] [Nonempty A]

 theorem uniformAverage_prod_paired_sq_le (n : ℕ) (src tgt : Fin n → V)
    (F : V → (Fin n → A) → ℝ) (hdep : PairedCoordinateDepends src tgt F) :
    (uniformAverage (fun x : Fin n → A=>∏v : V,F v x))^2≤
      ∏v : V,uniformAverage (fun x : Fin n → A=>(F v x)^2):=by
  have hh:=uniformAverage_prod_paired_le n src tgt F hdep
  have hs : |uniformAverage (fun x : Fin n → A=>∏v : V,F v x)|^2≤
      (∏v : V,Real.sqrt (uniformAverage (fun x : Fin n → A=>(F v x)^2)))^2:=
    (sq_le_sq₀ (abs_nonneg _) (Finset.prod_nonneg (fun v _=>Real.sqrt_nonneg _))).mpr hh
  have hr : (∏v : V,Real.sqrt (uniformAverage (fun x : Fin n → A=>(F v x)^2)))^2=
      ∏v : V,uniformAverage (fun x : Fin n → A=>(F v x)^2):=by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro v _
    exact Real.sq_sqrt (uniformAverage_nonneg (fun x=>sq_nonneg (F v x)))
  rwa [sq_abs,hr] at hs

 private theorem uniformAverage_instance_transport {X Y : Type*}
    {FX GX : Fintype X} {FY GY : Fintype Y} (f : X → ℝ) (g : Y → ℝ)
    (h : @uniformAverage X FX f = @uniformAverage Y FY g) :
    @uniformAverage X GX f = @uniformAverage Y GY g := by
  have hx : FX = GX := Subsingleton.elim _ _
  have hy : FY = GY := Subsingleton.elim _ _
  cases hx
  cases hy
  exact h

 theorem uniformAverage_local_square_counting (n : ℕ) (S : Finset (Fin n))
    (f : (S → A) → ℝ) :
    uniformAverage (fun x : Fin n → A=>(f (fun e : S=>x e))^2)=
      ((Fintype.card A : ℝ)^S.card)⁻¹*(∑r : S → A,(f r)^2):=by
  calc
    _=uniformAverage (fun r : S → A=>(f r)^2):=
      uniformAverage_instance_transport
        (fun x : Fin n → A=>(f (fun e : S=>x e))^2)
        (fun r : S → A=>(f r)^2)
        (uniformAverage_coordinate_restriction (E:=Fin n) (A:=A) S
          (fun r : S → A=>(f r)^2))
    _=_:=by simp only [uniformAverage,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]

 theorem paired_tensor_contraction_sq_le (n : ℕ) (src tgt : Fin n → V)
    (f : (v : V) → ((incidentCoordinates src tgt v) → A) → ℝ) :
    (∑x : Fin n → A,∏v : V,f v (fun e : incidentCoordinates src tgt v=>x e))^2≤
      (Fintype.card A : ℝ)^(loopCoordinates src tgt).card*
        ∏v : V,∑r : incidentCoordinates src tgt v → A,(f v r)^2:=by
  classical
  let D : ℝ:=Fintype.card A
  let S : ℝ:=∑x : Fin n → A,∏v : V,f v (fun e : incidentCoordinates src tgt v=>x e)
  let R : V → ℝ:=fun v=>∑r : incidentCoordinates src tgt v → A,(f v r)^2
  have hD : 0< D:=by dsimp [D];exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Fin n → A) : ℝ)=D^n:=by
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,D]
  have hlocalcard (v : V) :
      (Fintype.card (incidentCoordinates src tgt v → A) : ℝ)=
        D^(incidentCoordinates src tgt v).card:=by
    simp only [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,D]
  have hdep : PairedCoordinateDepends src tgt
      (fun v x=>f v (fun e : incidentCoordinates src tgt v=>x e)):=by
    intro v x y hxy
    apply congrArg (f v)
    funext e
    exact hxy e.val (by simpa only [incidentCoordinates,Finset.mem_filter,Finset.mem_univ,true_and] using e.property)
  have hh:=uniformAverage_prod_paired_sq_le n src tgt
    (fun v x=>f v (fun e : incidentCoordinates src tgt v=>x e)) hdep
  have hg : uniformAverage (fun x : Fin n → A=>∏v : V,
      f v (fun e : incidentCoordinates src tgt v=>x e))=(D^n)⁻¹*S:=by
    unfold uniformAverage
    rw [hcard]
  have hl (v : V) : uniformAverage (fun x : Fin n → A=>
      (f v (fun e : incidentCoordinates src tgt v=>x e))^2)=
        (D^(incidentCoordinates src tgt v).card)⁻¹*R v:=by
    exact uniformAverage_local_square_counting n (incidentCoordinates src tgt v) (f v)
  rw [hg] at hh
  simp_rw [hl] at hh
  rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum] at hh
  have hledger:=sum_incident_card_add_loop_card src tgt
  simp only [Fintype.card_fin] at hledger
  have hpow : (D^n)^2=D^(loopCoordinates src tgt).card*
      D^(∑v : V,(incidentCoordinates src tgt v).card):=by
    rw [←pow_mul,show n*2=(loopCoordinates src tgt).card+
      (∑v : V,(incidentCoordinates src tgt v).card) by omega,pow_add]
  have hm:=mul_le_mul_of_nonneg_left hh (sq_nonneg (D^n))
  have hleft : (D^n)^2*((D^n)⁻¹*S)^2=S^2:=by
    field_simp [(pow_pos hD n).ne']
  have hright : (D^n)^2*((D^(∑v : V,(incidentCoordinates src tgt v).card))⁻¹*
      ∏v : V,R v)=D^(loopCoordinates src tgt).card*(∏v : V,R v):=by
    rw [hpow]
    calc
      _=D^(loopCoordinates src tgt).card*
          (D^(∑v : V,(incidentCoordinates src tgt v).card)*
            (D^(∑v : V,(incidentCoordinates src tgt v).card))⁻¹)*(∏v : V,R v):=by ring
      _=_:=by rw [mul_inv_cancel₀ (pow_pos hD _).ne',mul_one]
  rw [hleft,hright] at hm
  exact hm

 theorem paired_tensor_contraction_sq_le_of_no_loops (n : ℕ) (src tgt : Fin n → V)
    (hne : ∀e,src e≠tgt e)
    (f : (v : V) → ((incidentCoordinates src tgt v) → A) → ℝ) :
    (∑x : Fin n → A,∏v : V,f v (fun e : incidentCoordinates src tgt v=>x e))^2≤
      ∏v : V,∑r : incidentCoordinates src tgt v → A,(f v r)^2:=by
  classical
  have he : loopCoordinates src tgt=∅:=by ext e;simp [loopCoordinates,hne e]
  simpa only [he,Finset.card_empty,pow_zero,one_mul] using paired_tensor_contraction_sq_le n src tgt f

end EllipsoidFitting.Graph.FiniteUniformAverage

end

/-! ## `geometric_contraction` -/

section

/-! Deterministic paired contraction from a geometric LOCAL weighted
coefficient bound. Every shared coordinate is summed once. There is no
Finner incidence loss, loop loss, cutoff factor, or actual analytic input. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteUniformAverage
open MPForcedRecurrence

/-- A complete independent finite coordinate box has its honest product
geometric mass, uniformly in the common coordinate cutoff. -/
theorem independent_geometric_box_le {E : Type*} [Fintype E]
    (t : ℝ) (ht : t^2 < 1) (L : ℕ) :
    (∑x : E→ Fin (L+1),(t^2)^(∑a : E,(x a).val))≤
      ((1-t^2)⁻¹)^Fintype.card E := by
  have hmass : (∑a : Fin (L+1),(t^2)^a.val)≤(1-t^2)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>(t^2)^j) (L+1)]
    exact finite_geometric_mass_le (sq_nonneg t) ht (Finset.range (L+1))
  have hbox : (∑x : E→ Fin (L+1),(t^2)^(∑a : E,(x a).val))=
      (∑a : Fin (L+1),(t^2)^a.val)^Fintype.card E := by
    calc
      _=∑x : E→ Fin (L+1),∏a : E,(t^2)^(x a).val := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.prod_pow_eq_pow_sum]
      _=∏_a : E,∑j : Fin (L+1),(t^2)^j.val :=
        (Fintype.prod_sum (fun (_a : E) (j : Fin (L+1))=>(t^2)^j.val)).symm
      _=_:=by simp only [Finset.prod_const,Finset.card_univ]
  rw [hbox]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun a _=>pow_nonneg (sq_nonneg t) _))
    hmass (Fintype.card E)

/-- The actual source is inr and response inl. Any supplied deterministic
local geometric bound gives this COMPLETE shared-coordinate sum bound.
The statement makes no claim that a particular analytic coefficient has
that local bound; such a coefficient theorem is a separate obligation. -/
theorem paired_geometric_contraction
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (W t : ℝ)
    (hW : 0≤ W) (ht : 0≤ t) (ht1 : t^2 < 1)
    (B : V→ℝ) (hB : ∀v,0≤ B v) (f : V→ℕ→ℕ→ℝ)
    (hf : ∀v r q,|(Real.sqrt W)^(r+q)*f v r q|≤ B v*t^(r+q)) (L : ℕ) :
    |(Real.sqrt W)^(∑c : V⊕V,base c)*
      (∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
        ∏v : V,f v
          (incidentMode src tgt base (.inr v) (fun a=>(x a).val))
          (incidentMode src tgt base (.inl v) (fun a=>(x a).val)))|≤
      (∏v : V,B v)*t^(∑c : V⊕V,base c)*((1-t^2)⁻¹)^Fintype.card E := by
  let s : V→(E→ Fin (L+1))→ℕ:=fun v x=>
    incidentMode src tgt base (.inr v) (fun a=>(x a).val)
  let q : V→(E→ Fin (L+1))→ℕ:=fun v x=>
    incidentMode src tgt base (.inl v) (fun a=>(x a).val)
  let k : V→(E→ Fin (L+1))→ℝ:=fun v x=>
    (Real.sqrt W)^(s v x+q v x)*f v (s v x) (q v x)
  have hweight (a : ℝ) (x : E→ Fin (L+1)) :
      (∏v : V,a^(s v x+q v x))=
        a^(∑c : V⊕V,base c)*(a^2)^(∑e : E,(x e).val) := by
    have hsum : (∑v : V,(s v x+q v x))=
        ∑c : V⊕V,incidentMode src tgt base c (fun e=>(x e).val) := by
      dsimp only [s,q]
      rw [Finset.sum_add_distrib,Fintype.sum_sum_type]
      exact Nat.add_comm _ _
    rw [Finset.prod_pow_eq_pow_sum,hsum,
      sum_incident_modes src tgt base (fun e : E=>(x e).val),pow_add,pow_mul]
  have heq : (Real.sqrt W)^(∑c : V⊕V,base c)*
      (∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
        ∏v : V,f v (s v x) (q v x))=
      ∑x : E→ Fin (L+1),∏v : V,k v x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [k]
    rw [Finset.prod_mul_distrib,hweight,Real.sq_sqrt hW]
    ring
  have hprod (x : E→ Fin (L+1)) :
      |∏v : V,k v x|≤(∏v : V,B v)*t^(∑c : V⊕V,base c)*(t^2)^(∑a : E,(x a).val) := by
    rw [Finset.abs_prod]
    calc
      _≤∏v : V,B v*t^(s v x+q v x) := by
        apply Finset.prod_le_prod₀
        · intro v _;exact abs_nonneg _
        · intro v _;exact hf v (s v x) (q v x)
      _=_:=by rw [Finset.prod_mul_distrib,hweight];ring
  change |(Real.sqrt W)^(∑c : V⊕V,base c)*
    (∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*∏v : V,f v (s v x) (q v x))|≤_
  rw [heq]
  calc
    _≤∑x : E→ Fin (L+1),|∏v : V,k v x|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑x : E→ Fin (L+1),
        (∏v : V,B v)*t^(∑c : V⊕V,base c)*(t^2)^(∑a : E,(x a).val) :=
      Finset.sum_le_sum (fun x _=>hprod x)
    _=(∏v : V,B v)*t^(∑c : V⊕V,base c)*
        (∑x : E→ Fin (L+1),(t^2)^(∑a : E,(x a).val)) := by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (independent_geometric_box_le (E:=E) t ht1 L)
      (mul_nonneg (Finset.prod_nonneg (fun v _=>hB v)) (pow_nonneg ht _))

end EllipsoidFitting.Graph.FiniteUniformAverage

end
