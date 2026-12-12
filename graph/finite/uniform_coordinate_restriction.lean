import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Finset.Basic

/-!
# Uniform coordinate restriction

This module collects the following parts, each in its own section:

- `singleton_extension`: Singleton status of every original vertex under a literal extension. New vertices have a disjoint quotient label, and actual old relations lift. These two checked map laws suffice to reflect singleton
- `tensor_contraction`: Finite square-sum bounds for contracting paired indices. The common index is summed with its sign before Cauchy--Schwarz is applied.
- `three_point_nonsingleton_setoid`: A three-point quotient without singleton classes is one class
- `tree_attachment_paths`: True maximal attachment paths in a finite tree
- `uniform_average`: Finite uniform averages for paired-index tensor contraction. They allow successive Cauchy--Schwarz along the genuine shared coordinates without counting unused coordinates as additional dimension loss
- `uniform_coordinate_restriction`: A factor depending on its literal incident coordinates has exactly the corresponding local square average. Unused coordinates contribute no artificial tensor dimension.
-/

/-! ## `singleton_extension` -/

section

/-! Singleton status of every original vertex under a literal extension.
New vertices have a disjoint quotient label, and actual old relations
lift. These two checked map laws suffice to reflect singleton classes. -/
namespace EllipsoidFitting.Graph.SingletonExtension
variable {A B J C : Type*}

theorem old_singleton_iff (r : Setoid A) (s : Setoid B) (e : A⊕J≃B)
    (code : B→ Quotient r⊕C) (newCode : J→ C)
    (hold : ∀a,code (e (.inl a))=.inl (Quotient.mk r a))
    (hnew : ∀j,code (e (.inr j))=.inr (newCode j))
    (hcode : s≤ Setoid.ker code)
    (hlift : ∀a b,r.r a b→ s.r (e (.inl a)) (e (.inl b))) (a : A) :
    (∀b,s.r b (e (.inl a))→ b=e (.inl a))↔(∀b,r.r b a→ b=a) :=by
  constructor
  · intro hs b hb
    exact Sum.inl.inj (e.injective (hs (e (.inl b)) (hlift b a hb)))
  · intro hr b hb
    obtain ⟨z,rfl⟩:=e.surjective b
    have he:=hcode hb
    change code (e z)=code (e (.inl a)) at he
    cases z with
    | inl b=>
      rw [hold,hold] at he
      exact congrArg (fun b=>e (.inl b)) (hr b (Quotient.exact (Sum.inl.inj he)))
    | inr j=>
      rw [hnew,hold] at he
      cases he
end EllipsoidFitting.Graph.SingletonExtension

end

/-! ## `tensor_contraction` -/

section

/-! Finite square-sum bounds for contracting paired indices. The common
index is summed with its sign before Cauchy--Schwarz is applied. -/
open scoped BigOperators
namespace EllipsoidFitting.Graph.FiniteTensorContraction
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

 theorem contraction_square_sum_le (f : A → B → ℝ) (g : B → C → ℝ) :
    (∑a : A,∑c : C,(∑b : B,f a b*g b c)^2) ≤
      (∑a : A,∑b : B,(f a b)^2)*(∑b : B,∑c : C,(g b c)^2):=by
  calc
    _≤∑a : A,∑c : C,(∑b : B,(f a b)^2)*(∑b : B,(g b c)^2):=by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro c _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f a) (fun b=>g b c)
    _=(∑a : A,∑b : B,(f a b)^2)*(∑c : C,∑b : B,(g b c)^2):=by
      simp only [←Finset.mul_sum,←Finset.sum_mul]
    _=_:=by
      congr 1
      exact Finset.sum_comm

 theorem triangle_contraction_sq_le (f : A → B → ℝ) (g : B → C → ℝ) (h : A → C → ℝ) :
    (∑a : A,∑c : C,(∑b : B,f a b*g b c)*h a c)^2 ≤
      ((∑a : A,∑b : B,(f a b)^2)*(∑b : B,∑c : C,(g b c)^2))*
        (∑a : A,∑c : C,(h a c)^2):=by
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (A×C))
    (fun z=>∑b : B,f z.1 b*g b z.2) (fun z=>h z.1 z.2)
  simp only [Fintype.sum_prod_type] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (contraction_square_sum_le f g)
    (Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun c _=>sq_nonneg _))))

end EllipsoidFitting.Graph.FiniteTensorContraction

end

/-! ## `three_point_nonsingleton_setoid` -/

section

/-! # A three-point quotient without singleton classes is one class

This is the finite odd-three compensation used at a genuine generated
row fiber. Every point has an actual distinct related point; an unrelated
pair would require four distinct points. No cost inequality is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FiniteThreePoint

 theorem related_of_card_three {V : Type*} [Fintype V] (r : Setoid V)
    (hcard : Nat.card V=3) (hother : ∀a : V,∃b : V,b≠a ∧r.r b a)
    (a b : V) : r.r a b:=by
  classical
  by_contra hab
  obtain ⟨c,hca,hc⟩:=hother a
  obtain ⟨d,hdb,hd⟩:=hother b
  have hab' : a≠b:=by intro h;subst b;exact hab (r.refl a)
  have hbc : b≠c:=by
    intro h
    exact hab (r.symm (h.symm▸hc))
  have had : a≠d:=by
    intro h
    exact hab (h.symm▸hd)
  have hcd : c≠d:=by
    intro h
    exact hab (r.trans (r.symm hc) (h.symm▸hd))
  have hf : ({a,b,c,d} : Finset V).card=4:=by
    simp [hab',hca.symm,had,hbc,hdb.symm,hcd]
  have hbnd:=Finset.card_le_univ ({a,b,c,d} : Finset V)
  rw [hf,←Nat.card_eq_fintype_card,hcard] at hbnd
  omega

 theorem setoid_eq_top_of_card_three {V : Type*} [Fintype V] (r : Setoid V)
    (hcard : Nat.card V=3) (hother : ∀a : V,∃b : V,b≠a ∧r.r b a) : r=⊤:=by
  apply le_antisymm le_top
  intro a b _
  exact related_of_card_three r hcard hother a b

end EllipsoidFitting.Graph.FiniteThreePoint

end

/-! ## `tree_attachment_paths` -/

section

/-! # True maximal attachment paths in a finite tree

Every edge extends to a simple path between actual attachments if all
nonattachment vertices have degree two. The path retains its original
vertices and edge list; no abstract reconstruction or counting hypothesis
is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.TreeAttachments

variable {V : Type*} [Fintype V]

def InteriorAvoids (G : SimpleGraph V) (A : Finset V) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ z∈p.support,z≠u → z≠v → z∉A

/-- A nonattachment endpoint of a nonempty path extends through its other
actual neighbor. Acyclicity, rather than a guessed fresh vertex, proves
that neighbor is outside the path. -/
theorem extend_start (G : SimpleGraph V) (hG : G.IsAcyclic) (A : Finset V)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (_hn : ¬p.Nil)
    (hfree : InteriorAvoids G A p) (hu : u∉A) (hdeg : G.degree u=2) :
    ∃ t : V,∃ ht : G.Adj t u,t∉p.support ∧ InteriorAvoids G A (p.cons ht) := by
  classical
  have hc : 1 < (G.neighborFinset u).card := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree,hdeg] using (by omega : 1 < 2)
  obtain ⟨t,ht,htne⟩ := Finset.exists_mem_ne hc p.snd
  have hut : G.Adj u t := by simpa only [SimpleGraph.mem_neighborFinset] using ht
  have hnot : t∉p.support := fun hm => htne (hG.eq_snd_of_adj_start hp hut hm)
  refine ⟨t,hut.symm,hnot,?_⟩
  intro z hz hzt hzv
  have hzp : z∈p.support := by
    simpa only [SimpleGraph.Walk.support_cons,List.mem_cons,hzt,false_or] using hz
  by_cases hzu : z=u
  · simpa only [hzu] using hu
  · exact hfree z hzp hzu hzv

abbrev PathRecord (G : SimpleGraph V) := Σ u : V,Σ v : V,G.Path u v

def pathRecordLength (G : SimpleGraph V) (q : PathRecord G) : ℕ := q.2.2.val.length

def PathCandidate (G : SimpleGraph V) (A : Finset V) (edge : Sym2 V) (q : PathRecord G) : Prop :=
  edge∈q.2.2.val.edges ∧ InteriorAvoids G A q.2.2.val

noncomputable def pathCandidates (G : SimpleGraph V) (A : Finset V) (edge : Sym2 V) :
    Finset (PathRecord G) := Finset.univ.filter (PathCandidate G A edge)

private theorem maximal_candidate_start_mem (G : SimpleGraph V) (hG : G.IsTree)
    (A : Finset V) (hdegree : ∀ u : V,u∉A → G.degree u=2) (edge : Sym2 V)
    (q : PathRecord G) (hq : PathCandidate G A edge q)
    (hmax : ∀ r : PathRecord G,PathCandidate G A edge r → pathRecordLength G r≤ pathRecordLength G q) :
    q.1∈A := by
  classical
  by_contra hu
  have hn : ¬q.2.2.val.Nil := by
    intro hnil
    have he := hq.1
    rw [SimpleGraph.Walk.edges_eq_nil.mpr hnil] at he
    exact List.not_mem_nil he
  obtain ⟨t,ht,hnot,hfree⟩ := extend_start G hG.isAcyclic A q.2.2.val q.2.2.property hn hq.2 hu (hdegree q.1 hu)
  let r : PathRecord G := ⟨t,q.2.1,⟨q.2.2.val.cons ht,q.2.2.property.cons hnot⟩⟩
  have hr : PathCandidate G A edge r := by
    refine ⟨?_,hfree⟩
    exact List.mem_cons_of_mem _ hq.1
  have h := hmax r hr
  change q.2.2.val.length+1≤ q.2.2.val.length at h
  omega

/-- Every literal tree edge has a genuine attachment-to-attachment path
covering it, whose internal vertices are all nonattachments. -/
theorem exists_attachment_path_through_edge (G : SimpleGraph V) (hG : G.IsTree)
    (A : Finset V) (hdegree : ∀ u : V,u∉A → G.degree u=2)
    (x y : V) (hxy : G.Adj x y) :
    ∃ (u v : V) (p : G.Walk u v),u∈A ∧ v∈A ∧ u≠v ∧ p.IsPath ∧
      s(x,y)∈p.edges ∧ InteriorAvoids G A p := by
  classical
  let q0 : PathRecord G := ⟨x,y,SimpleGraph.Path.singleton hxy⟩
  have h0 : PathCandidate G A s(x,y) q0 := by
    constructor
    · simp [q0,SimpleGraph.Path.singleton_coe]
    · intro z hz hzx hzy
      simp only [q0,SimpleGraph.Path.singleton_coe,SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
      exact False.elim (hz.elim hzx hzy)
  have hne : (pathCandidates G A s(x,y)).Nonempty :=
    ⟨q0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩⟩
  obtain ⟨q,hq,hmax⟩ := (pathCandidates G A s(x,y)).exists_max_image (pathRecordLength G) hne
  have hqc : PathCandidate G A s(x,y) q := (Finset.mem_filter.mp hq).2
  have hm (r : PathRecord G) (hr : PathCandidate G A s(x,y) r) :
      pathRecordLength G r≤ pathRecordLength G q :=
    hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)
  have hu := maximal_candidate_start_mem G hG A hdegree s(x,y) q hqc hm
  let qr : PathRecord G := ⟨q.2.1,q.1,q.2.2.reverse⟩
  have hqr : PathCandidate G A s(x,y) qr := by
    constructor
    · change s(x,y)∈q.2.2.val.reverse.edges
      simpa only [SimpleGraph.Walk.edges_reverse,List.mem_reverse] using hqc.1
    · intro z hz hzv hzu
      apply hqc.2 z _ hzu hzv
      change z∈q.2.2.val.reverse.support at hz
      simpa only [SimpleGraph.Walk.support_reverse,List.mem_reverse] using hz
  have hmr (r : PathRecord G) (hr : PathCandidate G A s(x,y) r) :
      pathRecordLength G r≤ pathRecordLength G qr := by
    change pathRecordLength G r≤ q.2.2.val.reverse.length
    rw [SimpleGraph.Walk.length_reverse]
    exact hm r hr
  have hv := maximal_candidate_start_mem G hG A hdegree s(x,y) qr hqr hmr
  have endpoints_ne {u v : V} (p : G.Walk u v) (hp : p.IsPath)
      (he : s(x,y)∈p.edges) : u≠v := by
    intro huv
    subst v
    have hn : p.Nil := SimpleGraph.Walk.isPath_iff_nil.mp hp
    rw [SimpleGraph.Walk.edges_eq_nil.mpr hn] at he
    exact List.not_mem_nil he
  have huv : q.1≠q.2.1 := endpoints_ne q.2.2.val q.2.2.property hqc.1
  exact ⟨q.1,q.2.1,q.2.2.val,hu,hv,huv,q.2.2.property,hqc.1,hqc.2⟩

end EllipsoidFitting.Graph.TreeAttachments

end

/-! ## `uniform_average` -/

section

/-! Finite uniform averages for paired-index tensor contraction. They
allow successive Cauchy--Schwarz along the genuine shared coordinates
without counting unused coordinates as additional dimension losses. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def uniformAverage (f : A → ℝ) : ℝ:=
  (Fintype.card A : ℝ)⁻¹*∑a : A,f a

 theorem uniformAverage_nonneg {f : A → ℝ} (hf : ∀a,0≤ f a) :
    0≤ uniformAverage f:=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun a _=>hf a))

 theorem uniformAverage_mono {f g : A → ℝ} (h : ∀a,f a≤ g a) :
    uniformAverage f≤ uniformAverage g:=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _=>h a)) (inv_nonneg.mpr (Nat.cast_nonneg _))

 theorem uniformAverage_const [Nonempty A] (c : ℝ) : uniformAverage (fun _ : A=>c)=c:=by
  have hcard : (Fintype.card A : ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  simp only [uniformAverage,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ hcard,one_mul]

 theorem uniformAverage_mul_const (f : A → ℝ) (c : ℝ) :
    uniformAverage (fun a=>f a*c)=uniformAverage f*c:=by
  unfold uniformAverage
  rw [←Finset.sum_mul]
  ring

 theorem uniformAverage_const_mul (f : A → ℝ) (c : ℝ) :
    uniformAverage (fun a=>c*f a)=c*uniformAverage f:=by
  unfold uniformAverage
  rw [←Finset.mul_sum]
  ring

 theorem abs_uniformAverage_le (f : A → ℝ) :
    |uniformAverage f|≤ uniformAverage (fun a=>|f a|):=by
  unfold uniformAverage
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

 theorem uniformAverage_equiv (e : A≃B) (f : B → ℝ) :
    uniformAverage (fun a=>f (e a))=uniformAverage f:=by
  unfold uniformAverage
  rw [Fintype.card_congr e,e.sum_comp]

 theorem uniformAverage_prod (f : A×B → ℝ) :
    uniformAverage f=uniformAverage (fun a : A=>uniformAverage (fun b : B=>f (a,b))):=by
  unfold uniformAverage
  rw [Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type,←Finset.mul_sum]
  ring

 theorem uniformAverage_cauchy_schwarz_sq (f g : A → ℝ) :
    (uniformAverage (fun a=>f a*g a))^2≤
      uniformAverage (fun a=>(f a)^2)*uniformAverage (fun a=>(g a)^2):=by
  have hh:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A) f g
  have hm:=mul_le_mul_of_nonneg_left hh (sq_nonneg (Fintype.card A : ℝ)⁻¹)
  unfold uniformAverage
  convert hm using 1 <;> ring

 theorem abs_uniformAverage_mul_le (f g : A → ℝ) :
    |uniformAverage (fun a=>f a*g a)|≤
      Real.sqrt (uniformAverage (fun a=>(f a)^2))*
        Real.sqrt (uniformAverage (fun a=>(g a)^2)):=by
  have hf:=uniformAverage_nonneg (fun a=>sq_nonneg (f a))
  have hg:=uniformAverage_nonneg (fun a=>sq_nonneg (g a))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hf,Real.sq_sqrt hg]
  exact uniformAverage_cauchy_schwarz_sq f g

 theorem abs_uniformAverage_le_sqrt_square [Nonempty A] (f : A → ℝ) :
    |uniformAverage f|≤ Real.sqrt (uniformAverage (fun a=>(f a)^2)):=by
  have hh:=abs_uniformAverage_mul_le f (fun _=>1)
  simpa only [mul_one,one_pow,uniformAverage_const,Real.sqrt_one] using hh

end EllipsoidFitting.Graph.FiniteUniformAverage

end

/-! ## `uniform_coordinate_restriction` -/

section

/-! A factor depending on its literal incident coordinates has exactly
the corresponding local square average. Unused coordinates contribute
no artificial tensor dimension. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {E A : Type*} [Fintype E] [Fintype A] [Nonempty A]

 theorem uniformAverage_coordinate_restriction (S : Finset E) (f : (S → A) → ℝ) :
    uniformAverage (fun x : E → A=>f (fun e : S=>x e))=uniformAverage f:=by
  classical
  let e : (E → A)≃((S → A)×({i : E // i∉S} → A)):=
    Equiv.piEquivPiSubtypeProd (fun i=>i∈S) (fun _=>A)
  calc
    _=uniformAverage (fun z : ((S → A)×({i : E // i∉S} → A))=>f z.1):=
      uniformAverage_equiv e (fun z=>f z.1)
    _=uniformAverage (fun x : S → A=>uniformAverage
        (fun _ : {i : E // i∉S} → A=>f x)):=uniformAverage_prod _
    _=_:=by simp_rw [uniformAverage_const]

noncomputable def coordinateExtension (S : Finset E) (a0 : A) (x : S → A) (i : E) : A:=by
  classical
  exact if hi : i∈S then x ⟨i,hi⟩ else a0

 theorem uniformAverage_square_eq_local (S : Finset E) (a0 : A)
    (F : (E → A) → ℝ)
    (hdep : ∀x y : E → A,(∀i∈S,x i=y i)→ F x=F y) :
    uniformAverage (fun x : E → A=>(F x)^2)=
      uniformAverage (fun x : S → A=>(F (coordinateExtension S a0 x))^2):=by
  classical
  have he (x : E → A) : F x=F (coordinateExtension S a0 (fun i : S=>x i)):=by
    apply hdep
    intro i hi
    simp only [coordinateExtension,dite_eq_left hi]
  calc
    _=uniformAverage (fun x : E → A=>(F (coordinateExtension S a0 (fun i : S=>x i)))^2):=by
      apply congrArg uniformAverage
      funext x
      rw [he x]
    _=_:=uniformAverage_coordinate_restriction (A:=A) S
      (fun x : S → A=>(F (coordinateExtension S a0 x))^2)

end EllipsoidFitting.Graph.FiniteUniformAverage

end
