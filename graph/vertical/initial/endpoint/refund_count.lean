import graph.vertical.initial.repeated_survival

/-! # Actual normal-endpoint anchor refunds without a partition premise

Overwrite the marked endpoint coordinates of a restricted packet with an
arbitrary extra vector. Distinct literal old-row anchors force these endpoint
coordinates to be distinct in every valid packet. The output retains the
partition and all Wick decorations and recovers both the original packet
and the overwritten vector. This is one joint finite injection, including
partitions where the anchor constraints are impossible.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open OriginalEstimatesProof.JointRowPartition

noncomputable def overwriteMarkedEndpoints {A : Type*} {t N : ℕ}
    (position : Fin t → A) (f : A → Fin N) (g : Fin t → Fin N) (a : A) : Fin N :=
  if h : ∃ i,position i=a then g (Classical.choose h) else f a

theorem overwriteMarkedEndpoints_at_position {A : Type*} {t N : ℕ}
    (position : Fin t → A) (hinj : Function.Injective position)
    (f : A → Fin N) (g : Fin t → Fin N) (i : Fin t) :
    overwriteMarkedEndpoints position f g (position i)=g i := by
  classical
  have hex : ∃ j,position j=position i := ⟨i,rfl⟩
  rw [overwriteMarkedEndpoints,dite_eq_left hex]
  congr 1
  exact hinj (Classical.choose_spec hex)

theorem overwriteMarkedEndpoints_off_position {A : Type*} {t N : ℕ}
    (position : Fin t → A) (f : A → Fin N) (g : Fin t → Fin N) (a : A)
    (ha : ¬∃ i,position i=a) : overwriteMarkedEndpoints position f g a=f a := by
  simp only [overwriteMarkedEndpoints,dite_eq_right ha]

/-- Recover the overwritten vector at the marked coordinates, and the old
function from its literal anchors there and from the output everywhere else. -/
theorem overwriteMarkedEndpoints_injective {A : Type*} {t N : ℕ}
    (anchor : Fin t ↪ Fin N) (position : Fin t → A) :
    Function.Injective (fun z : {f : A → Fin N // ∀ i,f (position i)=anchor i} ×
      (Fin t → Fin N) => overwriteMarkedEndpoints position z.1.val z.2) := by
  rintro ⟨⟨f,hf⟩,g⟩ ⟨⟨f',hf'⟩,g'⟩ he
  have hposition := endpointPositions_injective_of_distinct_anchors anchor position f hf
  have hgg : g=g' := by
    funext i
    have hh := congrFun he (position i)
    simpa only [overwriteMarkedEndpoints_at_position position hposition] using hh
  have hff : f=f' := by
    funext a
    by_cases ha : ∃ i,position i=a
    · obtain ⟨i,rfl⟩ := ha
      exact (hf i).trans (hf' i).symm
    · have hh := congrFun he a
      simpa only [overwriteMarkedEndpoints_off_position position f g a ha,
        overwriteMarkedEndpoints_off_position position f' g' a ha] using hh
  exact Prod.ext (Subtype.ext hff) hgg

def classPacketEndpoints {M N : ℕ} {R : Setoid (Fin M)}
    (P : ∀ q : Quotient R,ClassPacket N R q) (z : Quotient R × Fin 2) : Fin N :=
  if z.2.val=0 then (P z.1).1 else (P z.1).2.1

def markedEndpointPosition {M t : ℕ} (token : Fin t ↪ Fin M)
    (side : Fin t → Fin 2) (R : Setoid (Fin M)) (i : Fin t) : Quotient R × Fin 2 :=
  (Quotient.mk R (token i),side i)

abbrev EndpointRestrictedActualPacket {M t N : ℕ} (token : Fin t ↪ Fin M)
    (side : Fin t → Fin 2) (anchor : Fin t ↪ Fin N) :=
  {P : ActualPacket M N // ∀ i,
    classPacketEndpoints P.2 (markedEndpointPosition token side P.1 i)=anchor i}

private noncomputable def overwriteClassPacket {M t N : ℕ} {R : Setoid (Fin M)}
    (position : Fin t → Quotient R × Fin 2) (P : ∀ q : Quotient R,ClassPacket N R q)
    (g : Fin t → Fin N) : ∀ q : Quotient R,ClassPacket N R q :=
  fun q => (overwriteMarkedEndpoints position (classPacketEndpoints P) g (q,0),
    overwriteMarkedEndpoints position (classPacketEndpoints P) g (q,1),(P q).2.2)

private theorem overwriteClassPacket_endpoints {M t N : ℕ} {R : Setoid (Fin M)}
    (position : Fin t → Quotient R × Fin 2) (P : ∀ q : Quotient R,ClassPacket N R q)
    (g : Fin t → Fin N) :
    classPacketEndpoints (overwriteClassPacket position P g)=
      overwriteMarkedEndpoints position (classPacketEndpoints P) g := by
  funext z
  rcases z with ⟨q,u⟩
  fin_cases u <;> rfl

/-- The partition is left intact. Only normal endpoint addresses are
rewritten; every original class Wick matching remains in the output. -/
noncomputable def overwriteActualEndpointPacket {M t N : ℕ}
    (token : Fin t ↪ Fin M) (side : Fin t → Fin 2) (anchor : Fin t ↪ Fin N)
    (P : EndpointRestrictedActualPacket token side anchor) (g : Fin t → Fin N) : ActualPacket M N :=
  ⟨P.val.1,overwriteClassPacket (markedEndpointPosition token side P.val.1) P.val.2 g⟩

theorem overwriteActualEndpointPacket_injective {M t N : ℕ}
    (token : Fin t ↪ Fin M) (side : Fin t → Fin 2) (anchor : Fin t ↪ Fin N) :
    Function.Injective (fun z : EndpointRestrictedActualPacket token side anchor × (Fin t → Fin N) =>
      overwriteActualEndpointPacket token side anchor z.1 z.2) := by
  rintro ⟨⟨⟨R,P⟩,hP⟩,g⟩ ⟨⟨⟨S,Q⟩,hQ⟩,g'⟩ he
  have hRS : R=S := congrArg Sigma.fst he
  subst S
  have hpacket : overwriteClassPacket (markedEndpointPosition token side R) P g=
      overwriteClassPacket (markedEndpointPosition token side R) Q g' :=
    eq_of_heq (Sigma.mk.inj he).2
  have hend : overwriteMarkedEndpoints (markedEndpointPosition token side R) (classPacketEndpoints P) g=
      overwriteMarkedEndpoints (markedEndpointPosition token side R) (classPacketEndpoints Q) g' := by
    have hh := congrArg classPacketEndpoints hpacket
    simpa only [overwriteClassPacket_endpoints] using hh
  have hfg :
      ((⟨classPacketEndpoints P,hP⟩ :
        {f : Quotient R × Fin 2 → Fin N // ∀ i,f (markedEndpointPosition token side R i)=anchor i}),g)=
      ((⟨classPacketEndpoints Q,hQ⟩ :
        {f : Quotient R × Fin 2 → Fin N // ∀ i,f (markedEndpointPosition token side R i)=anchor i}),g') :=
    overwriteMarkedEndpoints_injective anchor (markedEndpointPosition token side R) hend
  have hends : classPacketEndpoints P=classPacketEndpoints Q := congrArg (fun z => z.1.val) hfg
  have hgg : g=g' := congrArg Prod.snd hfg
  have hPQ : P=Q := by
    funext q
    apply Prod.ext
    · exact congrFun hends (q,0)
    · apply Prod.ext
      · exact congrFun hends (q,1)
      · exact congrArg (fun F => (F q).2.2) hpacket
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun F => (⟨R,F⟩ : ActualPacket M N)) hPQ
  · exact hgg

/-- One uniform extra N-valued coordinate per distinct literal endpoint
anchor injects into the existing full packet alphabet. -/
theorem endpointRestrictedActualPacket_card_mul_le {M t N : ℕ}
    (token : Fin t ↪ Fin M) (side : Fin t → Fin 2) (anchor : Fin t ↪ Fin N) :
    Nat.card (EndpointRestrictedActualPacket token side anchor)*N^t ≤ Nat.card (ActualPacket M N) := by
  have hh := Nat.card_le_card_of_injective
    (fun z : EndpointRestrictedActualPacket token side anchor × (Fin t → Fin N) =>
      overwriteActualEndpointPacket token side anchor z.1 z.2)
    (overwriteActualEndpointPacket_injective token side anchor)
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using hh

/-- The original joint partition/Wick bound therefore refunds one ambient
address power for each distinct prescribed normal-endpoint anchor. -/
theorem endpointRestrictedActualPacket_card_le {M t N : ℕ}
    (token : Fin t ↪ Fin M) (side : Fin t → Fin 2) (anchor : Fin t ↪ Fin N) (hMN : M ≤ N) :
    Nat.card (EndpointRestrictedActualPacket token side anchor) ≤ 10590^M*N^(2*M-t) := by
  have ht : t ≤ M := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective token token.injective
  have hc := (endpointRestrictedActualPacket_card_mul_le token side anchor).trans
    (card_ActualPacket_le M N hMN)
  by_cases hN : N=0
  · have hM : M=0 := by omega
    have hT : t=0 := by omega
    simpa [hN,hM,hT] using hc
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have htt : t ≤ 2*M := by omega
    have hp : N^(2*M)=N^(2*M-t)*N^t := by
      rw [←pow_add,Nat.sub_add_cancel htt]
    have he : (10590*N^2)^M=(10590^M*N^(2*M-t))*N^t := by
      calc
        (10590*N^2)^M=10590^M*N^(2*M) := by rw [mul_pow,←pow_mul]
        _=(10590^M*N^(2*M-t))*N^t := by rw [hp]; ac_rfl
    rw [he] at hc
    by_contra hn
    have hl : 10590^M*N^(2*M-t) < Nat.card (EndpointRestrictedActualPacket token side anchor) := by omega
    have hstrict := Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (n:=t) hNpos)
    exact (not_lt_of_ge hc) hstrict

end EllipsoidFitting.Graph.InitialRootedWick
