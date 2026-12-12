import graph.vertical.initial.row.flag_transport

/-! # Literal marks and copy-major role supports fit the original allowance

The proved support enumeration contributes B^M with M<=3q+r. The literal
marks contribute one further B per copy; refund copy/side choices have
three states per copy. A strict integer row-alphabet margin absorbs all
baseline local polynomial factors at an absolute constant per copy. Only
a local polynomial per excess remains; no extra baseline q-power occurs.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

/-- A numeric version applies uniformly to packet-decoded normal domains,
without indexing the alphabet by a particular rooted pattern. -/
theorem row_constants_le_strict_budget_of_size (M H K Dv : ℕ)
    (hM : M≤ H) (hH : 3*H≤ K*(Dv+2)) :
    10590^M*17010^(H-M)≤26^(K*(Dv+2)) := by
  calc
    _≤(26^3)^M*(26^3)^(H-M) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide : 10590≤26^3) _)
      (Nat.pow_le_pow_left (by decide : 17010≤26^3) _)
    _=26^(3*H) := by rw [←pow_add,←pow_mul,Nat.add_sub_of_le hM]
    _≤_ := Nat.pow_le_pow_right (by decide : 0<26) hH

theorem row_constants_with_cubic_metadata_of_size (M H K Dv B : ℕ)
    (hM : M≤ H) (hH : 3*H≤ K*(Dv+2)) (hB : Dv+2≤ B) :
    B^(3*K)*(10590^M*17010^(H-M))≤474552^K*27^(K*B) := by
  have hc := row_constants_le_strict_budget_of_size M H K Dv hM hH
  have he : (26 : ℕ)^(K*(Dv+2))≤26^(K*B) :=
    Nat.pow_le_pow_right (by decide : 0<26) (Nat.mul_le_mul_left K hB)
  calc
    _≤ B^(3*K)*26^(K*B) := Nat.mul_le_mul_left _ (hc.trans he)
    _=(B^3*26^B)^K := by simp only [mul_pow,←pow_mul];rw [Nat.mul_comm B K]
    _≤(474552*27^B)^K := Nat.pow_le_pow_left (cubic_metadata_mul_twenty_six_pow_le B) K
    _=474552^K*27^(K*B) := by simp only [mul_pow,←pow_mul];rw [Nat.mul_comm B K]

/-- Actual copy-major support entropy is exponential in the number of
copies, with a local polynomial only per excess. -/
theorem trace_support_entropy_le (q r M B : ℕ) (hM : M≤3*q+r) (hB : 1≤ B) :
    2^(2*q+M)*B^M≤8^(2*q)*B^(2*(2*q))*(2*B)^r := by
  have hM' : M≤2*(2*q)+r := by omega
  have htwo : (2 : ℕ)^M≤2^(2*(2*q)+r) := Nat.pow_le_pow_right (by decide : 0<2) hM'
  have hpow : B^M≤ B^(2*(2*q)+r) := pow_le_pow_right' hB hM'
  calc
    _=(2^(2*q)*2^M)*B^M := by rw [pow_add]
    _≤(2^(2*q)*2^(2*(2*q)+r))*B^(2*(2*q)+r) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ htwo) hpow
    _=8^(2*q)*B^(2*(2*q))*(2*B)^r := by
      simp only [pow_add,mul_pow]
      have h8 : (2 : ℕ)^(2*q)*2^(2*(2*q))=8^(2*q) := by
        rw [←pow_add]
        have hn : 2*q+2*(2*q)=3*(2*q) := by omega
        rw [hn,pow_mul]
        rfl
      calc
        _=(2^(2*q)*2^(2*(2*q)))*B^(2*(2*q))*(2^r*B^r) := by ring
        _=_ := by rw [h8]

/-- All literal marks, selected-copy/side bits, copy-major role supports
and uniform packet/normal-cell constants share ONE original27 allowance. -/
theorem joint_literal_support_row_constants_le (q r M H Dv B : ℕ)
    (hM : M≤ H) (hcap : M≤3*q+r) (hH : 3*H≤(2*q)*(Dv+2)) (hB : Dv+2≤ B) :
    (2*Dv+2)^(2*q)*3^(2*q)*(2^(2*q+M)*B^M)*
        (10590^M*17010^(H-M))≤
      (48*474552)^(2*q)*27^((2*q)*B)*(2*B)^r := by
  have hBpos : 1≤ B := by omega
  have hlit : (2*Dv+2)^(2*q)≤2^(2*q)*B^(2*q) := by
    simpa only [mul_pow] using
      Nat.pow_le_pow_left (show 2*Dv+2≤2*B by omega) (2*q)
  have hs := trace_support_entropy_le q r M B hcap hBpos
  have hc := row_constants_with_cubic_metadata_of_size M H (2*q) Dv B hM hH hB
  calc
    _≤(2^(2*q)*B^(2*q))*3^(2*q)*
        (8^(2*q)*B^(2*(2*q))*(2*B)^r)*(10590^M*17010^(H-M)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ hlit) hs)
    _=48^(2*q)*(B^(3*(2*q))*(10590^M*17010^(H-M)))*(2*B)^r := by
      have h48 : (2 : ℕ)^(2*q)*3^(2*q)*8^(2*q)=48^(2*q) := by
        rw [←mul_pow,←mul_pow]
        norm_num
      have hBpow : B^(2*q)*B^(2*(2*q))=B^(3*(2*q)) := by
        rw [←pow_add]
        congr 1
        omega
      calc
        _=(2^(2*q)*3^(2*q)*8^(2*q))*
            ((B^(2*q)*B^(2*(2*q)))*(10590^M*17010^(H-M)))*(2*B)^r := by ring
        _=_ := by rw [h48,hBpow]
    _≤48^(2*q)*(474552^(2*q)*27^((2*q)*B))*(2*B)^r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _=(48^(2*q)*474552^(2*q))*27^((2*q)*B)*(2*B)^r := by ring
    _=_ := by rw [←mul_pow]

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
