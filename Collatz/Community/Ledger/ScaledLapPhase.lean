import Collatz.Community.Ledger.PureVariableOddCoarse

namespace CollatzConjecture.ScaledLapPhase
open private residueMul from Collatz.Community.Ledger.PureVariableOddPhase

set_option maxHeartbeats 2500000

private theorem mulPhase (E a u y : ℕ) (cop : u.Coprime 3)
    (base : u*2^a ≡ y [MOD 9]) :
    ∃ t₀<3^E, ∀ t, t ≡ t₀ [MOD 3^E] → u*2^(a+66*t) ≡ y [MOD 3^(E+2)] := by
  obtain ⟨v,hv⟩ := residueMul (cop.pow_right (E+2)) y
  have small := base.trans (hv.of_dvd (pow_dvd_pow 3 (by omega : 2≤E+2))).symm
  have init : (2:ℕ)^a ≡ v [MOD 9] :=
    Nat.ModEq.cancel_left_of_coprime (cop.symm.pow_left 2) small
  obtain ⟨t₀,b,all⟩ := PureVariableOddPhase.phase E a v init
  exact ⟨t₀,b,fun t ht => ((all t ht).mul_left u).trans hv⟩

theorem phases (e m a k o u K L r h : ℕ)
    (cp : u.Coprime 3) (lap : (2:ℕ)^k ≡ 3^o [MOD u])
    (baseU : u∣K+L) (base9 : u*2^a ≡ K [MOD 9]) (me : m≤e)
    (centre : u*2^(a+66*r) ≡ K [MOD 3^(m+2)])
    (height : m+2≤o*h) :
    let E := e+o*h
    let target := K*2^(k*h)+(u*3^e+L)*3^(o*h)
    ∃ t₀<3^E, t₀ ≡ r [MOD 3^m] ∧
      target ≡ 0 [MOD u] ∧
      ∀ t, t ≡ t₀ [MOD 3^E] → u*2^(a+k*h+66*t) ≡ target [MOD 3^(E+2)] := by
  let E := e+o*h
  let target := K*2^(k*h)+(u*3^e+L)*3^(o*h)
  let tail := (u*3^e+L)*3^(o*h)
  have v0 : tail ≡ 0 [MOD 3^(m+2)] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 height) _
  have v9 : tail ≡ 0 [MOD 9] :=
    v0.of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ m+2))
  have dh := base9.mul_right (2^(k*h))
  rw [mul_assoc,←pow_add] at dh
  have bg : u*2^(a+k*h) ≡ target [MOD 9] := by
    exact dh.trans (by simpa [target,tail] using (v9.add_left (K*2^(k*h))).symm)
  obtain ⟨t₀,b,each⟩ := mulPhase E (a+k*h) u target cp bg
  have fine := (each t₀ (Nat.ModEq.refl _)).of_dvd
    (pow_dvd_pow 3 (by unfold E; omega : m+2 ≤ E+2))
  have withPow : ((u*2^(a+66*t₀))*2^(k*h)) ≡ K*2^(k*h) [MOD 3^(m+2)] := by
    rw [mul_assoc,←pow_add,show a+66*t₀+k*h=a+k*h+66*t₀ by omega]
    exact fine.trans (by simpa [target,tail] using v0.add_left (K*2^(k*h)))
  rw [mul_comm (u*2^(a+66*t₀)),mul_comm K] at withPow
  have excl : u*2^(a+66*t₀) ≡ K [MOD 3^(m+2)] :=
    Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_left (m+2)).pow_right (k*h)) withPow
  have address := PureVariableOddCoarse.gradeMod m a t₀ r
    (Nat.ModEq.cancel_left_of_coprime (cp.symm.pow_left (m+2)) (excl.trans centre.symm))
  have lapH := lap.pow h
  rw [←pow_mul,←pow_mul] at lapH
  have du : target ≡ 0 [MOD u] := by
    calc
      target ≡ K*3^(o*h)+tail [MOD u] := (lapH.mul_left K).add_right tail
      _ = (u*3^e+(K+L))*3^(o*h) := by unfold tail;ring
      _ ≡ 0 [MOD u] := Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (Nat.dvd_add (dvd_mul_right u (3^e)) baseU) _)
  exact ⟨t₀,b,address,du,each⟩

#print axioms phases
end CollatzConjecture.ScaledLapPhase
