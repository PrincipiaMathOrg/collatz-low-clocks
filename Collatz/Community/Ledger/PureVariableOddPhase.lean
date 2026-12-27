import Collatz.Community.Ledger.MonksArithmetic

namespace CollatzConjecture.PureVariableOddPhase

private theorem powCongr {a period n i j : ℕ} (h : a^period ≡ 1 [MOD n])
    (e : i ≡ j [MOD period]) : a^i ≡ a^j [MOD n] := by
  have reduce (v : ℕ) : a^v ≡ a^(v%period) [MOD n] := by
    calc
      a^v = a^(v%period+period*(v/period)) :=
        congrArg (fun k : ℕ => a^k) (Nat.mod_add_div v period).symm
      _ = a^(v%period)*(a^period)^(v/period) := by rw [pow_add,pow_mul]
      _ ≡ a^(v%period) [MOD n] := by
        simpa using (h.pow (v/period)).mul_left (a^(v%period))
  have em : i%period=j%period := e
  have hi := reduce i
  rw [em] at hi
  exact hi.trans (reduce j).symm

private theorem six (j : ℕ) (h : (2:ℕ)^j ≡ 1 [MOD 9]) : j%6=0 := by
  have hx : (2:ℕ)^(j%6) ≡ 1 [MOD 9] :=
    (powCongr (by decide : (2:ℕ)^6 ≡ 1 [MOD 9]) (Nat.mod_modEq j 6)).trans h
  have test : ∀ x : Fin 6, (2:ℕ)^x.val ≡ 1 [MOD 9] → x.val=0 := by decide +kernel
  exact test ⟨j%6,Nat.mod_lt _ (by decide)⟩ hx

private theorem residueMul {c m : ℕ} (cop : c.Coprime m) (b : ℕ) :
    ∃ x : ℕ, c*x ≡ b [MOD m] := by
  let y := Nat.chineseRemainder cop 0 b
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp y.prop.1
  exact ⟨x,hx ▸ y.prop.2⟩

theorem phase (e a y : ℕ) (base : (2:ℕ)^a ≡ y [MOD 9]) :
    ∃ t₀<3^e, ∀ t : ℕ, t ≡ t₀ [MOD 3^e] →
      (2:ℕ)^(a+66*t) ≡ y [MOD 3^(e+2)] := by
  have cop : Nat.Coprime 3 (2^a) := (by decide : Nat.Coprime 3 2).pow_right a
  have unit : ¬3 ∣ 2^a := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp cop
  have uy : ¬3 ∣ y := by
    intro bad
    have hy := (base.of_dvd (by decide : 3∣9)).trans (Nat.modEq_zero_iff_dvd.mpr bad)
    exact unit (Nat.modEq_zero_iff_dvd.mp hy)
  obtain ⟨j,_,orig⟩ := Monks.two_power_unit_multiple (e+2) (2^a) y 0 unit uy
  have red := (orig.of_dvd (pow_dvd_pow 3 (by omega : 2≤e+2))).trans base.symm
  have rr : (2:ℕ)^a*(2^j) ≡ (2:ℕ)^a*1 [MOD 9] := by
    rw [mul_comm (2^a) (2^j),mul_one]
    exact red
  have cop9 : Nat.Coprime 9 (2^a) := (by decide : Nat.Coprime 9 2).pow_right a
  have div6 := six j (Nat.ModEq.cancel_left_of_coprime cop9 rr)
  obtain ⟨u,hu⟩ := residueMul ((by decide : Nat.Coprime 11 3).pow_right e) (j/6)
  refine ⟨u%3^e,Nat.mod_lt _ (by positivity),?_⟩
  intro t ht
  have rise := ((ht.trans (Nat.mod_modEq u (3^e))).mul_left 11).trans hu
  have exp : 66*t ≡ j [MOD 6*3^e] := by
    change (66*t)%(6*3^e)=j%(6*3^e)
    have ej : j=6*(j/6) := by omega
    rw [show 66*t=6*(11*t) by ring,ej,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact congrArg (fun x : ℕ => 6*x) rise
  have period := Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right (e+2))
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0<e+2),
    show (3:ℕ)^(e+2-1)*(3-1)=6*3^e by rw [show e+2-1=e+1 by omega,pow_succ];ring] at period
  calc
    (2:ℕ)^(a+66*t) = 2^a * 2^(66*t) := pow_add ..
    _ ≡ y [MOD 3^(e+2)] := ((powCongr period exp).mul_left (2^a)).trans (by simpa [Nat.mul_comm] using orig)

#print axioms phase
end CollatzConjecture.PureVariableOddPhase
