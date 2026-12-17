import Collatz.Community.Ledger.Row314FourPortComponent

namespace CollatzConjecture.Row314FixedClockTriple

private theorem halve (s y : ℕ) : shortcutStep^[s] (2^s*y) = y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ,
      show 2^s*2*y = 2*(2^s*y) by ring]
    simpa [shortcutStep, even_two_mul] using ih

private theorem one_odd_word (z y d e : ℕ)
    (eqn : 3*z+2^d = 2^d*(2*(2^e*y))) :
    shortcutStep^[d+1+e] z = y := by
  have dv : 2^d ∣ 3*z := (Nat.dvd_add_iff_left (dvd_refl (2^d))).mpr
    (eqn ▸ dvd_mul_right (2^d) (2*(2^e*y)))
  have cop : Nat.Coprime (2^d) 3 := (by decide : Nat.Coprime 2 3).pow_left d
  obtain ⟨w,hw⟩ := cop.dvd_of_dvd_mul_left dv
  rw [hw] at eqn ⊢
  have cancel : 2^d*(3*w+1) = 2^d*(2*(2^e*y)) := by
    calc
      _ = 3*(2^d*w)+2^d := by ring
      _ = _ := eqn
  have hthree := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<2)) cancel
  have odd : ¬Even w := by rw [Nat.even_iff]; omega
  have step : shortcutStep w = 2^e*y := by
    rw [shortcutStep, ite_eq_right odd, hthree]
    omega
  rw [show d+1+e = e+(1+d) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, halve, Function.iterate_one, step, halve]

/-- A period and one bounded discrete-log witness give a fixed-clock physical
predecessor on the specified progression. The path has exactly one odd step. -/
theorem section_of_log {N M A y d : ℕ} (positive : 0<y) (first : A<M) (bound : d<N)
    (period : 2^N ≡ 1 [MOD 3*M]) (logarithm : 3*A+2^d ≡ y [MOD 3*M]) :
    ∃ k : ℕ, shortcutStep^[N] (A+M*k) = y := by
  have le : 2^d ≤ 2^N*y :=
    (Nat.pow_le_pow_right (by decide : 0<2) bound.le).trans
      (Nat.le_mul_of_pos_right _ positive)
  have mod_sum : (2^N*y-2^d)+2^d ≡ 3*A+2^d [MOD 3*M] := by
    rw [Nat.sub_add_cancel le]
    have hy : 2^N*y ≡ y [MOD 3*M] := by simpa only [one_mul] using period.mul_right y
    exact hy.trans logarithm.symm
  have mod_diff := Nat.ModEq.add_right_cancel' (2^d) mod_sum
  have small : 3*A < 3*M := by omega
  have least : 3*A ≤ 2^N*y-2^d := by
    have h := Nat.mod_le (2^N*y-2^d) (3*M)
    change (2^N*y-2^d)%(3*M)=(3*A)%(3*M) at mod_diff
    rwa [mod_diff,Nat.mod_eq_of_lt small] at h
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add least).mp mod_diff.symm
  let e := N-(d+1)
  have len : d+1+e=N := by dsimp [e]; omega
  have split : 2^N*y = 2^d*(2*(2^e*y)) := by
    conv_lhs => rw [← len, pow_add, pow_succ]
    ring
  refine ⟨k,?_⟩
  rw [← len]
  apply one_odd_word
  calc
    3*(A+M*k)+2^d = (3*A+(3*M)*k)+2^d := by ring
    _ = (2^N*y-2^d)+2^d := by rw [hk]
    _ = 2^N*y := Nat.sub_add_cancel le
    _ = _ := split

private theorem ternary_period (v : ℕ) :
    (2:ℕ)^(2*3^v) ≡ 1 [MOD 3^(v+1)] := by
  obtain ⟨w,hw⟩ := Row314FourPortComponent.TernaryLog.period_form v
  rw [hw]
  simp [Nat.ModEq]

private theorem period118098 : (2:ℕ)^118098 ≡ 1 [MOD 177147] := by
  have per := ternary_period 10
  have e : (2:ℕ)*3^10=118098 := by decide
  have m : (3:ℕ)^(10+1)=177147 := by decide
  rw [e,m] at per
  exact per

private theorem reduce_log {a N M l : ℕ} (hN : 0<N) (period : 2^N ≡ 1 [MOD M])
    (hit : 2^l ≡ a [MOD M]) : ∃ d<N, 2^d ≡ a [MOD M] := by
  refine ⟨l%N,Nat.mod_lt _ hN,?_⟩
  have wrap : 2^l ≡ 2^(l%N) [MOD M] := by
    calc
      2^l = 2^(l%N)*((2^N)^(l/N)) := by
        rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ ≡ _ [MOD M] := by
        simpa only [one_pow,mul_one] using (period.pow (l/N)).mul_left (2^(l%N))
  exact wrap.symm.trans hit

/-- Every positive ternary unit has a predecessor on the concrete synchronized
section at the same prescribed shortcut clock. -/
theorem fixed_section (y : ℕ) (unit : y%3≠0) :
    ∃ k : ℕ, shortcutStep^[118098] (5141+59049*k) = y := by
  obtain ⟨l,hit⟩ := Row314FourPortComponent.TernaryLog.exists_log (y+161724) 10 (by omega)
  change 2^l ≡ y+161724 [MOD 177147] at hit
  obtain ⟨d,hd,log⟩ := reduce_log (N:=118098) (M:=177147) (l:=l) (a:=y+161724)
    (by decide) period118098 hit
  have converted : 3*5141+2^d ≡ y [MOD 177147] := by
    calc
      3*5141+2^d ≡ 15423+(y+161724) [MOD 177147] := log.add_left 15423
      _ = y+177147 := by omega
      _ ≡ y [MOD 177147] := Nat.add_mod_right y 177147
  exact section_of_log (N:=118098) (M:=59049) (A:=5141) (y:=y) (d:=d)
    (by omega) (by decide) hd period118098 converted

/-- The three consecutive physical gates on the original height-one class. -/
def port (i : Fin 3) (k : ℕ) : ℕ :=
  (fun n : ℕ => 9*n-1)^[i.val] (82+576*(89+1024*k))

private theorem translate (a s k : ℕ) (hit : shortcutStep^[16] a = 5141)
    (slope : shortcutSlope 16 a * s = 59049) :
    shortcutStep^[16] (a+2^16*(s*k)) = 5141+59049*k := by
  rw [shortcutIterate_add_pow, hit, ← Nat.mul_assoc, slope]

private theorem port0 (k : ℕ) :
    shortcutStep^[16] (port 0 k) = 5141+59049*k := by
  have start : port 0 k = 51346+2^16*(9*k) := by
    change (82+576*(89+1024*k)) = 51346+65536*(9*k)
    omega
  rw [start]
  exact translate 51346 9 k (by decide +kernel) (by decide +kernel)

private theorem port1 (k : ℕ) :
    shortcutStep^[16] (port 1 k) = 5141+59049*k := by
  have start : port 1 k = 462113+2^16*(81*k) := by
    change (9*(82+576*(89+1024*k))-1) = 462113+65536*(81*k)
    omega
  rw [start]
  exact translate 462113 81 k (by decide +kernel) (by decide +kernel)

private theorem port2 (k : ℕ) :
    shortcutStep^[16] (port 2 k) = 5141+59049*k := by
  have start : port 2 k = 4159016+2^16*(729*k) := by
    change (9*(9*(82+576*(89+1024*k))-1)-1) = 4159016+65536*(729*k)
    omega
  rw [start]
  exact translate 4159016 729 k (by decide +kernel) (by decide +kernel)

theorem chart (i : Fin 3) (k : ℕ) :
    shortcutStep^[16] (port i k) = 5141+59049*k := by
  fin_cases i
  · exact port0 k
  · exact port1 k
  · exact port2 k

/-- All three original physical inputs reach the prescribed unit at exactly
118114 shortcut steps, with the same natural parameter. -/
theorem triple (y : ℕ) (unit : y%3≠0) :
    ∃ k : ℕ, ∀ i : Fin 3, shortcutStep^[118114] (port i k) = y := by
  obtain ⟨k,hk⟩ := fixed_section y unit
  refine ⟨k,fun i => ?_⟩
  change shortcutStep^[118098+16] (port i k) = y
  rw [Function.iterate_add_apply, chart, hk]

#print axioms section_of_log
#print axioms fixed_section
#print axioms chart
#print axioms triple
end CollatzConjecture.Row314FixedClockTriple
