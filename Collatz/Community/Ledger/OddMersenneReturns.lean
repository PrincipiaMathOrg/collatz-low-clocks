import Collatz.Community.Ledger.MersenneCuts

/-! Ternary inverse runs and a dyadic postcrest fold for odd Mersenne exponents. -/
namespace CollatzConjecture.OddMersenneReturns

open Function TriplingAffineRoute TriplingTowerForkRoute
open private plain full_odd_run phase from Collatz.Community.Ledger.MersenneCuts

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply]; exact (hp n).trans (ih _)

private theorem plus_run {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h u : ℕ) :
    P (3^h*u+1) ↔ P (4^h*u+1) := by
  induction h generalizing u with
  | zero => simp
  | succ h ih =>
    have step := plain hp "DI" (1,3) (1,4) (by decide +kernel) (4^h*u)
    change P (1+3*(4^h*u)) ↔ P (1+4*(4^h*u)) at step
    calc
      P (3^(h+1)*u+1) ↔ P (4^h*(3*u)+1) := by
        simpa only [pow_succ,Nat.mul_assoc] using ih (3*u)
      _ ↔ P (4^(h+1)*u+1) := by
        convert step using 2 <;> ring

/-- The ordinary word is `(DI)^h I^r`. The ternary divisibility is expressed
with its actual cofactor so the strict endpoint is retained at the source. -/
theorem inverse_runs {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h r u z : ℕ) (rz : 0 < r) (zp : 0 < z)
    (div : 3^r*z=2+4^h*u) (cost : 2^r*4^h ≤ 3^r*3^h) :
    0 < 2^r*z-1 ∧ 2^r*z-1 < 3^h*u+1 ∧ (P (3^h*u+1) ↔ P (2^r*z-1)) := by
  have two : 1 < (2:ℕ)^r := one_lt_pow₀ (by decide) (by omega)
  have pz : 1 < 2^r*z := by nlinarith
  have less : (2:ℕ)^r < 3^r := Nat.pow_lt_pow_left (by decide) (by omega)
  have weight := Nat.mul_le_mul_right u cost
  have full : 3^r*(2^r*z) < 3^r*(2+3^h*u) := by
    calc
      3^r*(2^r*z) = 2^r*(3^r*z) := by ring
      _ = 2*2^r+(2^r*4^h)*u := by rw [div]; ring
      _ < 2*3^r+(3^r*3^h)*u := by omega
      _ = 3^r*(2+3^h*u) := by ring
  have end_lt : 2^r*z < 2+3^h*u := by
    by_contra! hn
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (3^r) hn)) full
  have ds := full_odd_run r z zp
  have move := label hp r (2^r*z-1)
  rw [ds] at move
  refine ⟨by omega, by omega, ?_⟩
  exact (plus_run hp h u).trans ((show 4^h*u+1=3^r*z-1 by omega) ▸ move.symm)

theorem matched_runs {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h u z : ℕ) (hp_height : 0 < h) (hz : 0 < z) (link : 3^h*z=2+4^h*u) :
    0 < 2^h*z-1 ∧ 2^h*z-1 < 3^h*u+1 ∧ (P (3^h*u+1) ↔ P (2^h*z-1)) := by
  apply inverse_runs hp h h u z hp_height hz link
  simpa only [←mul_pow] using Nat.pow_le_pow_left (by decide : 2*4 ≤ 3*3) h

private theorem crest_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) : P (2^h-1) ↔ P (3^h-1) := by
  have eqn := full_odd_run h 1 (by decide)
  simp only [Nat.mul_one] at eqn
  simpa only [eqn] using label hp h (2^h-1)

private theorem three_phase (t : ℕ) : ∃ q, (3:ℕ)^(30+64*t)=185+256*q := by
  have h₁ : (3:ℕ)^30 ≡ 185 [MOD 256] := by decide
  have h₂ : (3:ℕ)^64 ≡ 1 [MOD 256] := by decide
  have he : (3:ℕ)^(30+64*t) ≡ 185 [MOD 256] := by
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using h₁.mul (h₂.pow t)
  change 3^(30+64*t)%256=185%256 at he
  exact ⟨3^(30+64*t)/256, by have hh := Nat.mod_add_div (3^(30+64*t)) 256; omega⟩

/-- Every source in the whole exponent shell J=31 mod 64 has an ordinary
label at the preceding, strictly smaller Mersenne source. -/
theorem fold {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (2^(31+64*t)-1) ↔ P (2^(30+64*t)-1) := by
  obtain ⟨q,h⟩ := three_phase t
  have upper := plain hp "HOHHHHHO" (554,768) (20,27) (by decide +kernel) q
  have lower := plain hp "HHHOOOHH" (184,256) (20,27) (by decide +kernel) q
  have shift : (3:ℕ)^(31+64*t)=3*(185+256*q) := by
    rw [show 31+64*t=(30+64*t)+1 by omega,pow_succ,h,Nat.mul_comm]
  have pair := upper.trans lower.symm
  change P (554+768*q) ↔ P (184+256*q) at pair
  have crest : P (3^(31+64*t)-1) ↔ P (3^(30+64*t)-1) := by
    rw [shift,h]
    convert pair using 2 <;> omega
  exact (crest_label hp _).trans (crest.trans (crest_label hp _).symm)

theorem companion109 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) :
    0 < 39149525+60466176*q ∧ 39149525+60466176*q < 41243943+63700992*q ∧
    (P (41243943+63700992*q) ↔ P (39149525+60466176*q)) := by
  exact ⟨by omega, by omega, plain hp "OOOHOOHH" (41243943,63700992) (39149525,60466176) (by decide +kernel) q⟩

theorem companion9013 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) :
    0 < 2378335970+2754990144*q ∧ 2378335970+2754990144*q < 4454350311+5159780352*q ∧
    (P (4454350311+5159780352*q) ↔ P (2378335970+2754990144*q)) := by
  exact ⟨by omega, by omega, plain hp "OOOHOOOHHOHH" (4454350311,5159780352) (2378335970,2754990144) (by decide +kernel) q⟩

theorem fold109_coordinates (t : ℕ) : ∃ q : ℕ,
    2^(56863+139968*t)-1=18882559+53747712*q ∧
    2^(56863+139968*t+1)=27*(1398708+3981312*q)+4 ∧
    56863+139968*t = 31+64*(888+2187*t) := by
  obtain ⟨q,hq⟩ := phase 56850 139968 6561 2305 t (by decide) (by decide) (by decide) (by decide)
  have h : (2:ℕ)^(56863+139968*t)=8192*(2305+6561*q) := by
    rw [show 56863+139968*t=13+(56850+139968*t) by omega,pow_add,hq]
    rfl
  exact ⟨q, by rw [h]; omega, by rw [pow_succ,h]; omega, by omega⟩

theorem fold9013_coordinates (t : ℕ) : ∃ q : ℕ,
    2^(43743+46656*t)-1=3866623+4478976*q ∧
    2^(43743+46656*t+1)-1=7733247+8957952*q ∧
    43743+46656*t=31+64*(683+729*t) := by
  obtain ⟨q,hq⟩ := phase 43732 46656 2187 1888 t (by decide) (by decide) (by decide) (by decide)
  have h : (2:ℕ)^(43743+46656*t)=2048*(1888+2187*q) := by
    rw [show 43743+46656*t=11+(43732+46656*t) by omega,pow_add,hq]
    rfl
  exact ⟨q, by rw [h]; omega, by rw [pow_succ,h]; omega, by omega⟩

#print axioms inverse_runs
#print axioms matched_runs
#print axioms fold
#print axioms companion109
#print axioms companion9013
#print axioms fold109_coordinates
#print axioms fold9013_coordinates

end CollatzConjecture.OddMersenneReturns
