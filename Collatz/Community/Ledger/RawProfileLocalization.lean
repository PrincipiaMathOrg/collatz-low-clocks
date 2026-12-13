import Collatz.Basic

/-!
# Exact raw profile localization (part lean-782f7a7790c9, note n-1e40914c39)

For every `X > 0` with `3 ∤ X`, every binary depth `q`, every ternary address `a < 3^E` and every
bound `L` there is `k > L` with

* `k ≡ a (mod 3^E)`,
* `17 + 243 k = 2^q w` with `w` odd,
* `3^(q+2) w = 2^p X + 1` with `p > 0`.

**Proof (elementary, no group theory).**
* `four_pow_three_pow`: `4^(3^n) = 1 + 3^(n+1) s` with `s ≡ 1 (mod 3)` (cube the previous identity).
* `four_hits`: powers of `4` hit every `u ≡ 1 (mod 3)` modulo `3^(n+1)` (lift one ternary digit at a
  time with `i + 3^n j`, `j ≡ -t (mod 3)`, using `(1+Y)^j ≡ 1 + jY (mod Y²)`).
* `two_hits`: powers of `2` hit every unit modulo `3^(n+1)`; `two_period`: `2^(2·3^n N) ≡ 1`.
* `localize`: solve `2^(p+q) X ≡ 3^(q+2)(17+243a) - 2^q (mod 3^(q+E+7))`, pushing `p` up by whole periods;
  then `w = (2^p X + 1)/3^(q+2)` and `k = (2^q w - 17)/243` work, and `w` is odd because `p > 0`.
-/

namespace CollatzConjecture.RawProfileLocalization

theorem four_pow_three_pow (n : ℕ) : ∃ s : ℤ, (4:ℤ)^(3^n) = 1 + 3^(n+1) * s ∧ s % 3 = 1 := by
  induction n with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨s, hs, hs3⟩ := ih
    refine ⟨s + 3^(n+1)*s^2 + 3^(2*n+1)*s^3, ?_, ?_⟩
    · rw [show (3:ℕ)^(n+1) = 3^n*3 by ring, pow_mul, hs]
      ring
    · have h1 : (3:ℤ)^(n+1)*s^2 = 3*(3^n*s^2) := by ring
      have h2 : (3:ℤ)^(2*n+1)*s^3 = 3*(3^(2*n)*s^3) := by ring
      rw [h1, h2]
      omega

theorem one_add_pow (Y : ℤ) (j : ℕ) : ∃ r : ℤ, (1 + Y)^j = 1 + j*Y + Y^2*r := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + j + Y*r, ?_⟩
    rw [pow_succ, hr]
    push_cast
    ring

/-- Powers of `4` hit every residue `≡ 1 (mod 3)` modulo `3^(n+1)`. -/
theorem four_hits (n : ℕ) : ∀ u : ℤ, u % 3 = 1 → ∃ i : ℕ, (3:ℤ)^(n+1) ∣ 4^i - u := by
  induction n with
  | zero =>
    intro u hu
    refine ⟨0, ?_⟩
    rw [pow_zero, zero_add, pow_one]
    exact Int.dvd_of_emod_eq_zero (by omega)
  | succ n ih =>
    intro u hu
    obtain ⟨i, t, ht⟩ := ih u hu
    obtain ⟨s, hs, hs3⟩ := four_pow_three_pow n
    obtain ⟨r, hr⟩ := one_add_pow (3^(n+1)*s) ((-t) % 3).toNat
    have hjz : ((((-t) % 3).toNat : ℕ) : ℤ) = (-t) % 3 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    generalize ((-t) % 3).toNat = j at hr hjz
    have e : ((j:ℤ)*s*u) % 3 = (j:ℤ) % 3 := by
      rw [Int.mul_emod, Int.mul_emod (j:ℤ) s, hs3, hu]
      simp
    have hdig : (t + j*s*u) % 3 = 0 := by omega
    obtain ⟨z, hz⟩ : ∃ z : ℤ, t + j*s*u = 3*z := ⟨(t + j*s*u)/3, by omega⟩
    have h4i : (4:ℤ)^i = u + 3^(n+1)*t := by linarith
    refine ⟨i + 3^n*j, z + 3^n*(j*s*t + s^2*r*u) + 3^(2*n+1)*t*s^2*r, ?_⟩
    rw [show (4:ℤ)^(i + 3^n*j) = 4^i * (4^(3^n))^j by rw [pow_add, pow_mul], hs, hr, h4i]
    linear_combination (3:ℤ)^(n+1) * hz

theorem two_pow_mod3 (q : ℕ) : (2:ℤ)^q % 3 = 1 ∨ (2:ℤ)^q % 3 = 2 := by
  induction q with
  | zero => left; norm_num
  | succ q ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem coprime32 (a b : ℕ) : IsCoprime ((3:ℤ)^a) ((2:ℤ)^b) :=
  IsCoprime.pow ⟨1, -1, by norm_num⟩

/-- Powers of `2` hit every unit modulo `3^(n+1)`. -/
theorem two_hits (n : ℕ) (u : ℤ) (hu : u % 3 ≠ 0) : ∃ p : ℕ, (3:ℤ)^(n+1) ∣ 2^p - u := by
  rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h | h
  · obtain ⟨i, hi⟩ := four_hits n u h
    refine ⟨2*i, ?_⟩
    have e : (2:ℤ)^(2*i) = 4^i := by rw [pow_mul]; norm_num
    rw [e]
    exact hi
  · obtain ⟨i, hi⟩ := four_hits n (2*u) (by omega)
    obtain ⟨s, hs, -⟩ := four_pow_three_pow n
    have pos : 0 < 3^n := by positivity
    have hi1 : (3:ℤ)^(n+1) ∣ 4^(i + 3^n) - 2*u := by
      have e : (4:ℤ)^(i + 3^n) - 2*u = (4^i - 2*u) + 3^(n+1)*(s*4^i) := by
        rw [show (4:ℤ)^(i + 3^n) = 4^i * 4^(3^n) from pow_add _ _ _, hs]; ring
      rw [e]
      exact dvd_add hi (dvd_mul_right _ _)
    refine ⟨2*(i + 3^n) - 1, ?_⟩
    have e2 : (2:ℤ)^(2*(i + 3^n) - 1) * 2 = 4^(i + 3^n) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul]
      norm_num
    have hd : (3:ℤ)^(n+1) ∣ (2^(2*(i + 3^n) - 1) - u) * 2 := by
      rw [sub_mul, e2, mul_comm u 2]
      exact hi1
    have cop : IsCoprime ((3:ℤ)^(n+1)) 2 := by simpa using coprime32 (n+1) 1
    first
      | exact IsCoprime.dvd_of_dvd_mul_right cop hd
      | exact IsCoprime.dvd_of_dvd_mul_left cop hd
      | exact IsCoprime.dvd_of_dvd_mul_left cop (by rwa [mul_comm] at hd)
      | exact IsCoprime.dvd_of_dvd_mul_right cop (by rwa [mul_comm] at hd)

/-- `2` has period dividing `2·3^n` modulo `3^(n+1)`. -/
theorem two_period (n N : ℕ) : (3:ℤ)^(n+1) ∣ 2^(2*3^n*N) - 1 := by
  obtain ⟨s, hs, -⟩ := four_pow_three_pow n
  have h4 : (2:ℤ)^(2*3^n) = 4^(3^n) := by rw [pow_mul]; norm_num
  rw [pow_mul, h4, hs]
  have := sub_dvd_pow_sub_pow (1 + (3:ℤ)^(n+1)*s) 1 N
  simp only [add_sub_cancel_left, one_pow] at this
  exact (dvd_mul_right _ s).trans this

/-- **Raw profile localization.** -/
theorem localize (X : ℕ) (hX : 0 < X) (hX3 : X % 3 ≠ 0) (q E a : ℕ) (ha : a < 3^E) (L : ℕ) :
    ∃ k w p : ℕ, L < k ∧ k % 3^E = a ∧ 17 + 243*k = 2^q*w ∧ w % 2 = 1 ∧ 0 < p ∧
      3^(q+2)*w = 2^p*X + 1 := by
  -- the unit to hit, modulo `3^(M+1) = 3^(q+2) * 3^(E+5)`
  obtain ⟨M, hM⟩ : ∃ M, M = q + E + 6 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = 17 + 243*a := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = 3^(q+2)*(Y:ℤ) - 2^q := ⟨_, rfl⟩
  have hu3 : u % 3 ≠ 0 := by
    have h2 := two_pow_mod3 q
    have e : (3:ℤ)^(q+2)*Y = 3*(3^(q+1)*Y) := by ring
    rw [hu, e]
    omega
  obtain ⟨p1, hp1⟩ := two_hits M u hu3
  obtain ⟨f, hf⟩ := two_hits M (X:ℤ) (by omega)
  -- a large exponent in the right class
  obtain ⟨S, hS⟩ : ∃ S, S = 3^(q+2)*(Y + 3^(E+5)*(L+1)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = f + q + S + 1 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = 2*3^M*N := ⟨_, rfl⟩
  have hbig : 2*N ≤ Φ := by
    rw [hΦ]
    exact Nat.mul_le_mul_right N (by have := Nat.one_le_pow M 3 (by norm_num); omega)
  obtain ⟨p, hp⟩ : ∃ p, p = p1 + Φ - f - q := ⟨_, rfl⟩
  have hpq : p + q + f = p1 + Φ := by omega
  have hpN : N ≤ p := by omega
  have hp0 : 0 < p := by omega
  -- the congruence `2^(p+q) X ≡ u`
  have key : (3:ℤ)^(M+1) ∣ 2^(p+q)*X - u := by
    have h : (2:ℤ)^(p+q)*2^f = 2^p1*2^Φ := by rw [← pow_add, ← pow_add, hpq]
    have e : (2:ℤ)^(p+q)*X - u =
        -(2^(p+q) * (2^f - X)) + 2^p1*(2^Φ - 1) + (2^p1 - u) := by
      linear_combination h
    rw [e]
    have hper : (3:ℤ)^(M+1) ∣ 2^Φ - 1 := by rw [hΦ]; exact two_period M N
    exact dvd_add (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right hf _))
      (dvd_mul_of_dvd_right hper _)) hp1
  have key2 : (3:ℤ)^(q+2) * 3^(E+5) ∣ 2^q*((2^p*X + 1 : ℕ):ℤ) - 3^(q+2)*Y := by
    have e1 : (3:ℤ)^(q+2) * 3^(E+5) = 3^(M+1) := by
      rw [← pow_add]; congr 1; omega
    have e2 : (2:ℤ)^q*((2^p*X + 1 : ℕ):ℤ) - 3^(q+2)*Y = 2^(p+q)*X - u := by
      rw [hu]; push_cast; ring
    rw [e1, e2]
    exact key
  -- `w`
  have d1 : (3:ℤ)^(q+2) ∣ ((2^p*X + 1 : ℕ):ℤ) * 2^q := by
    have h1 := (dvd_mul_right ((3:ℤ)^(q+2)) (3^(E+5))).trans key2
    have h2 := dvd_add h1 (dvd_mul_right ((3:ℤ)^(q+2)) (Y:ℤ))
    rw [sub_add_cancel, mul_comm ((2:ℤ)^q)] at h2
    exact h2
  have d2 : (3:ℤ)^(q+2) ∣ ((2^p*X + 1 : ℕ):ℤ) := by
    have cop := coprime32 (q+2) q
    first
      | exact IsCoprime.dvd_of_dvd_mul_right cop d1
      | exact IsCoprime.dvd_of_dvd_mul_left cop d1
      | exact IsCoprime.dvd_of_dvd_mul_left cop (by rwa [mul_comm] at d1)
      | exact IsCoprime.dvd_of_dvd_mul_right cop (by rwa [mul_comm] at d1)
  have d3 : 3^(q+2) ∣ 2^p*X + 1 := by exact_mod_cast d2
  obtain ⟨w, hw⟩ : ∃ w, 3^(q+2)*w = 2^p*X + 1 := ⟨_, Nat.mul_div_cancel' d3⟩
  -- `w` is odd
  have hodd : w % 2 = 1 := by
    have h2 : 2 ∣ 2^p*X := Dvd.dvd.mul_right (dvd_pow_self 2 hp0.ne') X
    have h3 : 3^(q+2) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have h4 := Nat.mul_mod (3^(q+2)) w 2
    rw [h3, hw] at h4
    omega
  -- `w` is large
  have hwbig : Y + 3^(E+5)*(L+1) < w := by
    have c1 : p < 2^p := Nat.lt_two_pow_self
    have c2 : 2^p ≤ 2^p*X := Nat.le_mul_of_pos_right _ hX
    have c3 : 3^(q+2)*(Y + 3^(E+5)*(L+1)) < 3^(q+2)*w := by
      rw [← hS, hw]; omega
    exact Nat.lt_of_mul_lt_mul_left c3
  -- the ternary address
  have d4 : (3:ℤ)^(E+5) ∣ 2^q*(w:ℤ) - Y := by
    have e : (2:ℤ)^q*((2^p*X + 1 : ℕ):ℤ) - 3^(q+2)*Y = 3^(q+2)*(2^q*w - Y) := by
      rw [← hw]; push_cast; ring
    rw [e] at key2
    exact (mul_dvd_mul_iff_left (by positivity)).mp key2
  obtain ⟨c, hc⟩ := d4
  have hYw : Y < 2^q*w := by
    have := Nat.le_mul_of_pos_left w (show 0 < 2^q by positivity)
    omega
  have hYwz : (Y:ℤ) < 2^q*w := by exact_mod_cast hYw
  have hc0 : 0 ≤ c := by
    have hpos : (0:ℤ) < 3^(E+5) := by positivity
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m:ℤ) = c := ⟨c.toNat, Int.toNat_of_nonneg hc0⟩
  have heq : 2^q*w = Y + 3^(E+5)*m := by
    have : ((2^q*w : ℕ):ℤ) = ((Y + 3^(E+5)*m : ℕ):ℤ) := by
      push_cast
      rw [hm]
      linarith
    exact_mod_cast this
  have h243 : 3^(E+5) = 243*3^E := by ring
  refine ⟨a + 3^E*m, w, p, ?_, ?_, ?_, hodd, hp0, hw⟩
  · have c1 : 3^(E+5)*(L+1) < 3^(E+5)*m := by
      have := Nat.le_mul_of_pos_left w (show 0 < 2^q by positivity)
      omega
    have c2 := Nat.lt_of_mul_lt_mul_left c1
    have c3 : m ≤ 3^E*m := Nat.le_mul_of_pos_left m (by positivity)
    omega
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ha
  · rw [heq, hY, h243]
    ring

#print axioms four_hits
#print axioms two_hits
#print axioms localize

end CollatzConjecture.RawProfileLocalization
