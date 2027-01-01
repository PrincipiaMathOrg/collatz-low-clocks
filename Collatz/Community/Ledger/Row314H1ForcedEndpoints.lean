/- H1 (s,m) forced endpoint identities (lean-4db297d2c376).

   Standalone, no imports.  For X = 37 + 243q = 2^s * m with m odd,
   the two H1 arms L = 107 + 729q = 3X - 4 and U = 935 + 6561q = 27X - 64
   have forced initial shortcut segments.  The scaled integer identities
   256 * T^2 L = 81 * B + 206 and 4096 * T^6 U = 729 * B + 62, where
   B = 82 + 576q, are the integer forms of
   T^2 L = 81B/256 + 103/128 and T^6 U = 729B/4096 + 31/2048.
   This is endpoint arithmetic only; it does not discharge any callback. -/
namespace Row314H1ForcedEndpoints

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Iterate the shortcut step. -/
def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

theorem iter_succ_right (n x : Nat) : iter (n + 1) x = T (iter n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      show iter (n + 1) (T x) = T (iter n (T x))
      exact ih (x := T x)

theorem iter_add (a b x : Nat) : iter (a + b) x = iter b (iter a x) := by
  induction b with
  | zero => simp [iter]
  | succ b ih =>
      have e : a + (b + 1) = (a + b) + 1 := by omega
      rw [e, iter_succ_right, ih, iter_succ_right]

theorem T_two_mul (a : Nat) : T (2 * a) = a := by
  unfold T
  simp

theorem T_two_mul_add_one (a : Nat) : T (2 * a + 1) = 3 * a + 2 := by
  unfold T
  have h : (2 * a + 1) % 2 ≠ 0 := by omega
  simp
  omega

/-- One rising step for a form `C * 2^(a+1) * m - 1` with `C, m` positive. -/
theorem T_rising (C a m : Nat) (hC : 0 < C) (hm : 0 < m) :
    T (C * 2 ^ (a + 1) * m - 1) = (3 * C) * 2 ^ a * m - 1 := by
  have hpos : 0 < C * 2 ^ a * m := by
    apply Nat.mul_pos
    · apply Nat.mul_pos hC
      exact Nat.pow_pos (show 0 < 2 by decide)
    · exact hm
  have hform : C * 2 ^ (a + 1) * m - 1 = 2 * (C * 2 ^ a * m - 1) + 1 := by
    have hpow : (2 : Nat) ^ (a + 1) = 2 * 2 ^ a := by
      rw [Nat.pow_succ]
      omega
    rw [hpow]
    have : C * (2 * 2 ^ a) * m = 2 * (C * 2 ^ a * m) := by ac_rfl
    rw [this]
    omega
  rw [hform, T_two_mul_add_one]
  have h3 : (3 * C) * 2 ^ a * m = 3 * (C * 2 ^ a * m) := by ac_rfl
  rw [h3]
  omega

/-- Rising segment: `j` shortcut steps multiply the odd coefficient by
`3^j` and halve the power of two `j` times. -/
theorem iter_rising (C a j m : Nat) (hC : 0 < C) (hm : 0 < m) :
    iter j (C * 2 ^ (a + j) * m - 1) = (3 ^ j * C) * 2 ^ a * m - 1 := by
  induction j generalizing C a with
  | zero => simp [iter]
  | succ j ih =>
      have hstep : iter (j + 1) (C * 2 ^ (a + (j + 1)) * m - 1)
          = iter j (T (C * 2 ^ (a + (j + 1)) * m - 1)) := rfl
      rw [hstep]
      have hexp : a + (j + 1) = (a + j) + 1 := by omega
      rw [hexp, T_rising C (a + j) m hC hm]
      have := ih (C := 3 * C) (a := a) (by omega)
      rw [this]
      congr 1
      rw [Nat.pow_succ]
      ac_rfl

/-- Halving segment. -/
theorem iter_halve (k y : Nat) : iter k (2 ^ k * y) = y := by
  induction k generalizing y with
  | zero => simp [iter]
  | succ k ih =>
      show iter k (T (2 ^ (k + 1) * y)) = y
      have hpow : (2 : Nat) ^ (k + 1) * y = 2 * (2 ^ k * y) := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hpow, T_two_mul]
      exact ih y

/-- Lower arm after two steps, in the `s = 2 + a` parametrization. -/
theorem lower_iter_two (q a m : Nat)
    (hX : 37 + 243 * q = 2 ^ (2 + a) * m) :
    iter 2 (107 + 729 * q) = 3 * 2 ^ a * m - 1 := by
  have hL : 107 + 729 * q = 2 * (2 * (3 * 2 ^ a * m - 1)) := by
    have hpow : (2 : Nat) ^ (2 + a) = 4 * 2 ^ a := by
      rw [Nat.pow_add]
    rw [hpow] at hX
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; simp at hX)
    have hpos : 0 < 2 ^ a * m := Nat.mul_pos (Nat.pow_pos (show 0 < 2 by decide)) hm
    have e : 3 * 2 ^ a * m = 3 * (2 ^ a * m) := by rw [Nat.mul_assoc]
    rw [e]
    have e2 : 4 * 2 ^ a * m = 4 * (2 ^ a * m) := by rw [Nat.mul_assoc]
    rw [e2] at hX
    omega
  rw [hL]
  show iter 1 (T (2 * (2 * (3 * 2 ^ a * m - 1)))) = _
  rw [T_two_mul]
  show iter 0 (T (2 * (3 * 2 ^ a * m - 1))) = _
  rw [T_two_mul]
  rfl

/-- Lower rising segment: for `j ≤ a = s - 2`,
`T^(2+j) L = 3^(j+1) * 2^(a-j) * m - 1`. -/
theorem lower_rising (q a j m : Nat) (hj : j ≤ a)
    (hX : 37 + 243 * q = 2 ^ (2 + a) * m) :
    iter (2 + j) (107 + 729 * q) = 3 ^ (j + 1) * 2 ^ (a - j) * m - 1 := by
  rw [iter_add, lower_iter_two q a m hX]
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; simp at hX)
  obtain ⟨b, hb⟩ : ∃ b, a = b + j := ⟨a - j, by omega⟩
  subst hb
  have h := iter_rising 3 b j m (by decide) hm
  rw [show b + j - j = b by omega]
  rw [h]
  have e : (3 : Nat) ^ (j + 1) = 3 ^ j * 3 := by rw [Nat.pow_succ]
  rw [e]

/-- Lower exit height at `j = a = s - 2`: `T^s L = 3^(s-1) * m - 1`
in the `s = 2 + a` parametrization. -/
theorem lower_exit (q a m : Nat)
    (hX : 37 + 243 * q = 2 ^ (2 + a) * m) :
    iter (2 + a) (107 + 729 * q) = 3 ^ (a + 1) * m - 1 := by
  have h := lower_rising q a a m (Nat.le_refl a) hX
  rw [show a - a = 0 by omega] at h
  simpa using h

/-- Scaled integer form of `T^2 L = 81B/256 + 103/128`. -/
theorem lower_scaled (q a m : Nat)
    (hX : 37 + 243 * q = 2 ^ (2 + a) * m) :
    256 * iter 2 (107 + 729 * q) = 81 * (82 + 576 * q) + 206 := by
  rw [lower_iter_two q a m hX]
  have hpow : (2 : Nat) ^ (2 + a) = 4 * 2 ^ a := by
    rw [Nat.pow_add]
  rw [hpow] at hX
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; simp at hX)
  have hpos : 0 < 2 ^ a * m := Nat.mul_pos (Nat.pow_pos (show 0 < 2 by decide)) hm
  have e : 3 * 2 ^ a * m = 3 * (2 ^ a * m) := by rw [Nat.mul_assoc]
  rw [e]
  have e2 : 4 * 2 ^ a * m = 4 * (2 ^ a * m) := by rw [Nat.mul_assoc]
  rw [e2] at hX
  omega

/-- Upper arm after six steps, in the `s = 6 + a` parametrization. -/
theorem upper_iter_six (q a m : Nat)
    (hX : 37 + 243 * q = 2 ^ (6 + a) * m) :
    iter 6 (935 + 6561 * q) = 27 * 2 ^ a * m - 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; simp at hX)
  have hU : 935 + 6561 * q = 2 ^ 6 * (27 * 2 ^ a * m - 1) := by
    have hpow : (2 : Nat) ^ (6 + a) = 64 * 2 ^ a := by
      rw [Nat.pow_add]
    rw [hpow] at hX
    have hpos : 0 < 27 * 2 ^ a * m := by
      apply Nat.mul_pos
      · apply Nat.mul_pos (by decide) (Nat.pow_pos (show 0 < 2 by decide))
      · exact hm
    have e : 64 * 2 ^ a * m = 64 * (2 ^ a * m) := by rw [Nat.mul_assoc]
    rw [e] at hX
    have e2 : 27 * 2 ^ a * m = 27 * (2 ^ a * m) := by rw [Nat.mul_assoc]
    rw [e2]
    omega
  rw [hU, iter_halve]

/-- Upper rising segment: for `j ≤ a = s - 6`,
`T^(6+j) U = 3^(j+3) * 2^(a-j) * m - 1`. -/
theorem upper_rising (q a j m : Nat) (hj : j ≤ a)
    (hX : 37 + 243 * q = 2 ^ (6 + a) * m) :
    iter (6 + j) (935 + 6561 * q) = 3 ^ (j + 3) * 2 ^ (a - j) * m - 1 := by
  rw [iter_add, upper_iter_six q a m hX]
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; simp at hX)
  obtain ⟨b, hb⟩ : ∃ b, a = b + j := ⟨a - j, by omega⟩
  subst hb
  have h := iter_rising 27 b j m (by decide) hm
  rw [show b + j - j = b by omega]
  rw [h]
  have e : (3 : Nat) ^ (j + 3) = 3 ^ j * 27 := by rw [Nat.pow_add]
  rw [e]

/-- Upper exit height at `j = a = s - 6`: `T^s U = 3^(s-3) * m - 1`
in the `s = 6 + a` parametrization. -/
theorem upper_exit (q a m : Nat)
    (hX : 37 + 243 * q = 2 ^ (6 + a) * m) :
    iter (6 + a) (935 + 6561 * q) = 3 ^ (a + 3) * m - 1 := by
  have h := upper_rising q a a m (Nat.le_refl a) hX
  rw [show a - a = 0 by omega] at h
  simpa using h

/-- Scaled integer form of `T^6 U = 729B/4096 + 31/2048`. -/
theorem upper_scaled (q a m : Nat)
    (hX : 37 + 243 * q = 2 ^ (6 + a) * m) :
    4096 * iter 6 (935 + 6561 * q) = 729 * (82 + 576 * q) + 62 := by
  rw [upper_iter_six q a m hX]
  have hpow : (2 : Nat) ^ (6 + a) = 64 * 2 ^ a := by
    rw [Nat.pow_add]
  rw [hpow] at hX
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; simp at hX)
  have hpos : 0 < 2 ^ a * m := Nat.mul_pos (Nat.pow_pos (show 0 < 2 by decide)) hm
  have e : 27 * 2 ^ a * m = 27 * (2 ^ a * m) := by rw [Nat.mul_assoc]
  rw [e]
  have e2 : 64 * 2 ^ a * m = 64 * (2 ^ a * m) := by rw [Nat.mul_assoc]
  rw [e2] at hX
  omega

/-- Forced lower endpoint is below the buyer `B = 82 + 576q`, with ratio
independent of `s` (scaled form above). -/
theorem lower_below_buyer (q a m : Nat)
    (hX : 37 + 243 * q = 2 ^ (2 + a) * m) :
    iter 2 (107 + 729 * q) < 82 + 576 * q := by
  have h := lower_scaled q a m hX
  omega

/-- Forced upper endpoint is below the buyer `B = 82 + 576q`, with ratio
independent of `s` (scaled form above). -/
theorem upper_below_buyer (q a m : Nat)
    (hX : 37 + 243 * q = 2 ^ (6 + a) * m) :
    iter 6 (935 + 6561 * q) < 82 + 576 * q := by
  have h := upper_scaled q a m hX
  omega

end Row314H1ForcedEndpoints

#print axioms Row314H1ForcedEndpoints.lower_rising
#print axioms Row314H1ForcedEndpoints.upper_rising
#print axioms Row314H1ForcedEndpoints.lower_scaled
#print axioms Row314H1ForcedEndpoints.upper_scaled
