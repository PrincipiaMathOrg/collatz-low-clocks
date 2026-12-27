import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Generic affine-cylinder refinement for pairs of shortcut arms

Part `lean-e59fa250a9ff`, after kelvinleung's finite greedy route (note n-5617059d7f) and
the staged concrete slice `Row314AffineCylinderConcrete` (clock 10, `j = 808 mod 1024`).

Work with the integer formula `Tz n = if n % 2 = 0 then n / 2 else (3 n + 1) / 2`, which
agrees with `shortcutStep` on natural numbers.  `Mergeable r b` says: for every affine arm
`x = a + u t` with `u` odd, some dyadic class `t = d + 2^k z` makes `x` and `3^r x + b`
coincide after `k` steps, for every integer `z`.

* `mergeable r b` : every state `(r, b)` is mergeable (the finite greedy route:
  halve even offsets, lower `r` at odd offsets, leave `b = 0` at `r > 0`, at `r = 0` order to
  `b ≥ 0` and lower the positive offset through `r = 1`).
* `refine_pair` : arms `a + 3^i u t`, `c + 3^j u t` (either orientation).
* `refine_sub` : the same inside every subprogression `t = t0 + 2^m w`.
* `refine_list` : any finite list of such pairs, simultaneously, inside every subprogression.
* `nat_refine` : the natural-number form of the single-pair statement of the part.
* `b243_112_refinement` : both b243_112 pairs `(x, 9x-1)`, `(y, 3y+25)`,
  `x = 86315 + 59049 j`, `y = 243 x - 37`, merge simultaneously on a dyadic subclass of
  every `j = j0 + 2^m z`.
* `b243_112_paid_subprogression` : a predicate implied by simultaneous merger (at any clock)
  holds on a dyadic subclass of every `j = j0 + 2^m z`.  The identification with the actual
  Paid predicate is an explicit hypothesis.
-/

namespace CollatzConjecture

namespace AffineCylinderRefinement

open Function

/-- The integer formula for the shortcut step. -/
def Tz (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem Tz_two_mul (w : ℤ) : Tz (2 * w) = w := by
  unfold Tz; split_ifs <;> omega

theorem Tz_two_mul_add_one (w : ℤ) : Tz (2 * w + 1) = 3 * w + 2 := by
  unfold Tz; split_ifs <;> omega

theorem pow_three_mod_two (r : ℕ) : (3 : ℤ) ^ r % 2 = 1 := by
  have : Odd ((3 : ℤ) ^ r) := Odd.pow ⟨1, by norm_num⟩
  exact Int.odd_iff.mp this

/-- The state `(r, b)`: every odd-slope arm `x` has a dyadic class on which `x` and
`3^r x + b` merge. -/
def Mergeable (r : ℕ) (b : ℤ) : Prop :=
  ∀ a u : ℤ, u % 2 = 1 → ∃ k d : ℕ, d < 2 ^ k ∧ ∀ z : ℤ,
    Tz^[k] (a + u * (d + 2 ^ k * z)) = Tz^[k] (3 ^ r * (a + u * (d + 2 ^ k * z)) + b)

theorem split (a u : ℤ) (hu : u % 2 = 1) (p : ℤ) (hp : p = 0 ∨ p = 1) :
    ∃ d0 : ℕ, d0 < 2 ∧ (a + u * d0) % 2 = p := by
  by_cases ha : a % 2 = p
  · exact ⟨0, by norm_num, by simp only [Nat.cast_zero, mul_zero, add_zero]; exact ha⟩
  · exact ⟨1, by norm_num, by simp only [Nat.cast_one, mul_one]; omega⟩

/-- One even step of the greedy route. -/
theorem lift_even {r j : ℕ} {b b' : ℤ}
    (hrel : ∀ y : ℤ, Tz (3 ^ r * (2 * y) + b) = 3 ^ j * Tz (2 * y) + b')
    (h : Mergeable j b') : Mergeable r b := by
  intro a u hu
  obtain ⟨d0, hd0, hc⟩ := split a u hu 0 (Or.inl rfl)
  obtain ⟨k, d, hd, hz⟩ := h ((a + u * d0) / 2) u hu
  refine ⟨k + 1, d0 + 2 * d, ?_, fun z => ?_⟩
  · rw [pow_succ]; omega
  · have hx : a + u * (((d0 + 2 * d : ℕ) : ℤ) + 2 ^ (k + 1) * z)
        = 2 * ((a + u * d0) / 2 + u * (d + 2 ^ k * z)) := by
      have h2 : 2 * ((a + u * d0) / 2) = a + u * d0 := by omega
      push_cast
      linear_combination (-1 : ℤ) * h2
    rw [hx, iterate_succ_apply, iterate_succ_apply, hrel, Tz_two_mul]
    exact hz z

/-- One odd step of the greedy route. -/
theorem lift_odd {r j : ℕ} {b b' : ℤ}
    (hrel : ∀ y : ℤ, Tz (3 ^ r * (2 * y + 1) + b) = 3 ^ j * Tz (2 * y + 1) + b')
    (h : Mergeable j b') : Mergeable r b := by
  intro a u hu
  obtain ⟨d0, hd0, hc⟩ := split a u hu 1 (Or.inr rfl)
  have h3u : (3 * u) % 2 = 1 := by omega
  obtain ⟨k, d, hd, hz⟩ := h (3 * ((a + u * d0) / 2) + 2) (3 * u) h3u
  refine ⟨k + 1, d0 + 2 * d, ?_, fun z => ?_⟩
  · rw [pow_succ]; omega
  · have hx : a + u * (((d0 + 2 * d : ℕ) : ℤ) + 2 ^ (k + 1) * z)
        = 2 * ((a + u * d0) / 2 + u * (d + 2 ^ k * z)) + 1 := by
      have h2 : 2 * ((a + u * d0) / 2) + 1 = a + u * d0 := by omega
      push_cast
      linear_combination (-1 : ℤ) * h2
    rw [hx, iterate_succ_apply, iterate_succ_apply, hrel, Tz_two_mul_add_one]
    have e : 3 * ((a + u * d0) / 2 + u * (d + 2 ^ k * z)) + 2
        = 3 * ((a + u * d0) / 2) + 2 + 3 * u * (d + 2 ^ k * z) := by ring
    rw [e]
    exact hz z

theorem mergeable_zero_zero : Mergeable 0 0 := by
  intro a u _
  exact ⟨0, 0, by norm_num, fun z => by simp⟩

/-- Orientation at `r = 0`: interchange the two arms. -/
theorem mergeable_neg {b : ℤ} (h : Mergeable 0 b) : Mergeable 0 (-b) := by
  intro a u hu
  obtain ⟨k, d, hd, hz⟩ := h (a - b) u hu
  refine ⟨k, d, hd, fun z => ?_⟩
  have := hz z
  simp only [pow_zero, one_mul] at this ⊢
  rw [show a - b + u * (↑d + 2 ^ k * z) + b = a + u * (↑d + 2 ^ k * z) by ring] at this
  rw [show a + u * (↑d + 2 ^ k * z) + -b = a - b + u * (↑d + 2 ^ k * z) by ring]
  exact this.symm

/-- Halve a nonzero even offset (`p = q = 0`). -/
theorem mergeable_double {r : ℕ} {c : ℤ} (h : Mergeable r c) : Mergeable r (2 * c) :=
  lift_even (j := r) (b' := c) (fun y => by
    rw [show (3 : ℤ) ^ r * (2 * y) + 2 * c = 2 * (3 ^ r * y + c) by ring,
      Tz_two_mul, Tz_two_mul]) h

/-- Lower `r` at an odd offset (`p = 1`, `q = 0`). -/
theorem mergeable_down {r : ℕ} {b : ℤ} (hb : b % 2 = 1)
    (h : Mergeable r ((b - 3 ^ r) / 2)) : Mergeable (r + 1) b :=
  lift_odd (j := r) (b' := (b - 3 ^ r) / 2) (fun y => by
    have hP := pow_three_mod_two r
    rw [Tz_two_mul_add_one,
      show (3 : ℤ) ^ (r + 1) * (2 * y + 1) + b = 6 * (3 ^ r * y) + 3 * 3 ^ r + b by ring,
      show (3 : ℤ) ^ r * (3 * y + 2) = 3 * (3 ^ r * y) + 2 * 3 ^ r by ring]
    generalize (3 : ℤ) ^ r * y = Q
    generalize (3 : ℤ) ^ r = P at hP ⊢
    unfold Tz
    split_ifs <;> omega) h

/-- Leave `b = 0` (`p = q = 1`). -/
theorem mergeable_of_zero_step {r : ℕ} (h : Mergeable r ((1 - 3 ^ r) / 2)) :
    Mergeable r 0 :=
  lift_odd (j := r) (b' := (1 - 3 ^ r) / 2) (fun y => by
    have hP := pow_three_mod_two r
    rw [Tz_two_mul_add_one,
      show (3 : ℤ) ^ r * (2 * y + 1) + 0 = 2 * (3 ^ r * y) + 3 ^ r by ring,
      show (3 : ℤ) ^ r * (3 * y + 2) = 3 * (3 ^ r * y) + 2 * 3 ^ r by ring]
    generalize (3 : ℤ) ^ r * y = Q
    generalize (3 : ℤ) ^ r = P at hP ⊢
    unfold Tz
    split_ifs <;> omega) h

/-- At `r = 0` with odd offset, go up to `r = 1` (`p = 0`, `q = 1`). -/
theorem mergeable_up {b : ℤ} (hb : b % 2 = 1) (h : Mergeable 1 ((3 * b + 1) / 2)) :
    Mergeable 0 b :=
  lift_even (j := 1) (b' := (3 * b + 1) / 2) (fun y => by
    rw [Tz_two_mul, pow_zero, one_mul, pow_one]
    unfold Tz
    split_ifs <;> omega) h

/-- Reduce a nonzero offset of fixed sign to its odd parts. -/
theorem halve (r : ℕ) (s : ℤ) (N : ℕ)
    (hodd : ∀ m : ℕ, m % 2 = 1 → m ≤ N → Mergeable r (s * m)) :
    ∀ m : ℕ, 0 < m → m ≤ N → Mergeable r (s * m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmN
    rcases Nat.even_or_odd' m with ⟨m', rfl | rfl⟩
    · have := ih m' (by omega) (by omega) (by omega)
      have e : s * ((2 * m' : ℕ) : ℤ) = 2 * (s * m') := by push_cast; ring
      rw [e]; exact mergeable_double this
    · exact hodd _ (by omega) hmN

theorem mergeable_zero_nat : ∀ n : ℕ, Mergeable 0 (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using mergeable_zero_zero
      · have := ih m (by omega)
        have e : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
        rw [e]; exact mergeable_double this
    · apply mergeable_up (by push_cast; omega)
      have e : (3 * ((2 * m + 1 : ℕ) : ℤ) + 1) / 2 = 1 * ((3 * m + 2 : ℕ) : ℤ) := by
        push_cast; omega
      rw [e]
      refine halve 1 1 (3 * m + 2) (fun o ho hoN => ?_) (3 * m + 2) (by omega) le_rfl
      have hb : (1 * (o : ℤ)) % 2 = 1 := by omega
      have e2 : ((1 : ℤ) * (o : ℤ) - 3 ^ 0) / 2 = (((o - 1) / 2 : ℕ) : ℤ) := by
        simp only [pow_zero, one_mul]; omega
      have h0 : Mergeable 0 (((1 : ℤ) * (o : ℤ) - 3 ^ 0) / 2) := by
        rw [e2]; exact ih _ (by omega)
      exact mergeable_down (r := 0) hb h0

theorem mergeable_zero (b : ℤ) : Mergeable 0 b := by
  rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
  · exact mergeable_zero_nat n
  · exact mergeable_neg (mergeable_zero_nat n)

/-- Every state `(r, b)` has a finite route to equality. -/
theorem mergeable (r : ℕ) (b : ℤ) : Mergeable r b := by
  induction r generalizing b with
  | zero => exact mergeable_zero b
  | succ r ih =>
    have hne : ∀ c : ℤ, c ≠ 0 → Mergeable (r + 1) c := by
      intro c hc
      rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
      · have := halve (r + 1) 1 n
          (fun o ho _ => mergeable_down (by push_cast; omega) (ih _)) n (by omega) le_rfl
        rwa [one_mul] at this
      · have := halve (r + 1) (-1) n
          (fun o ho _ => mergeable_down (by push_cast; omega) (ih _)) n (by omega) le_rfl
        rwa [neg_one_mul] at this
    by_cases hb : b = 0
    · subst hb
      apply mergeable_of_zero_step
      apply hne
      have h1 : (3 : ℤ) ^ (r + 1) = 3 * 3 ^ r := by ring
      have h2 : (0 : ℤ) < 3 ^ r := by positivity
      omega
    · exact hne b hb

/-- A pair of affine arms with slopes `3^i u`, `3^j u` (`u` odd), in either orientation. -/
theorem refine_pair (a c u : ℤ) (hu : u % 2 = 1) (i j : ℕ) :
    ∃ k d : ℕ, d < 2 ^ k ∧ ∀ z : ℤ,
      Tz^[k] (a + 3 ^ i * u * (d + 2 ^ k * z)) = Tz^[k] (c + 3 ^ j * u * (d + 2 ^ k * z)) := by
  rcases le_total i j with hij | hij
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hodd : (3 ^ i * u) % 2 = 1 := by
      rw [Int.mul_emod, pow_three_mod_two, hu]; norm_num
    obtain ⟨k, d, hd, hz⟩ := mergeable r (c - 3 ^ r * a) a (3 ^ i * u) hodd
    refine ⟨k, d, hd, fun z => ?_⟩
    rw [hz z]; congr 1; ring
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hodd : (3 ^ j * u) % 2 = 1 := by
      rw [Int.mul_emod, pow_three_mod_two, hu]; norm_num
    obtain ⟨k, d, hd, hz⟩ := mergeable r (a - 3 ^ r * c) c (3 ^ j * u) hodd
    refine ⟨k, d, hd, fun z => ?_⟩
    rw [hz z]; congr 1; ring

/-- One step adds a fixed power-of-three multiple of an even displacement. -/
theorem Tz_add_two_mul (c : ℤ) : ∃ p : ℕ, ∀ w : ℤ, Tz (c + 2 * w) = Tz c + 3 ^ p * w := by
  by_cases hc : c % 2 = 0
  · refine ⟨0, fun w => ?_⟩
    rw [pow_zero, one_mul]
    unfold Tz; split_ifs <;> omega
  · refine ⟨1, fun w => ?_⟩
    rw [pow_one]
    unfold Tz; split_ifs <;> omega

/-- `m` steps are affine on each class modulo `2^m`, with a power-of-three slope. -/
theorem iterate_dyadic (m : ℕ) :
    ∀ c : ℤ, ∃ o : ℕ, ∀ y : ℤ, Tz^[m] (c + 2 ^ m * y) = Tz^[m] c + 3 ^ o * y := by
  induction m with
  | zero => intro c; exact ⟨0, fun y => by simp⟩
  | succ m ih =>
    intro c
    obtain ⟨p, hp⟩ := Tz_add_two_mul c
    obtain ⟨o, ho⟩ := ih (Tz c)
    refine ⟨o + p, fun y => ?_⟩
    rw [iterate_succ_apply, iterate_succ_apply,
      show c + 2 ^ (m + 1) * y = c + 2 * (2 ^ m * y) by ring, hp,
      show (3 : ℤ) ^ p * (2 ^ m * y) = 2 ^ m * (3 ^ p * y) by ring, ho, pow_add]
    ring

/-- The pair refinement inside every subprogression `t = t0 + 2^m w`. -/
theorem refine_sub (a c u : ℤ) (hu : u % 2 = 1) (i j : ℕ) (t0 : ℤ) (m : ℕ) :
    ∃ k d : ℕ, d < 2 ^ k ∧ ∀ z : ℤ,
      Tz^[m + k] (a + 3 ^ i * u * (t0 + 2 ^ m * (d + 2 ^ k * z))) =
        Tz^[m + k] (c + 3 ^ j * u * (t0 + 2 ^ m * (d + 2 ^ k * z))) := by
  obtain ⟨o1, h1⟩ := iterate_dyadic m (a + 3 ^ i * u * t0)
  obtain ⟨o2, h2⟩ := iterate_dyadic m (c + 3 ^ j * u * t0)
  obtain ⟨k, d, hd, hz⟩ := refine_pair (Tz^[m] (a + 3 ^ i * u * t0))
    (Tz^[m] (c + 3 ^ j * u * t0)) u hu (o1 + i) (o2 + j)
  refine ⟨k, d, hd, fun z => ?_⟩
  rw [Nat.add_comm m k, iterate_add_apply, iterate_add_apply,
    show a + 3 ^ i * u * (t0 + 2 ^ m * (d + 2 ^ k * z))
      = (a + 3 ^ i * u * t0) + 2 ^ m * (3 ^ i * u * (d + 2 ^ k * z)) by ring,
    show c + 3 ^ j * u * (t0 + 2 ^ m * (d + 2 ^ k * z))
      = (c + 3 ^ j * u * t0) + 2 ^ m * (3 ^ j * u * (d + 2 ^ k * z)) by ring,
    h1, h2,
    show (3 : ℤ) ^ o1 * (3 ^ i * u * (d + 2 ^ k * z)) = 3 ^ (o1 + i) * u * (d + 2 ^ k * z) by
      ring,
    show (3 : ℤ) ^ o2 * (3 ^ j * u * (d + 2 ^ k * z)) = 3 ^ (o2 + j) * u * (d + 2 ^ k * z) by
      ring]
  exact hz z

/-- A merger persists at every later clock. -/
theorem iter_persist {x y : ℤ} {n : ℕ} (h : Tz^[n] x = Tz^[n] y) (K : ℕ) :
    Tz^[n + K] x = Tz^[n + K] y := by
  rw [Nat.add_comm, iterate_add_apply, iterate_add_apply, h]

/-- The pair `q = (a, c, i, j)` of arms `a + 3^i u t`, `c + 3^j u t` merges at clock `n`. -/
def ArmsMerge (u : ℤ) (n : ℕ) (t : ℤ) (q : ℤ × ℤ × ℕ × ℕ) : Prop :=
  Tz^[n] (q.1 + 3 ^ q.2.2.1 * u * t) = Tz^[n] (q.2.1 + 3 ^ q.2.2.2 * u * t)

/-- Any finite list of pairs merges simultaneously on a dyadic subclass of every
subprogression `t = t0 + 2^m w`. -/
theorem refine_list (u : ℤ) (hu : u % 2 = 1) :
    ∀ (l : List (ℤ × ℤ × ℕ × ℕ)) (t0 : ℤ) (m : ℕ), ∃ K D : ℕ, D < 2 ^ K ∧ ∀ z : ℤ,
      ∀ q ∈ l, ArmsMerge u (m + K) (t0 + 2 ^ m * (D + 2 ^ K * z)) q := by
  intro l
  induction l with
  | nil => intro t0 m; exact ⟨0, 0, by norm_num, fun z q hq => by simp at hq⟩
  | cons q l ih =>
    intro t0 m
    obtain ⟨k, d, hd, hz⟩ := refine_sub q.1 q.2.1 u hu q.2.2.1 q.2.2.2 t0 m
    obtain ⟨K, D, hD, hK⟩ := ih (t0 + 2 ^ m * d) (m + k)
    refine ⟨k + K, d + 2 ^ k * D, ?_, fun z q' hq' => ?_⟩
    · calc d + 2 ^ k * D < 2 ^ k + 2 ^ k * D := by omega
        _ = 2 ^ k * (D + 1) := by ring
        _ ≤ 2 ^ k * 2 ^ K := Nat.mul_le_mul_left _ hD
        _ = 2 ^ (k + K) := by rw [pow_add]
    · have hpt : t0 + 2 ^ m * (((d + 2 ^ k * D : ℕ) : ℤ) + 2 ^ (k + K) * z)
          = (t0 + 2 ^ m * d) + 2 ^ (m + k) * (D + 2 ^ K * z) := by
        push_cast; ring
      have hpt' : t0 + 2 ^ m * (((d + 2 ^ k * D : ℕ) : ℤ) + 2 ^ (k + K) * z)
          = t0 + 2 ^ m * (d + 2 ^ k * (D + 2 ^ K * z)) := by
        push_cast; ring
      rcases List.mem_cons.mp hq' with rfl | hmem
      · unfold ArmsMerge
        rw [hpt', show m + (k + K) = (m + k) + K by ring]
        exact iter_persist (hz (D + 2 ^ K * z)) K
      · rw [hpt, show m + (k + K) = (m + k) + K by ring]
        exact hK z q' hmem

/-! ## Natural-number forms -/

theorem Tz_nat (n : ℕ) : Tz n = (shortcutStep n : ℕ) :=
  natCast_shortcutStep_of_mod_two (fun _ => rfl) n

theorem Tz_iterate_nat (k n : ℕ) : Tz^[k] n = (shortcutStep^[k] n : ℕ) :=
  natCast_shortcutIterate Tz_nat k n

theorem nat_merge_of_int {k p q : ℕ} (h : Tz^[k] (p : ℤ) = Tz^[k] (q : ℤ)) :
    shortcutStep^[k] p = shortcutStep^[k] q := by
  rw [Tz_iterate_nat, Tz_iterate_nat] at h
  exact_mod_cast h

/-- The part's single-pair statement over the naturals: for `x = a + s t` with `s` odd and
`3^r x + b ≥ 0` along the arm, some class `t = d + 2^k z` makes the two arms coincide after
`k` shortcut steps. -/
theorem nat_refine (a s r : ℕ) (b : ℤ) (hs : s % 2 = 1)
    (hnn : ∀ t : ℕ, 0 ≤ (3 : ℤ) ^ r * (a + s * t) + b) :
    ∃ k d : ℕ, d < 2 ^ k ∧ ∀ z : ℕ,
      shortcutStep^[k] (a + s * (d + 2 ^ k * z)) =
        shortcutStep^[k] ((3 ^ r * ((a + s * (d + 2 ^ k * z) : ℕ) : ℤ) + b).toNat) := by
  have hs' : (s : ℤ) % 2 = 1 := by omega
  obtain ⟨k, d, hd, hz⟩ := mergeable r b a s hs'
  refine ⟨k, d, hd, fun z => nat_merge_of_int ?_⟩
  have e1 : (((a + s * (d + 2 ^ k * z) : ℕ) : ℤ)) = a + s * (d + 2 ^ k * (z : ℤ)) := by
    push_cast; ring
  have h0 : 0 ≤ (3 : ℤ) ^ r * ((a + s * (d + 2 ^ k * z) : ℕ) : ℤ) + b := by
    have := hnn (d + 2 ^ k * z)
    push_cast at this ⊢
    linarith
  rw [Int.toNat_of_nonneg h0, e1]
  exact hz z

/-! ## The b243_112 pairs -/

/-- The two b243_112 pairs as arms in `j` with `u = 1`:
`x = 86315 + 3^10 j`, `9x - 1 = 776834 + 3^12 j`, `y = 243x - 37 = 20974508 + 3^15 j`,
`3y + 25 = 62923549 + 3^16 j`. -/
def b243Pairs : List (ℤ × ℤ × ℕ × ℕ) :=
  [(86315, 776834, 10, 12), (20974508, 62923549, 15, 16)]

theorem cast_x (J : ℕ) : (((86315 + 59049 * J : ℕ)) : ℤ) = 86315 + 3 ^ 10 * 1 * (J : ℤ) := by
  push_cast; ring

theorem cast_9x (J : ℕ) :
    (((9 * (86315 + 59049 * J) - 1 : ℕ)) : ℤ) = 776834 + 3 ^ 12 * 1 * (J : ℤ) := by
  have h : 1 ≤ 9 * (86315 + 59049 * J) := by omega
  push_cast [Nat.cast_sub h]; ring

theorem cast_y (J : ℕ) :
    (((243 * (86315 + 59049 * J) - 37 : ℕ)) : ℤ) = 20974508 + 3 ^ 15 * 1 * (J : ℤ) := by
  have h : 37 ≤ 243 * (86315 + 59049 * J) := by omega
  push_cast [Nat.cast_sub h]; ring

theorem cast_3y (J : ℕ) :
    (((3 * (243 * (86315 + 59049 * J) - 37) + 25 : ℕ)) : ℤ) =
      62923549 + 3 ^ 16 * 1 * (J : ℤ) := by
  have h : 37 ≤ 243 * (86315 + 59049 * J) := by omega
  push_cast [Nat.cast_sub h]; ring

/-- Both b243_112 pairs merge simultaneously on a dyadic subclass of every
`j = j0 + 2^m z`. -/
theorem b243_112_refinement (j0 m : ℕ) :
    ∃ k d : ℕ, d < 2 ^ k ∧ ∀ z : ℕ,
      shortcutStep^[m + k] (86315 + 59049 * (j0 + 2 ^ m * (d + 2 ^ k * z))) =
          shortcutStep^[m + k] (9 * (86315 + 59049 * (j0 + 2 ^ m * (d + 2 ^ k * z))) - 1) ∧
        shortcutStep^[m + k] (243 * (86315 + 59049 * (j0 + 2 ^ m * (d + 2 ^ k * z))) - 37) =
          shortcutStep^[m + k]
            (3 * (243 * (86315 + 59049 * (j0 + 2 ^ m * (d + 2 ^ k * z))) - 37) + 25) := by
  obtain ⟨K, D, hD, hK⟩ := refine_list 1 (by norm_num) b243Pairs j0 m
  refine ⟨K, D, hD, fun z => ?_⟩
  have hJ : ((j0 + 2 ^ m * (D + 2 ^ K * z) : ℕ) : ℤ) = (j0 : ℤ) + 2 ^ m * (D + 2 ^ K * (z : ℤ)) := by
    push_cast; ring
  have h1 := hK z _ (List.mem_cons_self ..)
  have h2 := hK z _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [ArmsMerge] at h1 h2
  constructor
  · apply nat_merge_of_int
    rw [cast_x, cast_9x, hJ]
    exact h1
  · apply nat_merge_of_int
    rw [cast_y, cast_3y, hJ]
    exact h2

/-- Paid subprogression of every `j = j0 + 2^m z`, under the explicit hypothesis that
simultaneous merger of both b243_112 pairs at some common clock pays `j` (the
identification with the Row314 Paid predicate is not proved here). -/
theorem b243_112_paid_subprogression {P : ℕ → Prop}
    (hP : ∀ j n : ℕ,
      shortcutStep^[n] (86315 + 59049 * j) = shortcutStep^[n] (9 * (86315 + 59049 * j) - 1) →
      shortcutStep^[n] (243 * (86315 + 59049 * j) - 37) =
        shortcutStep^[n] (3 * (243 * (86315 + 59049 * j) - 37) + 25) → P j)
    (j0 m : ℕ) :
    ∃ k d : ℕ, d < 2 ^ k ∧ ∀ z : ℕ, P (j0 + 2 ^ m * (d + 2 ^ k * z)) := by
  obtain ⟨k, d, hd, h⟩ := b243_112_refinement j0 m
  exact ⟨k, d, hd, fun z => hP _ (m + k) (h z).1 (h z).2⟩

end AffineCylinderRefinement

end CollatzConjecture
