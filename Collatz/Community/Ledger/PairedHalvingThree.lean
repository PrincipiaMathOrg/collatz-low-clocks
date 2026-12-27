import Collatz.Community.Ledger.PairedHalvingOne

/-!
# Opposite pairs t, 9t+2 with halving run exactly three

Write t = 8u with u odd. After three steps the arms are u and 27u+1. Three receivers are used:

* v = 4u, which reaches u after two steps while 9v+2 reaches 27u+2;
* the odd v with 3v+1 = 2u, which reaches u after one step while 9v+2 reaches 9u-1;
* the odd v with 3v+1 = 4u, which reaches u after two steps while 9v+2 reaches 27u-1.

A receiver pays t as soon as 27u+1 matches the corresponding value at a common later time,
above 2. For u = 1 mod 8 the match with 27u+2 takes three steps. For u = 3 mod 4 we use `fork`:
with X = (27u+3)/4, either 3X-1 matches X-1 or 2X-1 matches 6X-1, for every X ≥ 7. Its proof
moves from 2Y to 3Y and ends at an odd X, so the clocks are unbounded. For u = 5 mod 8 the row
t = 40 mod 64 with v = (t-8)/32 applies.

Every t = 8 mod 16 is therefore 8 or 40, or paid, or a non-unit t = 24 mod 96. `Paid` is the
predicate of `PairedHalvingOne`, whose two `Ahead` facts are the hypotheses of
`PowerPairedClock.Least.either`.
-/

namespace CollatzConjecture.PairedHalvingThree

open Function PairedHalvingOne

/-- The two values agree at a common time, above 2. -/
def Sync (x y : ℕ) : Prop :=
  ∃ p, shortcutStep^[p] x = shortcutStep^[p] y ∧ 2 < shortcutStep^[p] x

theorem Sync.back {x y a b : ℕ} (s : Sync x y) (ha : shortcutStep a = x)
    (hb : shortcutStep b = y) : Sync a b := by
  obtain ⟨p, e, g⟩ := s
  refine ⟨p + 1, ?_, ?_⟩
  · rw [iterate_succ_apply, iterate_succ_apply, ha, hb, e]
  · rw [iterate_succ_apply, ha]
    exact g

theorem Sync.back_two {x y a b : ℕ} (s : Sync x y) (ha : shortcutStep^[2] a = x)
    (hb : shortcutStep^[2] b = y) : Sync a b :=
  (s.back ha hb).back rfl rfl

/-- A match after a steps on one side and b < a steps on the other gives `Ahead`. -/
theorem ahead_of_sync {x y c d a b : ℕ} (s : Sync c d) (hx : shortcutStep^[a] x = c)
    (hy : shortcutStep^[b] y = d) (l : b < a) : Ahead x y := by
  obtain ⟨p, e, g⟩ := s
  refine ⟨p + a, p + b, by omega, ?_, ?_⟩
  · rw [iterate_add_apply, iterate_add_apply, hx, hy, e]
  · rw [iterate_add_apply, hx]
    exact g

/-- The fork at X: either 3X-1 matches X-1 or 2X-1 matches 6X-1. -/
def Fork (X : ℕ) : Prop :=
  Sync (3 * X - 1) (X - 1) ∨ Sync (2 * X - 1) (6 * X - 1)

theorem fork_odd {X : ℕ} (h : 7 ≤ X) (o : X % 2 = 1) : Fork X := by
  unfold Fork
  rcases Nat.even_or_odd (X / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- X = 4k+1: 2X-1 and 6X-1 meet after three steps, at 9k+2
    right
    have hX : X = 4 * k + 1 := by omega
    subst hX
    refine ⟨3, ?_, ?_⟩
    · show shortcutStep (shortcutStep (shortcutStep (2 * (4 * k + 1) - 1))) =
        shortcutStep (shortcutStep (shortcutStep (6 * (4 * k + 1) - 1)))
      rw [show 2 * (4 * k + 1) - 1 = 2 * (4 * k) + 1 by omega,
        show 6 * (4 * k + 1) - 1 = 2 * (12 * k + 2) + 1 by omega,
        shortcutStep_two_mul_add_one, shortcutStep_two_mul_add_one,
        show 3 * (4 * k) + 2 = 2 * (2 * (3 * k) + 1) by ring,
        show 3 * (12 * k + 2) + 2 = 2 * (2 * (9 * k + 2)) by ring,
        shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul,
        shortcutStep_two_mul_add_one]
      omega
    · show 2 < shortcutStep (shortcutStep (shortcutStep (2 * (4 * k + 1) - 1)))
      rw [show 2 * (4 * k + 1) - 1 = 2 * (4 * k) + 1 by omega, shortcutStep_two_mul_add_one,
        show 3 * (4 * k) + 2 = 2 * (2 * (3 * k) + 1) by ring, shortcutStep_two_mul,
        shortcutStep_two_mul_add_one]
      omega
  · -- X = 4k+3: 3X-1 and X-1 meet after two steps, at 3k+2
    left
    have hX : X = 4 * k + 3 := by omega
    subst hX
    refine ⟨2, ?_, ?_⟩
    · rw [show 3 * (4 * k + 3) - 1 = 12 * k + 8 by omega,
        show 4 * k + 3 - 1 = 4 * k + 2 by omega, exit_high, exit_low]
    · rw [show 3 * (4 * k + 3) - 1 = 12 * k + 8 by omega, exit_high]
      omega

/-- The fork at 3Y gives the fork at 2Y, one step earlier on both sides. -/
theorem fork_rise {Y : ℕ} (h : 1 ≤ Y) (f : Fork (3 * Y)) : Fork (2 * Y) := by
  unfold Fork at f ⊢
  rcases f with s | s
  · left
    refine s.back ?_ ?_
    · rw [show 3 * (2 * Y) - 1 = 2 * (3 * Y - 1) + 1 by omega, shortcutStep_two_mul_add_one]
      omega
    · rw [show 2 * Y - 1 = 2 * (Y - 1) + 1 by omega, shortcutStep_two_mul_add_one]
      omega
  · right
    refine s.back ?_ ?_
    · rw [show 2 * (2 * Y) - 1 = 2 * (2 * Y - 1) + 1 by omega, shortcutStep_two_mul_add_one]
      omega
    · rw [show 6 * (2 * Y) - 1 = 2 * (6 * Y - 1) + 1 by omega, shortcutStep_two_mul_add_one]
      omega

theorem fork_pow (k : ℕ) : ∀ m, m % 2 = 1 → 7 ≤ 2 ^ k * m → Fork (2 ^ k * m) := by
  induction k with
  | zero =>
    intro m o h
    rw [pow_zero, one_mul] at *
    exact fork_odd h o
  | succ k ih =>
    intro m o h
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have r := ih (3 * m) (by omega) (by rw [pow_succ] at h; nlinarith)
    rw [show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring] at r
    rw [pow_succ, show 2 ^ k * 2 * m = 2 * (2 ^ k * m) by ring]
    exact fork_rise (Nat.mul_pos (Nat.two_pow_pos k) (by omega)) r

/-- **Fork.** For every X ≥ 7, either 3X-1 matches X-1 or 2X-1 matches 6X-1. -/
theorem fork {X : ℕ} (h : 7 ≤ X) : Fork X := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show X ≠ 0 by omega)
  exact fork_pow k m (Nat.odd_iff.mp hm) h

/-- After three steps t = 8u gives u. -/
theorem left_three (u : ℕ) : shortcutStep^[3] (8 * u) = u := by
  rw [show 8 * u = 2 ^ 3 * u by norm_num]
  exact shortcutIterate_two_pow_mul 3 u

/-- After three steps 9t+2 = 72u+2 gives 27u+1. -/
theorem right_three (u : ℕ) : shortcutStep^[3] (9 * (8 * u) + 2) = 27 * u + 1 := by
  show shortcutStep (shortcutStep (shortcutStep (9 * (8 * u) + 2))) = 27 * u + 1
  rw [show 9 * (8 * u) + 2 = 2 * (2 * (18 * u) + 1) by ring, shortcutStep_two_mul,
    shortcutStep_two_mul_add_one, show 3 * (18 * u) + 2 = 2 * (27 * u + 1) by ring,
    shortcutStep_two_mul]

/-- Receiver v = 4u: a match of 27u+1 with 27u+2 pays t = 8u. -/
theorem paid_four {u : ℕ} (hu : 3 ≤ u) (s : Sync (27 * u + 1) (27 * u + 2)) :
    Paid (8 * u) := by
  refine ⟨4 * u, by omega, .inl ⟨⟨3, 2, by omega, ?_, ?_⟩, ?_⟩⟩
  · rw [left_three, show 4 * u = 2 ^ 2 * u by norm_num, shortcutIterate_two_pow_mul]
  · rw [left_three]
    omega
  · refine ahead_of_sync s (right_three u) (b := 2) ?_ (by omega)
    show shortcutStep (shortcutStep (9 * (4 * u) + 2)) = 27 * u + 2
    rw [show 9 * (4 * u) + 2 = 2 * (2 * (9 * u) + 1) by ring, shortcutStep_two_mul,
      shortcutStep_two_mul_add_one]
    ring

/-- Receiver v = 2n+1 with u = 3n+2: a match of 27u+1 with 9u-1 pays t = 8u. -/
theorem paid_two {u n : ℕ} (hn : u = 3 * n + 2) (hu : 3 ≤ u) (s : Sync (27 * u + 1) (9 * u - 1)) :
    Paid (8 * u) := by
  have one : shortcutStep (2 * n + 1) = u := by rw [shortcutStep_two_mul_add_one]; omega
  refine ⟨2 * n + 1, by omega, .inl ⟨⟨3, 1, by omega, ?_, ?_⟩, ?_⟩⟩
  · rw [left_three]
    exact one.symm
  · rw [left_three]
    omega
  · refine ahead_of_sync s (right_three u) (b := 1) ?_ (by omega)
    show shortcutStep (9 * (2 * n + 1) + 2) = 9 * u - 1
    rw [show 9 * (2 * n + 1) + 2 = 2 * (9 * n + 5) + 1 by ring, shortcutStep_two_mul_add_one]
    omega

/-- Receiver v = 4m+1 with u = 3m+1: a match of 27u+1 with 27u-1 pays t = 8u. -/
theorem paid_one {u m : ℕ} (hm : u = 3 * m + 1) (hu : 3 ≤ u)
    (s : Sync (27 * u + 1) (27 * u - 1)) : Paid (8 * u) := by
  refine ⟨4 * m + 1, by omega, .inl ⟨⟨3, 2, by omega, ?_, ?_⟩, ?_⟩⟩
  · rw [left_three]
    show u = shortcutStep (shortcutStep (4 * m + 1))
    rw [show 4 * m + 1 = 2 * (2 * m) + 1 by ring, shortcutStep_two_mul_add_one,
      show 3 * (2 * m) + 2 = 2 * (3 * m + 1) by ring, shortcutStep_two_mul]
    exact hm
  · rw [left_three]
    omega
  · refine ahead_of_sync s (right_three u) (b := 2) ?_ (by omega)
    show shortcutStep (shortcutStep (9 * (4 * m + 1) + 2)) = 27 * u - 1
    rw [show 9 * (4 * m + 1) + 2 = 2 * (18 * m + 5) + 1 by ring, shortcutStep_two_mul_add_one,
      show 3 * (18 * m + 5) + 2 = 2 * (27 * m + 8) + 1 by ring, shortcutStep_two_mul_add_one]
    omega

/-- u = 1 mod 8: 27u+1 and 27u+2 meet after three steps. -/
theorem sync_eight {u : ℕ} (hu : u % 8 = 1) : Sync (27 * u + 1) (27 * u + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, u = 8 * k + 1 := ⟨u / 8, by omega⟩
  refine ⟨3, ?_, ?_⟩
  · show shortcutStep (shortcutStep (shortcutStep (27 * (8 * k + 1) + 1))) =
      shortcutStep (shortcutStep (shortcutStep (27 * (8 * k + 1) + 2)))
    rw [show 27 * (8 * k + 1) + 1 = 2 * (2 * (2 * (27 * k + 3) + 1)) by ring,
      show 27 * (8 * k + 1) + 2 = 2 * (108 * k + 14) + 1 by ring,
      shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul_add_one,
      shortcutStep_two_mul_add_one, show 3 * (108 * k + 14) + 2 = 2 * (2 * (81 * k + 11)) by ring,
      shortcutStep_two_mul, shortcutStep_two_mul]
    ring
  · show 2 < shortcutStep (shortcutStep (shortcutStep (27 * (8 * k + 1) + 1)))
    rw [show 27 * (8 * k + 1) + 1 = 2 * (2 * (2 * (27 * k + 3) + 1)) by ring,
      shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul_add_one]
    omega

/-- u = 3 mod 4: the fork at X = (27u+3)/4 gives one of the two matches. -/
theorem sync_fork {u : ℕ} (hu : u % 4 = 3) :
    Sync (27 * u + 1) (27 * u + 2) ∨
      (Sync (27 * u + 1) (9 * u - 1) ∧ Sync (27 * u + 1) (27 * u - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, u = 4 * k + 3 := ⟨u / 4, by omega⟩
  have f := fork (X := 27 * k + 21) (by omega)
  have a₁ : shortcutStep (27 * (4 * k + 3) + 1) = 2 * (27 * k + 21) - 1 := by
    rw [show 27 * (4 * k + 3) + 1 = 2 * (54 * k + 41) by ring, shortcutStep_two_mul]
    omega
  have a₂ : shortcutStep (27 * (4 * k + 3) + 2) = 6 * (27 * k + 21) - 1 := by
    rw [show 27 * (4 * k + 3) + 2 = 2 * (54 * k + 41) + 1 by ring, shortcutStep_two_mul_add_one]
    omega
  have b₁ : shortcutStep^[2] (27 * (4 * k + 3) + 1) = 3 * (27 * k + 21) - 1 := by
    show shortcutStep (shortcutStep _) = _
    rw [a₁, show 2 * (27 * k + 21) - 1 = 2 * (27 * k + 20) + 1 by omega,
      shortcutStep_two_mul_add_one]
    omega
  have b₂ : shortcutStep^[2] (9 * (4 * k + 3) - 1) = 27 * k + 21 - 1 := by
    show shortcutStep (shortcutStep _) = _
    rw [show 9 * (4 * k + 3) - 1 = 2 * (2 * (9 * k + 6) + 1) by omega, shortcutStep_two_mul,
      shortcutStep_two_mul_add_one]
    omega
  have b₃ : shortcutStep^[2] (27 * (4 * k + 3) - 1) = 27 * k + 21 - 1 := by
    show shortcutStep (shortcutStep _) = _
    rw [show 27 * (4 * k + 3) - 1 = 2 * (2 * (27 * k + 20)) by omega, shortcutStep_two_mul,
      shortcutStep_two_mul]
    omega
  unfold Fork at f
  rcases f with s | s
  · exact .inr ⟨s.back_two b₁ b₂, s.back_two b₁ b₃⟩
  · exact .inl (s.back a₁ a₂)

/-- The row t = 40 mod 64 from t = 104: v = (t-8)/32, clocks (6,1) and (6,1). -/
def forty : Row := ⟨6, 104, 3, 2, 6, 1, 6, 1, false⟩

theorem forty_ok : forty.ok = true := by decide +kernel

/-- **Halving run three.** Every t = 8 mod 16 is 8 or 40, or paid, or a non-unit t = 24 mod 96. -/
theorem three (t : ℕ) (ht : t % 16 = 8) : t = 8 ∨ t = 40 ∨ t % 96 = 24 ∨ Paid t := by
  obtain ⟨u, rfl⟩ : ∃ u, t = 8 * u := ⟨t / 8, by omega⟩
  by_cases h1 : u % 8 = 1
  · by_cases h0 : u = 1
    · left; omega
    exact .inr (.inr (.inr (paid_four (by omega) (sync_eight h1))))
  by_cases h5 : u % 8 = 5
  · by_cases h0 : u = 5
    · right; left; omega
    right; right; right
    obtain ⟨i, hi⟩ : ∃ i, 8 * u = forty.r0 + 2 ^ forty.n * i :=
      ⟨(u - 13) / 8, by show 8 * u = 104 + 64 * ((u - 13) / 8); omega⟩
    rw [hi]
    exact forty.paid forty_ok i
  have h3 : u % 4 = 3 := by omega
  rcases sync_fork h3 with s | ⟨s₂, s₁⟩
  · exact .inr (.inr (.inr (paid_four (by omega) s)))
  by_cases h3' : u % 3 = 0
  · right; right; left; omega
  right; right; right
  by_cases h2 : u % 3 = 2
  · exact paid_two (n := u / 3) (by omega) (by omega) s₂
  · exact paid_one (m := u / 3) (by omega) (by omega) s₁

/-- At a 3-adic unit every t = 8 mod 16 other than 8 and 40 is paid. -/
theorem three_unit (t : ℕ) (ht : t % 16 = 8) (hu : t % 3 ≠ 0) : t = 8 ∨ t = 40 ∨ Paid t := by
  rcases three t ht with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · omega
  · exact .inr (.inr h)

#print axioms fork
#print axioms paid_four
#print axioms paid_two
#print axioms paid_one
#print axioms three
#print axioms three_unit

end CollatzConjecture.PairedHalvingThree
