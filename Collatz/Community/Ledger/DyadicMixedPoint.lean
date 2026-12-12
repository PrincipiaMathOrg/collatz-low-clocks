import Mathlib
import Collatz.Community.Ledger.TriplingMixedIntegerCheckpoint
import Collatz.Community.Ledger.DyadicMergeThresholdEight
import Collatz.Community.Ledger.DeepSliceSignedShort
import Collatz.Community.Ledger.DyadicMixedShort

/-! # The mixed point `(-1, 504259/32)` lies on no one-merge line at `E = 10`

Formalization of Principia findings n-4233f301f7 in the one-merge certificate model of
n-64042fbed8 (Theorem B), `K = 196609`, `27 K = 5308443`, target class
`m ≡ 67 (mod 243)`, `m ≡ -1 (mod 2^E)`, price `θ(m) = (4 m + 2) / (27 K) < z`.

A line lives on a class `z ≡ r (mod 2^a 3^j)` and is either a drop (a forward prefix of
`i ≤ a` steps with `3^o < 2^i`) or a merge (`i ≤ a` forward steps, then a backward word `W`
over `D : x ↦ 2 x`, `I : x ↦ (2 x - 1) / 3` ending at a target `m`, valid and priced on the
whole class).  `no_line_at_point`: a class containing the point `(-1, 504259/32)` of
`ℤ₂ × ℤ₃` carries no drop line and no merge line with `E = 10`.  `no_finite_cover`: for
`E ≥ 10` every finite family of lines misses arbitrarily large odd `z ≡ 2 (mod 3)`.

Everything here is proved from the orbit census `Census` (84049 targets), which is the
hypothesis of the main statements and is discharged by kernel reflection in a separate file.
This is a statement about one kind of certificate; it says nothing about the conjecture. -/

namespace CollatzConjecture.DyadicMixedPoint

open CollatzConjecture.TriplingMixedIntegerCheckpoint
open CollatzConjecture.DeepSliceSignedShort (State Reach reach_bounds)

/-! ### Integrality at 3 -/

theorem int3_int (z : ℤ) : Integral3 (z : ℚ) := ⟨z, 1, by decide, by simp⟩

theorem int3_nat (n : ℕ) : Integral3 (n : ℚ) := ⟨n, 1, by decide, by simp⟩

private theorem mul_mod3 {b d : ℕ} (hb : b % 3 ≠ 0) (hd : d % 3 ≠ 0) : (b * d) % 3 ≠ 0 := by
  have h1 : b % 3 = 1 ∨ b % 3 = 2 := by omega
  have h2 : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide

private theorem pow2_mod3 (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem int_pow2_mod3 (k : ℕ) : (2 : ℤ) ^ k % 3 = 1 ∨ (2 : ℤ) ^ k % 3 = 2 := by
  induction k with
  | zero => left; norm_num
  | succ k ih => rw [pow_succ]; omega

theorem int3_add {x y : ℚ} (hx : Integral3 x) (hy : Integral3 y) : Integral3 (x + y) := by
  obtain ⟨a, b, hb, ex⟩ := hx
  obtain ⟨c, d, hd, ey⟩ := hy
  refine ⟨a * d + c * b, b * d, mul_mod3 hb hd, ?_⟩
  push_cast
  linear_combination (d : ℚ) * ex + (b : ℚ) * ey

theorem int3_neg {x : ℚ} (hx : Integral3 x) : Integral3 (-x) := by
  obtain ⟨a, b, hb, e⟩ := hx
  refine ⟨-a, b, hb, ?_⟩
  push_cast
  linear_combination (-1 : ℚ) * e

theorem int3_sub {x y : ℚ} (hx : Integral3 x) (hy : Integral3 y) : Integral3 (x - y) := by
  have h := int3_add hx (int3_neg hy)
  rwa [← sub_eq_add_neg] at h

theorem int3_mul {x y : ℚ} (hx : Integral3 x) (hy : Integral3 y) : Integral3 (x * y) := by
  obtain ⟨a, b, hb, ex⟩ := hx
  obtain ⟨c, d, hd, ey⟩ := hy
  refine ⟨a * c, b * d, mul_mod3 hb hd, ?_⟩
  push_cast
  linear_combination (y * (d : ℚ)) * ex + (a : ℚ) * ey

theorem int3_two_mul {x : ℚ} (hx : Integral3 x) : Integral3 (2 * x) := by
  obtain ⟨a, b, hb, e⟩ := hx
  refine ⟨2 * a, b, hb, ?_⟩
  push_cast
  linear_combination 2 * e

theorem int3_pow2 (k : ℕ) : Integral3 ((2 : ℚ) ^ k) := by
  have h := int3_nat (2 ^ k)
  simpa using h

theorem int3_pow3 (k : ℕ) : Integral3 ((3 : ℚ) ^ k) := by
  have h := int3_nat (3 ^ k)
  simpa using h

theorem int3_32 : Integral3 (32 : ℚ) := by
  have h := int3_nat 32
  simpa using h

theorem pow_mul_half (n : ℕ) : (3 : ℚ) ^ n * (1 / 2) ^ n = (3 / 2) ^ n := by
  rw [← mul_pow, show (3 : ℚ) * (1 / 2) = 3 / 2 by norm_num]

theorem three_half_mul (n : ℕ) : (3 / 2 : ℚ) ^ n * 2 ^ n = 3 ^ n := by
  rw [← mul_pow, show (3 / 2 : ℚ) * 2 = 3 by norm_num]

theorem two_mul_half (n : ℕ) : (2 : ℚ) ^ n * (1 / 2) ^ n = 1 := by
  rw [← mul_pow, show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_pow]

theorem int3_half_pow (n : ℕ) : Integral3 ((1 / 2 : ℚ) ^ n) := by
  refine ⟨1, 2 ^ n, pow2_mod3 n, ?_⟩
  push_cast
  linear_combination two_mul_half n

theorem int3_c16 : Integral3 (504291 / 16 : ℚ) := ⟨504291, 16, by decide, by norm_num⟩

theorem int3_c32 : Integral3 (1 / 32 : ℚ) := ⟨1, 32, by decide, by norm_num⟩

/-- A rational `z / 3 ^ k` with integer `z` is integral at 3 only if `3 ^ k` divides `z`. -/
theorem int3_dvd {z : ℤ} (k : ℕ) (h : Integral3 ((z : ℚ) / 3 ^ k)) : (3 : ℤ) ^ k ∣ z := by
  obtain ⟨a, b, hb, e⟩ := h
  have eq : (z : ℚ) * b = 3 ^ k * a := by
    field_simp at e
    linear_combination e
  have eqZ : z * (b : ℤ) = (3 : ℤ) ^ k * a := by exact_mod_cast eq
  have hb' : ¬ 3 ∣ b := by simpa [Nat.dvd_iff_mod_eq_zero] using hb
  have co : Nat.Coprime (3 ^ k) b :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hb').pow_left _
  apply Int.dvd_of_dvd_mul_right_of_gcd_one (show (3 : ℤ) ^ k ∣ (b : ℤ) * z from
    ⟨a, by rw [mul_comm _ z, eqZ]⟩)
  simpa [Int.gcd, Int.natAbs_pow] using co

/-- Clearing a 3-integral factor: if `z = d * 3 ^ k * t` with `d`, `t` integral at 3. -/
theorem int3_dvd_of_eq {z : ℤ} {d t : ℚ} (k : ℕ) (hd : Integral3 d) (ht : Integral3 t)
    (e : (z : ℚ) = d * 3 ^ k * t) : (3 : ℤ) ^ k ∣ z := by
  apply int3_dvd k
  have h3 : (3 : ℚ) ^ k ≠ 0 := by positivity
  have e2 : (z : ℚ) / 3 ^ k = d * t := by
    rw [div_eq_iff h3, e]
    ring
  rw [e2]
  exact int3_mul hd ht

/-! ### Words -/

/-- Number of inverse letters. -/
def invs : List Letter → ℕ
  | [] => 0
  | .D :: rest => invs rest
  | .I :: rest => invs rest + 1

theorem slope_weight (w : List Letter) : slope w * (3 / 2) ^ invs w = 2 ^ doubles w := by
  induction w with
  | nil => simp [CollatzConjecture.TriplingMixedIntegerCheckpoint.slope, invs, doubles]
  | cons c w ih =>
    cases c with
    | D =>
      simp only [CollatzConjecture.TriplingMixedIntegerCheckpoint.slope, invs, doubles]
      linear_combination 2 * ih
    | I =>
      simp only [CollatzConjecture.TriplingMixedIntegerCheckpoint.slope, invs, doubles]
      linear_combination ih

theorem run_tower_mul (n : ℕ) : ∀ x : ℚ,
    run (List.replicate n Letter.I) x * 3 ^ n = 2 ^ n * (x + 1) - 3 ^ n := by
  induction n with
  | zero =>
    intro x
    simp [run]
  | succ n ih =>
    intro x
    have h := ih ((2 * x - 1) / 3)
    rw [List.replicate_succ]
    simp only [run]
    linear_combination 3 * h

theorem slope_tower_mul (n : ℕ) : slope (List.replicate n Letter.I) * 3 ^ n = 2 ^ n := by
  induction n with
  | zero => simp [CollatzConjecture.TriplingMixedIntegerCheckpoint.slope]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [CollatzConjecture.TriplingMixedIntegerCheckpoint.slope]
    linear_combination 2 * ih

/-- Trailing inverse letters, with `g` of them already seen. -/
def tr : ℕ → List Letter → ℕ
  | g, [] => g
  | _, .D :: rest => tr 0 rest
  | g, .I :: rest => tr (g + 1) rest

theorem tr_append (w s : List Letter) : ∀ g : ℕ, tr g (w ++ s) = tr (tr g w) s := by
  induction w with
  | nil =>
    intro g
    rfl
  | cons c w ih =>
    intro g
    cases c with
    | D => exact ih 0
    | I => exact ih (g + 1)

theorem tr_replicate (n : ℕ) : ∀ g : ℕ, tr g (List.replicate n Letter.I) = g + n := by
  induction n with
  | zero =>
    intro g
    rfl
  | succ n ih =>
    intro g
    have h := ih (g + 1)
    have e : tr g (List.replicate (n + 1) Letter.I) = tr (g + 1) (List.replicate n Letter.I) := rfl
    omega

theorem replicate_split (d k : ℕ) :
    List.replicate (d + k) Letter.I = List.replicate d Letter.I ++ List.replicate k Letter.I := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : d + 1 + k = (d + k) + 1 := by omega
    rw [e]
    exact congrArg (List.cons Letter.I) ih

theorem suffix_cases (w : List Letter) :
    (∃ n, w = List.replicate n Letter.I) ∨
      ∃ U n, w = U ++ Letter.D :: List.replicate n Letter.I := by
  induction w with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons c w ih =>
    rcases ih with ⟨n, rfl⟩ | ⟨U, n, rfl⟩
    · cases c with
      | D => exact Or.inr ⟨[], n, rfl⟩
      | I => exact Or.inl ⟨n + 1, rfl⟩
    · exact Or.inr ⟨c :: U, n, rfl⟩

theorem tr_split {W : List Letter} (h : 10 ≤ tr 0 W) :
    ∃ U, W = U ++ List.replicate 10 Letter.I := by
  rcases suffix_cases W with ⟨n, rfl⟩ | ⟨U, n, rfl⟩
  · rw [tr_replicate] at h
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 10 := ⟨n - 10, by omega⟩
    exact ⟨List.replicate d Letter.I, replicate_split d 10⟩
  · rw [tr_append] at h
    have h' : 10 ≤ tr 0 (List.replicate n Letter.I) := h
    rw [tr_replicate] at h'
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 10 := ⟨n - 10, by omega⟩
    have e2 : U ++ Letter.D :: (List.replicate d Letter.I ++ List.replicate 10 Letter.I) =
        (U ++ Letter.D :: List.replicate d Letter.I) ++ List.replicate 10 Letter.I :=
      (List.append_assoc U (Letter.D :: List.replicate d Letter.I)
        (List.replicate 10 Letter.I)).symm
    exact ⟨U ++ Letter.D :: List.replicate d Letter.I,
      (congrArg (fun l => U ++ Letter.D :: l) (replicate_split d 10)).trans e2⟩

theorem long_or_short (w₁ w₂ : List Letter) (h : 10 ≤ tr 0 (w₁ ++ w₂)) :
    (∃ n, n < 10 ∧ w₂ = List.replicate n Letter.I ∧ 10 ≤ n + tr 0 w₁) ∨
      ∃ U, w₂ = U ++ List.replicate 10 Letter.I := by
  rw [tr_append] at h
  rcases suffix_cases w₂ with ⟨n, rfl⟩ | ⟨U, n, rfl⟩
  · rw [tr_replicate] at h
    by_cases hn : n < 10
    · exact Or.inl ⟨n, hn, rfl, by omega⟩
    · obtain ⟨d, rfl⟩ : ∃ d, n = d + 10 := ⟨n - 10, by omega⟩
      exact Or.inr ⟨List.replicate d Letter.I, replicate_split d 10⟩
  · rw [tr_append] at h
    have h' : 10 ≤ tr 0 (List.replicate n Letter.I) := h
    apply Or.inr
    apply tr_split
    rw [tr_append]
    exact h'

theorem D_ne_replicate (W' : List Letter) (n : ℕ) :
    Letter.D :: W' ≠ List.replicate n Letter.I := by
  intro e
  cases n with
  | zero => simp at e
  | succ n =>
    rw [List.replicate_succ] at e
    exact absurd (List.cons.inj e).1 (by decide)

theorem shape_tail {W' : List Letter}
    (h : (∃ n, n < 10 ∧ Letter.I :: W' = List.replicate n Letter.I) ∨
      10 ≤ tr 0 (Letter.I :: W')) :
    (∃ n, n < 10 ∧ W' = List.replicate n Letter.I) ∨ 10 ≤ tr 0 W' := by
  rcases h with ⟨n, hn, e⟩ | h
  · cases n with
    | zero => simp at e
    | succ n =>
      rw [List.replicate_succ] at e
      exact Or.inl ⟨n, by omega, (List.cons.inj e).2⟩
  · have h' : 10 ≤ tr 1 W' := h
    rcases suffix_cases W' with ⟨n, rfl⟩ | ⟨U, n, rfl⟩
    · rw [tr_replicate] at h'
      by_cases hn : n < 10
      · exact Or.inl ⟨n, hn, rfl⟩
      · apply Or.inr
        rw [tr_replicate]
        omega
    · rw [tr_append] at h'
      have h'' : 10 ≤ tr 0 (List.replicate n Letter.I) := h'
      apply Or.inr
      rw [tr_append]
      exact h''

theorem split_invs (w : List Letter) : ∀ i, 1 ≤ i → i ≤ invs w →
    ∃ w₁ w₂ u, w = w₁ ++ w₂ ∧ invs w₁ = i ∧ w₁ = u ++ [Letter.I] := by
  induction w with
  | nil =>
    intro i h1 h2
    have e : invs [] = 0 := rfl
    omega
  | cons c w ih =>
    intro i h1 h2
    cases c with
    | D =>
      have e : invs (Letter.D :: w) = invs w := rfl
      obtain ⟨w₁, w₂, u, rfl, hi, rfl⟩ := ih i h1 (by omega)
      exact ⟨Letter.D :: (u ++ [Letter.I]), w₂, Letter.D :: u, rfl, hi, rfl⟩
    | I =>
      have e : invs (Letter.I :: w) = invs w + 1 := rfl
      by_cases h : i = 1
      · subst h
        exact ⟨[Letter.I], w, [], rfl, rfl, rfl⟩
      · obtain ⟨w₁, w₂, u, rfl, hi, rfl⟩ := ih (i - 1) (by omega) (by omega)
        have e' : invs (Letter.I :: (u ++ [Letter.I])) = invs (u ++ [Letter.I]) + 1 := rfl
        exact ⟨Letter.I :: (u ++ [Letter.I]), w₂, Letter.I :: u, rfl, by omega, rfl⟩

/-! ### Inversion of the path predicates -/

theorem signed_nil {n v : ℕ} (h : Signed n [] v) : v = n := by
  cases h
  rfl

theorem signed_D {n v : ℕ} {w : List Letter} (h : Signed n (Letter.D :: w) v) :
    Signed (2 * n) w v := by
  cases h with
  | double t => exact t

theorem signed_I {n v : ℕ} {w : List Letter} (h : Signed n (Letter.I :: w) v) :
    ∃ u, 2 * n + 1 = 3 * u ∧ Signed u w v := by
  cases h with
  | inverse pre t => exact ⟨_, pre, t⟩

theorem back_nil {n m : ℕ} (h : Back n [] m) : m = n := by
  cases h
  rfl

theorem back_D {n m : ℕ} {w : List Letter} (h : Back n (Letter.D :: w) m) :
    Back (2 * n) w m := by
  cases h with
  | double t => exact t

theorem back_I {n m : ℕ} {w : List Letter} (h : Back n (Letter.I :: w) m) :
    ∃ u, 3 * u + 1 = 2 * n ∧ Back u w m := by
  cases h with
  | inverse pre t => exact ⟨_, pre, t⟩

/-- A signed path that starts at a node of the signed tree stays in the tree. -/
theorem reach_of_signed (w : List Letter) : ∀ {k : ℕ} {p : State} {v : ℕ}, Reach k p →
    Signed p.value w v →
    ∃ k' p', Reach k' p' ∧ p'.value = v ∧ p'.doubles = p.doubles + doubles w ∧
      p'.trailing = tr p.trailing w := by
  induction w with
  | nil =>
    intro k p v hp hs
    exact ⟨k, p, hp, (signed_nil hs).symm, rfl, rfl⟩
  | cons c w ih =>
    intro k p v hp hs
    cases c with
    | D =>
      have tail : Signed (DeepSliceSignedShort.double p).value w v := signed_D hs
      obtain ⟨k', p', hp', hv, hd, ht⟩ := ih (Reach.double hp) tail
      have e1 : (DeepSliceSignedShort.double p).doubles = p.doubles + 1 := rfl
      have e2 : doubles (Letter.D :: w) = doubles w + 1 := rfl
      exact ⟨k', p', hp', hv, by omega, ht⟩
    | I =>
      obtain ⟨u, pre, tail⟩ := signed_I hs
      have hl : p.value % 3 = 1 := by omega
      have hu : (DeepSliceSignedShort.inverse p).value = u := by
        show (2 * p.value + 1) / 3 = u
        omega
      have tail' : Signed (DeepSliceSignedShort.inverse p).value w v := by
        rw [hu]
        exact tail
      obtain ⟨k', p', hp', hv, hd, ht⟩ := ih (Reach.inverse hp hl) tail'
      exact ⟨k', p', hp', hv, hd, ht⟩

/-- With a reserve of one power of 3 per inverse letter, a 3-admissible word is read
on the signed integer seed. -/
theorem signed_of_count (w : List Letter) : ∀ {n : ℕ} {q : ℚ}, Integral3 q →
    Legal w (-(n : ℚ) + 3 ^ invs w * q) → ∃ v, Signed n w v := by
  induction w with
  | nil =>
    intro n q _ _
    exact ⟨n, Signed.nil n⟩
  | cons c w ih =>
    intro n q hq ok
    cases c with
    | D =>
      obtain ⟨_, tail⟩ := ok
      have form : 2 * (-(n : ℚ) + 3 ^ invs (Letter.D :: w) * q) =
          -((2 * n : ℕ) : ℚ) + 3 ^ invs w * (2 * q) := by
        simp only [invs]
        push_cast
        ring
      rw [form] at tail
      obtain ⟨m, p⟩ := ih (int3_two_mul hq) tail
      exact ⟨m, Signed.double p⟩
    | I =>
      obtain ⟨allowed, tail⟩ := ok
      have form : (2 * (-(n : ℚ) + 3 ^ invs (Letter.I :: w) * q) - 1) / 3 =
          -(2 * (n : ℚ) + 1) / 3 + 3 ^ invs w * (2 * q) := by
        simp only [invs, pow_succ]
        ring
      rw [form] at allowed tail
      have shifted : Integral3 (3 ^ invs w * (2 * q)) :=
        int3_mul (int3_pow3 (invs w)) (int3_two_mul hq)
      have seed : Integral3 (((2 * n + 1 : ℕ) : ℚ) / 3) := by
        have h := int3_sub shifted allowed
        have e : 3 ^ invs w * (2 * q) - (-(2 * (n : ℚ) + 1) / 3 + 3 ^ invs w * (2 * q)) =
            ((2 * n + 1 : ℕ) : ℚ) / 3 := by
          push_cast
          ring
        rwa [e] at h
      have dv : (3 : ℤ) ∣ ((2 * n + 1 : ℕ) : ℤ) := int3_dvd 1 (by simpa using seed)
      have dvn : 3 ∣ 2 * n + 1 := by exact_mod_cast dv
      obtain ⟨v, hv⟩ := dvn
      have castv : (2 : ℚ) * n + 1 = 3 * v := by exact_mod_cast hv
      rw [show -(2 * (n : ℚ) + 1) / 3 = -(v : ℚ) by linarith] at tail
      obtain ⟨m, p⟩ := ih (int3_two_mul hq) tail
      exact ⟨m, Signed.inverse hv p⟩

/-! ### The rational point -/

/-- The mixed point after `i` odd forward steps: `(3/2)^i (504259/32 + 1) - 1`. -/
def pt (i : ℕ) : ℚ := (3 / 2) ^ i * (504291 / 32) - 1

theorem pt_def (i : ℕ) : pt i = (3 / 2) ^ i * (504291 / 32) - 1 := rfl

/-- After the leading `D`: a prefix with `e` fewer inverse letters than forward steps is a
signed path from `-2`, and its value is the signed checkpoint. -/
theorem signed_prefix (w : List Letter) (n e : ℕ) (hn : n = invs w + e)
    (legal : Legal w (2 * pt n)) :
    ∃ v, Signed 2 w v ∧
      run w (2 * pt n) = 2 ^ doubles w * ((3 / 2) ^ e * (504291 / 16)) - (v : ℚ) := by
  subst hn
  have hH := pow_mul_half (invs w + e)
  have form : 2 * pt (invs w + e) =
      -((2 : ℕ) : ℚ) + 3 ^ invs w * (3 ^ e * ((1 / 2) ^ (invs w + e) * (504291 / 16))) := by
    rw [pt_def]
    push_cast
    linear_combination (-(504291 / 16 : ℚ)) * hH
  have hq : Integral3 ((3 : ℚ) ^ e * ((1 / 2) ^ (invs w + e) * (504291 / 16))) :=
    int3_mul (int3_pow3 e) (int3_mul (int3_half_pow _) int3_c16)
  have legal' := legal
  rw [form] at legal'
  obtain ⟨v, hs⟩ := signed_of_count w hq legal'
  refine ⟨v, hs, ?_⟩
  have hdiff := run_difference w (2 * pt (invs w + e)) (-((2 : ℕ) : ℚ))
  have hsig := signed_eval hs
  have hW := slope_weight w
  rw [pt_def] at hdiff ⊢
  push_cast at hdiff hsig
  linear_combination hdiff + hsig + ((3 / 2) ^ e * (504291 / 16)) * hW

/-! ### The integer checkpoints and the census -/

/-- The integers that a long line through the mixed point must meet in the forward orbit of
its target: the seven padded integers, and the signed checkpoints `2^(h-5) 504291 - v`. -/
def Checkpoint (y : ℕ) : Prop :=
  (y = 56028 ∨ y = 168081 ∨ y = 168085 ∨ y = 168086 ∨ y = 504259 ∨ y = 504267 ∨ y = 504269) ∨
    ∃ k s, Reach k s ∧ 5 ≤ s.doubles ∧ y + s.value = 504291 * 2 ^ (s.doubles - 5)

/-- The orbit census: for each of the `84049` targets `m = 20479 + 248832 j` below the price
cap, no iterate of `T^10 m = 1180979 + 14348907 j` is a checkpoint. -/
def Census : Prop :=
  ∀ j, j < 84049 → ∀ i, ¬ Checkpoint (shortcutStep^[i] (1180979 + 14348907 * j))

theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have hodd : ¬ Even n := by
    rw [Nat.even_iff]
    omega
  simp [shortcutStep, hodd]

/-- `i` odd steps: `T^i (2^i q - 1) = 3^i q - 1`. -/
theorem odd_iter : ∀ (k q : ℕ), 0 < q → shortcutStep^[k] (2 ^ k * q - 1) = 3 ^ k * q - 1 := by
  intro k
  induction k with
  | zero =>
    intro q _
    simp
  | succ k ih =>
    intro q hq
    obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ k * q := ⟨_, rfl⟩
    have hapos : 0 < a := by
      rw [ha]
      exact Nat.mul_pos (by positivity) hq
    have e1 : 2 ^ (k + 1) * q = 2 * a := by
      rw [ha]
      ring
    have e2 : 2 ^ k * (3 * q) = 3 * a := by
      rw [ha]
      ring
    have e3 : 3 ^ (k + 1) * q = 3 ^ k * (3 * q) := by ring
    have hodd : (2 * a - 1) % 2 = 1 := by omega
    have hstep : shortcutStep (2 * a - 1) = 3 * a - 1 := by
      rw [step_odd hodd]
      omega
    rw [Function.iterate_succ_apply, e1, hstep, ← e2, e3]
    exact ih (3 * q) (by omega)

private theorem crt_c {m c : ℕ} (h1 : m % 243 = 67) (h2 : m + 1 = 1024 * c) :
    ∃ j, c = 20 + 243 * j := ⟨c / 243, by omega⟩

private theorem not_three_dvd {Y M : ℤ} (h : Y = 3 * M) (h2 : Y % 3 = 1 ∨ Y % 3 = 2) :
    False := by omega

private theorem mod3_of {z : ℕ} {M : ℤ} (h : 32 * (z : ℤ) = 3 * M + 1) : z % 3 = 2 := by omega

private theorem mod243 {m : ℕ} (h : m % 243 = 67) : ∃ k, m = 67 + 243 * k :=
  ⟨m / 243, by omega⟩

private theorem pred_facts {N x Z : ℕ} (h1 : N + 1 ≤ x) (h2 : x ≤ Z) :
    N ≤ Z - 1 ∧ Z - 1 + 1 = Z := ⟨by omega, by omega⟩

/-- A legal word from an integer checkpoint to a priced target contradicts the census. -/
theorem final_step (hcensus : Census) {y : ℕ} {R U : List Letter} {μ : ℚ}
    (hy : Checkpoint y) (hpos : 0 < y) (hR : R = U ++ List.replicate 10 Letter.I)
    (legal : Legal R (y : ℚ)) (hrun : run R (y : ℚ) = μ)
    (target : Integral3 ((μ - 67) / 243)) (bound : μ * 128 < 5308443 * 504291) : False := by
  obtain ⟨m, walk⟩ := back_of_legal R hpos legal
  have hm : (m : ℚ) = μ := (back_eval walk).symm.trans hrun
  subst hR
  rw [← hm] at target bound
  have tgt : Integral3 ((((m : ℤ) - 67 : ℤ) : ℚ) / 3 ^ 5) := by
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
      show (3 : ℚ) ^ 5 = 243 by norm_num] using target
  obtain ⟨a, ha⟩ := int3_dvd 5 tgt
  have zm : (m : ℤ) - 67 = 243 * a := by
    norm_num at ha
    exact ha
  have mod : m % 243 = 67 := by omega
  obtain ⟨z, _, tail⟩ := back_split walk
  have dv : 2 ^ 10 ∣ m + 1 := tower_dvd tail
  have bN : m * 128 < 5308443 * 504291 := by exact_mod_cast bound
  obtain ⟨c, hc⟩ := dv
  have h1024 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have hc' : m + 1 = 1024 * c := by
    rw [hc, h1024]
  obtain ⟨j, hj⟩ := crt_c mod hc'
  have hm1 : m + 1 = 2 ^ 10 * (20 + 243 * j) := by
    rw [hc, hj]
  have hm2 : m + 1 = 20480 + 248832 * j := by
    rw [hm1]
    ring
  have hjlt : j < 84049 := by
    by_contra hge
    have hge' : 84049 ≤ j := not_lt.mp hge
    linarith
  have hqpos : 0 < 20 + 243 * j := Nat.add_pos_left (by norm_num) _
  have horb := back_orbit walk
  rw [List.length_append, List.length_replicate, Function.iterate_add_apply] at horb
  have h10 : shortcutStep^[10] m = 1180979 + 14348907 * j := by
    have hm' : m = 2 ^ 10 * (20 + 243 * j) - 1 := by
      rw [← hm1, Nat.add_sub_cancel]
    have e59 : 3 ^ 10 * (20 + 243 * j) = (1180979 + 14348907 * j) + 1 := by ring
    rw [hm', odd_iter 10 (20 + 243 * j) hqpos, e59, Nat.add_sub_cancel]
  rw [h10] at horb
  apply hcensus j hjlt U.length
  rw [horb]
  exact hy

/-- Padding of a dyadic root `p / 2 ^ l` to an integer: either an escape in the sense of
`DyadicMergeThresholdEight`, or the word passes through one of the seven integers. -/
theorem padding : ∀ (l : ℕ) (p : ℤ) (x : ℚ) (W : List Letter), x * 2 ^ l = (p : ℚ) →
    Legal W x → (∃ U, W = U ++ List.replicate 10 Letter.I) →
    Integral3 ((run W x - 67) / 243) →
    DyadicMergeThresholdEight.Escape l p ∨
      ∃ (y : ℤ) (R : List Letter), y ∈ DyadicMergeThresholdEight.bank ∧
        (∃ U, R = U ++ List.replicate 10 Letter.I) ∧ Legal R (y : ℚ) ∧
          run R (y : ℚ) = run W x := by
  intro l
  induction l with
  | zero =>
    intro p x W hx legal hW _
    have hxp : x = (p : ℚ) := by linear_combination hx
    by_cases hp : p ∈ DyadicMergeThresholdEight.bank
    · subst hxp
      exact Or.inr ⟨p, W, hp, hW, legal, rfl⟩
    · exact Or.inl (DyadicMergeThresholdEight.Escape.other p hp)
  | succ l ih =>
    intro p x W hx legal hW target
    obtain ⟨U, rfl⟩ := hW
    cases U with
    | nil =>
      have target' : Integral3 ((run (List.replicate 10 Letter.I) x - 67) / 243) := target
      have hμ := run_tower_mul 10 x
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, ρ = run (List.replicate 10 Letter.I) x := ⟨_, rfl⟩
      rw [← hρ] at target' hμ
      have e : (((2 : ℤ) ^ 10 * (p + 2 ^ (l + 1)) - 68 * 3 ^ 10 * (2 : ℤ) ^ (l + 1) : ℤ) : ℚ) =
          2 ^ (l + 1) * 3 ^ 15 * ((ρ - 67) / 243) := by
        push_cast
        linear_combination (-((2 : ℚ) ^ (l + 1))) * hμ - ((2 : ℚ) ^ 10) * hx
      have hdvd : (3 : ℤ) ^ 15 ∣ 2 ^ 10 * (p + 2 ^ (l + 1)) - 68 * 3 ^ 10 * (2 : ℤ) ^ (l + 1) :=
        int3_dvd_of_eq 15 (int3_pow2 (l + 1)) target' e
      exact Or.inl (DyadicMergeThresholdEight.Escape.tower l p (Int.emod_eq_zero_of_dvd hdvd))
    | cons c U =>
      cases c with
      | D =>
        obtain ⟨_, tail⟩ := legal
        have hx' : (2 * x) * 2 ^ l = (p : ℚ) := by linear_combination hx
        have target' : Integral3 ((run (U ++ List.replicate 10 Letter.I) (2 * x) - 67) / 243) :=
          target
        rcases ih p (2 * x) (U ++ List.replicate 10 Letter.I) hx' tail ⟨U, rfl⟩ target' with
          h | ⟨y, R, hy, hR, hl, hr⟩
        · exact Or.inl (DyadicMergeThresholdEight.Escape.double h)
        · exact Or.inr ⟨y, R, hy, hR, hl, hr⟩
      | I =>
        obtain ⟨allowed, tail⟩ := legal
        have e : (((p - 2 ^ l : ℤ)) : ℚ) = 2 ^ l * 3 ^ 1 * ((2 * x - 1) / 3) := by
          push_cast
          linear_combination (-1 : ℚ) * hx
        obtain ⟨a, ha⟩ := int3_dvd_of_eq 1 (int3_pow2 l) allowed e
        have guard : p - 2 ^ l = 3 * a := by
          rw [ha, pow_one]
        have g : ((p : ℚ) - 2 ^ l) = 3 * a := by exact_mod_cast guard
        have hx' : ((2 * x - 1) / 3) * 2 ^ l = (a : ℚ) := by
          linear_combination (1 / 3 : ℚ) * hx + (1 / 3 : ℚ) * g
        have target' : Integral3
            ((run (U ++ List.replicate 10 Letter.I) ((2 * x - 1) / 3) - 67) / 243) := target
        rcases ih a ((2 * x - 1) / 3) (U ++ List.replicate 10 Letter.I) hx' tail ⟨U, rfl⟩
          target' with h | ⟨y, R, hy, hR, hl, hr⟩
        · exact Or.inl (DyadicMergeThresholdEight.Escape.invOdd guard h)
        · exact Or.inr ⟨y, R, hy, hR, hl, hr⟩

/-- A long word from a dyadic root that admits no escape contradicts the census. -/
theorem dyadic_root_case (hcensus : Census) {l : ℕ} {p : ℤ} {x : ℚ} {W : List Letter}
    (hesc : ¬ DyadicMergeThresholdEight.Escape l p) (hx : x * 2 ^ l = (p : ℚ))
    (legal : Legal W x) (hW : ∃ U, W = U ++ List.replicate 10 Letter.I)
    (target : Integral3 ((run W x - 67) / 243))
    (bound : run W x * 128 < 5308443 * 504291) : False := by
  rcases padding l p x W hx legal hW target with h | ⟨y, R, hy, ⟨U, hR⟩, hl, hr⟩
  · exact hesc h
  · have key : ∀ n : ℕ, 0 < n → Checkpoint n → Legal R (n : ℚ) → run R (n : ℚ) = run W x →
        False := fun n hpos hck hl' hr' => final_step hcensus hck hpos hR hl' hr' target bound
    simp only [DyadicMergeThresholdEight.bank, List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key 56028 (by norm_num) (Or.inl (Or.inl rfl))
        (by exact_mod_cast hl) (by exact_mod_cast hr)
    · exact key 168081 (by norm_num) (Or.inl (Or.inr (Or.inl rfl)))
        (by exact_mod_cast hl) (by exact_mod_cast hr)
    · exact key 168085 (by norm_num) (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
        (by exact_mod_cast hl) (by exact_mod_cast hr)
    · exact key 168086 (by norm_num) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (by exact_mod_cast hl) (by exact_mod_cast hr)
    · exact key 504259 (by norm_num) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (by exact_mod_cast hl) (by exact_mod_cast hr)
    · exact key 504267 (by norm_num)
        (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        (by exact_mod_cast hl) (by exact_mod_cast hr)
    · exact key 504269 (by norm_num)
        (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        (by exact_mod_cast hl) (by exact_mod_cast hr)

/-! ### The cases of a word through the mixed point -/

/-- Pure towers of fewer than ten inverse letters at `i = 0`. -/
theorem pure_tower_case {n : ℕ} (hn : n < 10)
    (target : Integral3 ((run (List.replicate n Letter.I) (pt 0) - 67) / 243)) : False := by
  have hμ := run_tower_mul n (pt 0)
  rw [pt_def] at hμ target
  have e : (((2 : ℤ) ^ n * 504291 - 2176 * 3 ^ n : ℤ) : ℚ) =
      32 * 3 ^ (n + 5) *
        ((run (List.replicate n Letter.I) ((3 / 2) ^ 0 * (504291 / 32) - 1) - 67) / 243) := by
    push_cast
    linear_combination (-32 : ℚ) * hμ
  have hdvd := int3_dvd_of_eq (n + 5) int3_32 target e
  exact DyadicMixedShort.no_pure n hn (Int.emod_eq_zero_of_dvd hdvd)

/-- The empty word after at least one forward step: `y ≡ 2`, `67 ≡ 1 (mod 3)`. -/
theorem empty_case (i : ℕ) (target : Integral3 ((run [] (pt (i + 1)) - 67) / 243)) : False := by
  have target' : Integral3 ((pt (i + 1) - 67) / 243) := target
  rw [pt_def] at target'
  have hE := three_half_mul (i + 1)
  have hd : Integral3 ((32 : ℚ) * 2 ^ (i + 1)) := int3_mul int3_32 (int3_pow2 (i + 1))
  have e : (((3 : ℤ) ^ (i + 1) * 504291 - 2176 * 2 ^ (i + 1) : ℤ) : ℚ) =
      32 * 2 ^ (i + 1) * 3 ^ 5 * (((3 / 2) ^ (i + 1) * (504291 / 32) - 1 - 67) / 243) := by
    push_cast
    linear_combination (-(504291 : ℚ)) * hE
  have hdvd := int3_dvd_of_eq 5 hd target' e
  have h3 : (3 : ℤ) ∣ 3 ^ (i + 1) * 504291 - 2176 * 2 ^ (i + 1) :=
    (dvd_pow_self (3 : ℤ) (by norm_num)).trans hdvd
  obtain ⟨c, hc⟩ := h3
  have h2 := int_pow2_mod3 (i + 1)
  have h5 : (2 : ℤ) ^ (i + 1) = 3 * (3 ^ i * 504291 - c - 725 * 2 ^ (i + 1)) := by
    linear_combination (-1 : ℤ) * hc
  exact not_three_dvd h5 h2

/-- The word ends `e ≥ 1` inverse letters before the forward steps are used up. -/
theorem remain_case {k : ℕ} {p : State} (hp : Reach k p) {g : ℕ} (hg : p.doubles = g + 1)
    (ht : 10 ≤ p.trailing) {e : ℕ} (he : 1 ≤ e) {μ : ℚ}
    (hμ : μ = 2 ^ g * ((3 / 2) ^ e * (504291 / 16)) - (p.value : ℚ))
    (target : Integral3 ((μ - 67) / 243))
    (price : 2 * 2 ^ g * (3 / 2 : ℚ) ^ e ≤ 5308443 / 4) : False := by
  have hE := three_half_mul e
  have h2e : (0 : ℚ) ≤ 2 ^ e := by positivity
  have hq := mul_le_mul_of_nonneg_right price h2e
  have hsQ : (4 * 2 ^ (g + 1) * 3 ^ e : ℚ) ≤ 5308443 * 2 ^ e := by
    have e1 : (4 * 2 ^ (g + 1) * 3 ^ e : ℚ) = 4 * (2 * 2 ^ g * (3 / 2) ^ e * 2 ^ e) := by
      linear_combination (-(8 * 2 ^ g : ℚ)) * hE
    rw [e1]
    linarith
  have hsN : 4 * 2 ^ (g + 1) * 3 ^ e ≤ 5308443 * 2 ^ e := by exact_mod_cast hsQ
  rw [← hg] at hsN
  have hd : Integral3 ((32 : ℚ) * 2 ^ e) := int3_mul int3_32 (int3_pow2 e)
  have eq : (((2 : ℤ) ^ p.doubles * 3 ^ e * 504291 - 32 * (67 + (p.value : ℤ)) * 2 ^ e : ℤ) : ℚ) =
      32 * 2 ^ e * 3 ^ 5 * ((μ - 67) / 243) := by
    rw [hg]
    push_cast
    linear_combination (-(32 * 2 ^ e : ℚ)) * hμ - (2 * 504291 * 2 ^ g : ℚ) * hE
  have hdvd := int3_dvd_of_eq 5 hd target eq
  apply DyadicMixedShort.no_remain hp ht he hsN
  have h243 : (243 : ℤ) = 3 ^ 5 := by norm_num
  rw [h243]
  exact hdvd

/-- Fewer than ten inverse letters remain after the signed prefix. -/
theorem short_case {k : ℕ} {p : State} (hp : Reach k p) {g : ℕ} (hg : p.doubles = g + 1)
    {N : ℚ} (hN : N = 2 ^ g * (504291 / 16) - (p.value : ℚ)) {n : ℕ} (hn : n < 10)
    (ht : 10 ≤ n + p.trailing)
    (target : Integral3 ((run (List.replicate n Letter.I) N - 67) / 243))
    (price : 2 * 2 ^ g * slope (List.replicate n Letter.I) ≤ 5308443 / 4) : False := by
  have hμ := run_tower_mul n N
  have hσ := slope_tower_mul n
  have h3n : (0 : ℚ) ≤ 3 ^ n := by positivity
  have hq := mul_le_mul_of_nonneg_right price h3n
  have hsQ : (4 * 2 ^ (g + 1) * 2 ^ n : ℚ) ≤ 5308443 * 3 ^ n := by
    have e1 : (4 * 2 ^ (g + 1) * 2 ^ n : ℚ) =
        4 * (2 * 2 ^ g * slope (List.replicate n Letter.I) * 3 ^ n) := by
      linear_combination (-(8 * 2 ^ g : ℚ)) * hσ
    rw [e1]
    linarith
  have hsN : 4 * 2 ^ (g + 1) * 2 ^ n ≤ 5308443 * 3 ^ n := by exact_mod_cast hsQ
  rw [← hg] at hsN
  have e : (((2 : ℤ) ^ n * (2 ^ p.doubles * 504291 + 32 - 32 * (p.value : ℤ)) -
      2176 * 3 ^ n : ℤ) : ℚ) =
      32 * 3 ^ (n + 5) * ((run (List.replicate n Letter.I) N - 67) / 243) := by
    rw [hg]
    push_cast
    linear_combination (-32 : ℚ) * hμ - (32 * 2 ^ n : ℚ) * hN
  exact DyadicMixedShort.no_short hp hn ht hsN (int3_dvd_of_eq (n + 5) int3_32 target e)

/-- At least ten inverse letters remain after the signed prefix: the checkpoint is an
integer (`h ≥ 5`) or one of the two dyadic roots `504267/8`, `504269/2`. -/
theorem long_case (hcensus : Census) {k : ℕ} {p : State} (hp : Reach k p)
    (ht : 1 ≤ p.trailing) {g : ℕ} (hg : p.doubles = g + 1) {N : ℚ}
    (hN : N = 2 ^ g * (504291 / 16) - (p.value : ℚ)) {w₂ : List Letter} (legal : Legal w₂ N)
    (hW : ∃ U, w₂ = U ++ List.replicate 10 Letter.I)
    (target : Integral3 ((run w₂ N - 67) / 243))
    (price : 2 * 2 ^ g * slope w₂ ≤ 5308443 / 4) : False := by
  obtain ⟨hv2, _, _, hvle, _⟩ := reach_bounds hp
  have hs2 := slope_pos w₂
  have hvpos : (0 : ℚ) < (p.value : ℚ) := by exact_mod_cast (by omega : 0 < p.value)
  have hNlt : N < 2 ^ g * (504291 / 16) := by
    rw [hN]
    linarith
  have h1 : slope w₂ * N < slope w₂ * (2 ^ g * (504291 / 16)) :=
    mul_lt_mul_of_pos_left hNlt hs2
  have h2 := run_le w₂ N
  have h3 : slope w₂ * (2 ^ g * (504291 / 16)) = (2 * 2 ^ g * slope w₂) * (504291 / 32) := by
    ring
  have h4 : (2 * 2 ^ g * slope w₂) * (504291 / 32) ≤ 5308443 / 4 * (504291 / 32) :=
    mul_le_mul_of_nonneg_right price (by norm_num)
  have bound : run w₂ N * 128 < 5308443 * 504291 := by linarith
  by_cases h5 : 5 ≤ p.doubles
  · obtain ⟨c, hc⟩ : ∃ c, g = c + 4 := ⟨g - 4, by omega⟩
    subst hc
    have hpow : 2 ^ p.doubles = 32 * 2 ^ c := by
      rw [hg]
      ring
    have hcpos : 0 < 2 ^ c := by positivity
    have hle32 : p.value ≤ 32 * 2 ^ c := by
      rw [← hpow]
      exact hvle
    have hlt : p.value < 504291 * 2 ^ c := by linarith
    have hle : p.value ≤ 504291 * 2 ^ c := le_of_lt hlt
    have hNn : N = ((504291 * 2 ^ c - p.value : ℕ) : ℚ) := by
      rw [hN, Nat.cast_sub hle]
      push_cast
      ring
    have hpos : 0 < 504291 * 2 ^ c - p.value := Nat.sub_pos_of_lt hlt
    have hck : Checkpoint (504291 * 2 ^ c - p.value) := by
      have hsub : p.doubles - 5 = c := by omega
      refine Or.inr ⟨k, p, hp, h5, ?_⟩
      rw [hsub]
      exact Nat.sub_add_cancel hle
    obtain ⟨U, hU⟩ := hW
    rw [hNn] at legal target bound
    exact final_step hcensus hck hpos hU legal rfl target bound
  · rcases DyadicMixedShort.small_prefix hp (by omega) ht with ⟨hd, hv⟩ | ⟨hd, hv⟩
    · have hg1 : g = 1 := by omega
      subst hg1
      have hx : N * 2 ^ 3 = ((504267 : ℤ) : ℚ) := by
        rw [hN, hv]
        norm_num
      exact dyadic_root_case hcensus DyadicMergeThresholdEight.no_padding_escape.2.1 hx legal hW
        target bound
    · have hg3 : g = 3 := by omega
      subst hg3
      have hx : N * 2 ^ 1 = ((504269 : ℤ) : ℚ) := by
        rw [hN, hv]
        norm_num
      exact dyadic_root_case hcensus DyadicMergeThresholdEight.no_padding_escape.2.2 hx legal hW
        target bound

/-- A word that begins with `D` after `n ≥ 1` forward steps. -/
theorem after_double (hcensus : Census) (n : ℕ) (hn : 1 ≤ n) (W' : List Letter)
    (legal : Legal W' (2 * pt n))
    (target : Integral3 ((run W' (2 * pt n) - 67) / 243))
    (price : 2 * slope W' * (3 / 2) ^ n ≤ 5308443 / 4)
    (shape : 10 ≤ tr 0 W') : False := by
  by_cases hb : invs W' < n
  · obtain ⟨e, he⟩ : ∃ e, n = invs W' + e := ⟨n - invs W', by omega⟩
    have he1 : 1 ≤ e := by omega
    obtain ⟨v, hs, hrun⟩ := signed_prefix W' n e he legal
    obtain ⟨k, p, hp, hv, hd, htr⟩ := reach_of_signed W' Reach.first hs
    have hd' : p.doubles = doubles W' + 1 := by
      have e1 : (DeepSliceSignedShort.first).doubles = 1 := rfl
      omega
    have ht' : 10 ≤ p.trailing := by
      have e2 : p.trailing = tr 0 W' := htr
      omega
    have hW := slope_weight W'
    have hprice : 2 * 2 ^ doubles W' * (3 / 2 : ℚ) ^ e ≤ 5308443 / 4 := by
      have e3 : 2 * 2 ^ doubles W' * (3 / 2 : ℚ) ^ e = 2 * slope W' * (3 / 2) ^ n := by
        rw [he]
        linear_combination (-(2 * (3 / 2) ^ e : ℚ)) * hW
      rw [e3]
      exact price
    have hμ : run W' (2 * pt n) =
        2 ^ doubles W' * ((3 / 2) ^ e * (504291 / 16)) - (p.value : ℚ) := by
      rw [hrun, hv]
    exact remain_case hp hd' ht' he1 hμ target hprice
  · obtain ⟨w₁, w₂, u, rfl, hi, rfl⟩ := split_invs W' n hn (by omega)
    obtain ⟨legal₁, legal₂⟩ := (legal_append _ _ _).mp legal
    obtain ⟨v, hs, hrun⟩ := signed_prefix (u ++ [Letter.I]) n 0 (by omega) legal₁
    obtain ⟨k, p, hp, hv, hd, htr⟩ := reach_of_signed (u ++ [Letter.I]) Reach.first hs
    have hd' : p.doubles = doubles (u ++ [Letter.I]) + 1 := by
      have e1 : (DeepSliceSignedShort.first).doubles = 1 := rfl
      omega
    have htr' : p.trailing = tr 0 (u ++ [Letter.I]) := htr
    have ht1 : 1 ≤ p.trailing := by
      have e2 := tr_append u [Letter.I] 0
      have e3 : tr (tr 0 u) [Letter.I] = tr 0 u + 1 := rfl
      omega
    have hN : run (u ++ [Letter.I]) (2 * pt n) =
        2 ^ doubles (u ++ [Letter.I]) * (504291 / 16) - (p.value : ℚ) := by
      rw [hrun, hv]
      ring
    have target₂ : Integral3
        ((run w₂ (run (u ++ [Letter.I]) (2 * pt n)) - 67) / 243) := by
      have h := target
      rw [run_append] at h
      exact h
    have hW1 := slope_weight (u ++ [Letter.I])
    rw [hi] at hW1
    have price₂ : 2 * 2 ^ doubles (u ++ [Letter.I]) * slope w₂ ≤ 5308443 / 4 := by
      have e3 : 2 * 2 ^ doubles (u ++ [Letter.I]) * slope w₂ =
          2 * slope (u ++ [Letter.I] ++ w₂) * (3 / 2) ^ n := by
        rw [slope_append]
        linear_combination (-(2 * slope w₂)) * hW1
      rw [e3]
      exact price
    rcases long_or_short (u ++ [Letter.I]) w₂ shape with ⟨m, hm, rfl, h10⟩ | hlong
    · exact short_case hp hd' hN hm (by omega) target₂ price₂
    · exact long_case hcensus hp ht1 hd' hN legal₂ hlong target₂ price₂

/-- No word through the mixed point: forward steps `i`, backward word `W`, target residue,
price and the shape forced by `2 ^ 10 ∣ m + 1`. -/
theorem no_word (hcensus : Census) : ∀ (i : ℕ) (W : List Letter), Legal W (pt i) →
    Integral3 ((run W (pt i) - 67) / 243) → slope W * (3 / 2) ^ i ≤ 5308443 / 4 →
    ((∃ n, n < 10 ∧ W = List.replicate n Letter.I) ∨ 10 ≤ tr 0 W) → False := by
  intro i
  induction i with
  | zero =>
    intro W legal target price shape
    rcases shape with ⟨n, hn, rfl⟩ | shape
    · exact pure_tower_case hn target
    · have hx : pt 0 * 2 ^ 5 = ((504259 : ℤ) : ℚ) := by
        rw [pt_def]
        norm_num
      have hp0 : pt 0 = 504259 / 32 := by
        rw [pt_def]
        norm_num
      have h1 := run_le W (pt 0)
      have hprice : slope W ≤ 5308443 / 4 := by
        have h := price
        rw [pow_zero, mul_one] at h
        exact h
      have h2 : slope W * pt 0 ≤ 5308443 / 4 * pt 0 :=
        mul_le_mul_of_nonneg_right hprice (by rw [hp0]; norm_num)
      have bound : run W (pt 0) * 128 < 5308443 * 504291 := by
        rw [hp0] at h1 h2 ⊢
        linarith
      exact dyadic_root_case hcensus DyadicMergeThresholdEight.no_padding_escape.1 hx legal
        (tr_split shape) target bound
  | succ i ih =>
    intro W legal target price shape
    cases W with
    | nil => exact empty_case i target
    | cons c W' =>
      cases c with
      | D =>
        have shape' : 10 ≤ tr 0 W' := by
          rcases shape with ⟨n, _, e⟩ | h
          · exact absurd e (D_ne_replicate W' n)
          · exact h
        obtain ⟨_, legal'⟩ := legal
        have price' : 2 * slope W' * (3 / 2) ^ (i + 1) ≤ 5308443 / 4 := price
        have target' : Integral3 ((run W' (2 * pt (i + 1)) - 67) / 243) := target
        exact after_double hcensus (i + 1) (by omega) W' legal' target' price' shape'
      | I =>
        have hpt : (2 * pt (i + 1) - 1) / 3 = pt i := by
          rw [pt_def, pt_def]
          ring
        obtain ⟨_, legal'⟩ := legal
        rw [hpt] at legal'
        have target' : Integral3 ((run W' (pt i) - 67) / 243) := by
          have h : Integral3 ((run W' ((2 * pt (i + 1) - 1) / 3) - 67) / 243) := target
          rw [hpt] at h
          exact h
        have price' : slope W' * (3 / 2) ^ i ≤ 5308443 / 4 := by
          have h : 2 / 3 * slope W' * (3 / 2) ^ (i + 1) ≤ 5308443 / 4 := price
          have e : 2 / 3 * slope W' * (3 / 2 : ℚ) ^ (i + 1) = slope W' * (3 / 2) ^ i := by ring
          rw [e] at h
          exact h
        exact ih W' legal' target' price' (shape_tail shape)

/-! ### From a line on an integer class to the rational point -/

/-- `2 ^ 10 ∣ m + 1` forces the word to be a short pure tower or to end with ten `I`. -/
theorem back_tail {y m : ℕ} {W : List Letter} (hb : Back y W m) (hm : 2 ^ 10 ∣ m + 1) :
    (∃ n, n < 10 ∧ W = List.replicate n Letter.I) ∨ 10 ≤ tr 0 W := by
  rcases suffix_cases W with ⟨n, rfl⟩ | ⟨U, n, rfl⟩
  · by_cases h : n < 10
    · exact Or.inl ⟨n, h, rfl⟩
    · apply Or.inr
      rw [tr_replicate]
      omega
  · apply Or.inr
    rw [tr_append]
    show 10 ≤ tr 0 (List.replicate n Letter.I)
    rw [tr_replicate]
    by_contra hlt
    obtain ⟨k, _, hk⟩ := back_split hb
    have ht := tower_identity (back_D hk)
    obtain ⟨c, hc⟩ := hm
    obtain ⟨d, hd⟩ : ∃ d, 9 = n + d := ⟨9 - n, by omega⟩
    have e10 : (2 : ℕ) ^ 10 = 2 ^ n * (2 * 2 ^ d) := by
      rw [show (10 : ℕ) = n + d + 1 by omega]
      ring
    rw [hc, e10] at ht
    have hpos : 0 < 2 ^ n := by positivity
    have h2 : 2 ^ n * (2 * (3 ^ n * 2 ^ d * c)) = 2 ^ n * (2 * k + 1) := by
      rw [← ht]
      ring
    have h3 := Nat.eq_of_mul_eq_mul_left hpos h2
    omega

/-- Affine interpolation: a word that is a legal inverse path at two integers is
3-admissible at every point `x₀ + (x₁ - x₀) q` with `q` integral at 3. -/
theorem transfer : ∀ (W : List Letter) {x₀ x₁ m₀ m₁ : ℕ} (q : ℚ), Integral3 q →
    Back x₀ W m₀ → Back x₁ W m₁ →
    Legal W ((x₀ : ℚ) + ((x₁ : ℚ) - x₀) * q) ∧
      run W ((x₀ : ℚ) + ((x₁ : ℚ) - x₀) * q) = (m₀ : ℚ) + ((m₁ : ℚ) - m₀) * q := by
  intro W
  induction W with
  | nil =>
    intro x₀ x₁ m₀ m₁ q _ h₀ h₁
    have e₀ := back_nil h₀
    have e₁ := back_nil h₁
    subst e₀
    subst e₁
    exact ⟨trivial, rfl⟩
  | cons c W ih =>
    intro x₀ x₁ m₀ m₁ q hq h₀ h₁
    have hx : Integral3 ((x₀ : ℚ) + ((x₁ : ℚ) - x₀) * q) :=
      int3_add (int3_nat x₀) (int3_mul (int3_sub (int3_nat x₁) (int3_nat x₀)) hq)
    cases c with
    | D =>
      obtain ⟨hl, hr⟩ := ih q hq (back_D h₀) (back_D h₁)
      have e : ((2 * x₀ : ℕ) : ℚ) + (((2 * x₁ : ℕ) : ℚ) - ((2 * x₀ : ℕ) : ℚ)) * q =
          2 * ((x₀ : ℚ) + ((x₁ : ℚ) - x₀) * q) := by
        push_cast
        ring
      rw [e] at hl hr
      exact ⟨⟨int3_two_mul hx, hl⟩, hr⟩
    | I =>
      obtain ⟨u₀, p₀, t₀⟩ := back_I h₀
      obtain ⟨u₁, p₁, t₁⟩ := back_I h₁
      obtain ⟨hl, hr⟩ := ih q hq t₀ t₁
      have c₀ : 3 * (u₀ : ℚ) + 1 = 2 * x₀ := by exact_mod_cast p₀
      have c₁ : 3 * (u₁ : ℚ) + 1 = 2 * x₁ := by exact_mod_cast p₁
      have e : (u₀ : ℚ) + ((u₁ : ℚ) - u₀) * q =
          (2 * ((x₀ : ℚ) + ((x₁ : ℚ) - x₀) * q) - 1) / 3 := by
        linear_combination ((1 - q) / 3) * c₀ + (q / 3) * c₁
      have hI : Integral3 ((2 * ((x₀ : ℚ) + ((x₁ : ℚ) - x₀) * q) - 1) / 3) := by
        rw [← e]
        exact int3_add (int3_nat u₀) (int3_mul (int3_sub (int3_nat u₁) (int3_nat u₀)) hq)
      rw [e] at hl hr
      exact ⟨⟨hI, hl⟩, hr⟩

/-- `i` forward steps on a number `≡ -1 (mod 2 ^ i)`, over `ℚ`. -/
theorem fwd_cast {i z : ℕ} (h : 2 ^ i ∣ z + 1) :
    ((shortcutStep^[i] z : ℕ) : ℚ) = (3 / 2) ^ i * ((z : ℚ) + 1) - 1 := by
  obtain ⟨q, hq⟩ := h
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hq
      omega
    · exact h0
  have hz : z = 2 ^ i * q - 1 := by omega
  have h3 : 0 < 3 ^ i * q := Nat.mul_pos (by positivity) hqpos
  have hy : shortcutStep^[i] z + 1 = 3 ^ i * q := by
    rw [hz, odd_iter i q hqpos]
    omega
  have hyQ : ((shortcutStep^[i] z : ℕ) : ℚ) + 1 = 3 ^ i * q := by exact_mod_cast hy
  have hzQ : (z : ℚ) + 1 = 2 ^ i * q := by exact_mod_cast hq
  have hE := three_half_mul i
  linear_combination hyQ - (3 / 2 : ℚ) ^ i * hzQ - (q : ℚ) * hE

/-! ### The model -/

/-- Number of odd steps among the first `i` shortcut steps from `n`. -/
def oddSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, n => n % 2 + oddSteps i (shortcutStep n)

/-- A drop line on the class `r (mod 2 ^ a 3 ^ j)`: a forward prefix of `i ≤ a` steps,
`o` of them odd, with `3 ^ o < 2 ^ i`. -/
def DropLine (a r : ℕ) : Prop := ∃ i, i ≤ a ∧ 3 ^ oddSteps i r < 2 ^ i

/-- A merge line on the class `r (mod 2 ^ a 3 ^ j)`: `i ≤ a` forward steps, then a backward
word `W` which on every member `z` of the class is a legal inverse path from `T^i z` to a
target `m ≡ 67 (mod 243)`, `m ≡ -1 (mod 2 ^ E)` with `θ(m) = (4 m + 2) / 5308443 < z`. -/
def MergeLine (E a j r : ℕ) : Prop :=
  ∃ i, i ≤ a ∧ ∃ W : List Letter, ∀ t : ℕ, ∃ m,
    Back (shortcutStep^[i] (r + 2 ^ a * 3 ^ j * t)) W m ∧
      m % 243 = 67 ∧ 2 ^ E ∣ m + 1 ∧ 4 * m + 2 < 5308443 * (r + 2 ^ a * 3 ^ j * t)

/-- The class `r (mod 2 ^ a 3 ^ j)` contains the point `(-1, 504259/32)` of `ℤ₂ × ℤ₃`. -/
def AtPoint (a j r : ℕ) : Prop := 2 ^ a ∣ r + 1 ∧ (3 : ℤ) ^ j ∣ 32 * (r : ℤ) - 504259

theorem oddSteps_all : ∀ (i q : ℕ), 0 < q → oddSteps i (2 ^ i * q - 1) = i := by
  intro i
  induction i with
  | zero =>
    intro q _
    rfl
  | succ i ih =>
    intro q hq
    obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ i * q := ⟨_, rfl⟩
    have hapos : 0 < a := by
      rw [ha]
      exact Nat.mul_pos (by positivity) hq
    have e1 : 2 ^ (i + 1) * q = 2 * a := by
      rw [ha]
      ring
    have e2 : 2 ^ i * (3 * q) = 3 * a := by
      rw [ha]
      ring
    have hodd : (2 * a - 1) % 2 = 1 := by omega
    have hstep : shortcutStep (2 * a - 1) = 3 * a - 1 := by
      rw [step_odd hodd]
      omega
    have hrec := ih (3 * q) (by omega)
    rw [e2] at hrec
    have e3 : oddSteps (i + 1) (2 * a - 1) =
        (2 * a - 1) % 2 + oddSteps i (shortcutStep (2 * a - 1)) := rfl
    have e4 : oddSteps (i + 1) (2 * a - 1) = 1 + i := by
      rw [e3, hodd, hstep, hrec]
    rw [e1]
    omega

theorem no_drop {a r : ℕ} (ha : 2 ^ a ∣ r + 1) : ¬ DropLine a r := by
  rintro ⟨i, hi, hlt⟩
  have h2 : 2 ^ i ∣ r + 1 := (Nat.pow_dvd_pow 2 hi).trans ha
  obtain ⟨q, hq⟩ := h2
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hq
      omega
    · exact h0
  have hr : r = 2 ^ i * q - 1 := by omega
  rw [hr, oddSteps_all i q hqpos] at hlt
  exact absurd hlt (Nat.not_lt.mpr (Nat.pow_le_pow_left (by norm_num) i))

theorem no_merge (hcensus : Census) {a j r : ℕ} (ha : 2 ^ a ∣ r + 1)
    (hj : (3 : ℤ) ^ j ∣ 32 * (r : ℤ) - 504259) {i : ℕ} (hi : i ≤ a) {W : List Letter}
    (hline : ∀ t : ℕ, ∃ m, Back (shortcutStep^[i] (r + 2 ^ a * 3 ^ j * t)) W m ∧
      m % 243 = 67 ∧ 2 ^ 10 ∣ m + 1 ∧ 4 * m + 2 < 5308443 * (r + 2 ^ a * 3 ^ j * t)) :
    False := by
  have hdiv : ∀ t : ℕ, 2 ^ i ∣ (r + 2 ^ a * 3 ^ j * t) + 1 := by
    intro t
    have h1 : 2 ^ i ∣ 2 ^ a := Nat.pow_dvd_pow 2 hi
    have h2 : 2 ^ i ∣ r + 1 := h1.trans ha
    have h3 : 2 ^ i ∣ 2 ^ a * 3 ^ j * t := (h1.mul_right _).mul_right _
    have e : r + 2 ^ a * 3 ^ j * t + 1 = (r + 1) + 2 ^ a * 3 ^ j * t := by ring
    rw [e]
    exact dvd_add h2 h3
  -- the price coefficient
  obtain ⟨cf, hcf⟩ : ∃ cf : ℚ, cf = slope W * (3 / 2) ^ i := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℚ, d = run W (-1) := ⟨_, rfl⟩
  have price : cf ≤ 5308443 / 4 := by
    by_contra hcon
    have hlt : 5308443 / 4 < cf := not_le.mp hcon
    obtain ⟨δ, hδ⟩ : ∃ δ : ℚ, δ = 4 * cf - 5308443 := ⟨_, rfl⟩
    have hδpos : 0 < δ := by
      rw [hδ]
      linarith
    obtain ⟨t, ht⟩ := exists_nat_gt (-(4 * cf + 4 * d + 2) * δ⁻¹)
    obtain ⟨m, hb, _, _, hprice⟩ := hline t
    have hbe := back_eval hb
    have hdiff := run_difference W ((shortcutStep^[i] (r + 2 ^ a * 3 ^ j * t) : ℕ) : ℚ) (-1)
    have hft := fwd_cast (hdiv t)
    have hmQ : (m : ℚ) = cf * (((r + 2 ^ a * 3 ^ j * t : ℕ) : ℚ) + 1) + d := by
      rw [hcf, hd]
      linear_combination (-1 : ℚ) * hbe + hdiff + slope W * hft
    have hpQ : 4 * (m : ℚ) + 2 < 5308443 * ((r + 2 ^ a * 3 ^ j * t : ℕ) : ℚ) := by
      exact_mod_cast hprice
    have hM : 0 < 2 ^ a * 3 ^ j := by positivity
    have htz : t ≤ r + 2 ^ a * 3 ^ j * t := by
      have h1 : 1 * t ≤ 2 ^ a * 3 ^ j * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hM)
      rw [Nat.one_mul] at h1
      exact le_trans h1 (Nat.le_add_left _ _)
    have htzQ : (t : ℚ) ≤ ((r + 2 ^ a * 3 ^ j * t : ℕ) : ℚ) := by exact_mod_cast htz
    obtain ⟨zq, hzq⟩ : ∃ zq : ℚ, zq = ((r + 2 ^ a * 3 ^ j * t : ℕ) : ℚ) := ⟨_, rfl⟩
    rw [← hzq] at hmQ hpQ htzQ
    have h5 := mul_lt_mul_of_pos_right ht hδpos
    have e5 : -(4 * cf + 4 * d + 2) * δ⁻¹ * δ = -(4 * cf + 4 * d + 2) := by
      rw [mul_assoc, inv_mul_cancel₀ hδpos.ne', mul_one]
    rw [e5] at h5
    have h6 : (t : ℚ) * δ ≤ zq * δ := mul_le_mul_of_nonneg_right htzQ (le_of_lt hδpos)
    have e6 : zq * δ = 4 * (cf * (zq + 1) + d) + 2 - 5308443 * zq - (4 * cf + 4 * d + 2) := by
      rw [hδ]
      ring
    rw [hmQ] at hpQ
    linarith
  -- the two base members and the shape of the word
  obtain ⟨m₀, hb₀, hm₀, hd₀, _⟩ := hline 0
  obtain ⟨m₁, hb₁, hm₁, _, _⟩ := hline 1
  have shape := back_tail hb₀ hd₀
  -- the interpolation parameter
  obtain ⟨c, hc⟩ := hj
  have hcQ : 32 * (r : ℚ) - 504259 = 3 ^ j * (c : ℚ) := by exact_mod_cast hc
  obtain ⟨q, hqdef⟩ : ∃ q : ℚ, q = -(c : ℚ) * (1 / 32) * (1 / 2) ^ a := ⟨_, rfl⟩
  have hq : Integral3 q := by
    rw [hqdef]
    exact int3_mul (int3_mul (int3_neg (int3_int c)) int3_c32) (int3_half_pow a)
  have h0 : ((shortcutStep^[i] (r + 2 ^ a * 3 ^ j * 0) : ℕ) : ℚ) =
      (3 / 2) ^ i * ((r : ℚ) + 1) - 1 := by
    have h := fwd_cast (hdiv 0)
    rw [h]
    push_cast
    ring
  have h1 : ((shortcutStep^[i] (r + 2 ^ a * 3 ^ j * 1) : ℕ) : ℚ) =
      (3 / 2) ^ i * ((r : ℚ) + 2 ^ a * 3 ^ j + 1) - 1 := by
    have h := fwd_cast (hdiv 1)
    rw [h]
    push_cast
    ring
  have hA := two_mul_half a
  have hpoint : ((shortcutStep^[i] (r + 2 ^ a * 3 ^ j * 0) : ℕ) : ℚ) +
      (((shortcutStep^[i] (r + 2 ^ a * 3 ^ j * 1) : ℕ) : ℚ) -
        ((shortcutStep^[i] (r + 2 ^ a * 3 ^ j * 0) : ℕ) : ℚ)) * q = pt i := by
    rw [pt_def]
    linear_combination (1 - q) * h0 + q * h1 + ((3 / 2) ^ i * 2 ^ a * 3 ^ j) * hqdef -
      ((3 / 2) ^ i * 3 ^ j * (c : ℚ) / 32) * hA + ((3 / 2) ^ i / 32) * hcQ
  obtain ⟨hlegal, hrun⟩ := transfer W q hq hb₀ hb₁
  rw [hpoint] at hlegal hrun
  -- the target residue at the point
  obtain ⟨k₀, hk₀⟩ := mod243 hm₀
  obtain ⟨k₁, hk₁⟩ := mod243 hm₁
  have hm₀Q : (m₀ : ℚ) = 67 + 243 * (k₀ : ℚ) := by exact_mod_cast hk₀
  have hm₁Q : (m₁ : ℚ) = 67 + 243 * (k₁ : ℚ) := by exact_mod_cast hk₁
  have target : Integral3 ((run W (pt i) - 67) / 243) := by
    have e : (run W (pt i) - 67) / 243 = (k₀ : ℚ) + ((k₁ : ℚ) - k₀) * q := by
      rw [hrun, hm₀Q, hm₁Q]
      ring
    rw [e]
    exact int3_add (int3_nat k₀) (int3_mul (int3_sub (int3_nat k₁) (int3_nat k₀)) hq)
  rw [hcf] at price
  exact no_word hcensus i W hlegal target price shape

/-- **No line through the mixed point.**  A class `r (mod 2 ^ a 3 ^ j)` that contains
`(-1, 504259/32)` carries neither a drop line nor a merge line with `E = 10`. -/
theorem no_line_at_point (hcensus : Census) {a j r : ℕ} (hp : AtPoint a j r) :
    ¬ DropLine a r ∧ ¬ MergeLine 10 a j r := by
  obtain ⟨ha, hj⟩ := hp
  refine ⟨no_drop ha, ?_⟩
  rintro ⟨i, hi, W, hline⟩
  exact no_merge hcensus ha hj hi hline

theorem merge_mono {E a j r : ℕ} (hE : 10 ≤ E) (h : MergeLine E a j r) :
    MergeLine 10 a j r := by
  obtain ⟨i, hi, W, hline⟩ := h
  refine ⟨i, hi, W, fun t => ?_⟩
  obtain ⟨m, hb, hm, hd, hlt⟩ := hline t
  exact ⟨m, hb, hm, (Nat.pow_dvd_pow 2 hE).trans hd, hlt⟩

/-- Integers arbitrarily close to the mixed point. -/
theorem exists_point (A J N : ℕ) (hJ : 1 ≤ J) :
    ∃ z : ℕ, N ≤ z ∧ 2 ^ A ∣ z + 1 ∧ (3 : ℤ) ^ J ∣ 32 * (z : ℤ) - 504259 := by
  have hco : Nat.Coprime (2 ^ (A + 5)) (3 ^ J) := Nat.Coprime.pow _ _ (by decide)
  have h3 : 1 < 3 ^ J := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 3) hJ
    omega
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ (A + 5) * c % 3 ^ J = 1 := by
    obtain ⟨k, hk0, hk1⟩ := Nat.chineseRemainder hco 0 1
    obtain ⟨c, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hk0
    refine ⟨c, ?_⟩
    have h1 : 2 ^ (A + 5) * c % 3 ^ J = 1 % 3 ^ J := hk1
    rw [h1]
    exact Nat.mod_eq_of_lt h3
  have hdm := Nat.div_add_mod (2 ^ (A + 5) * c) (3 ^ J)
  rw [hc] at hdm
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ (A + 5) * c / 3 ^ J := ⟨_, rfl⟩
  rw [← hD] at hdm
  obtain ⟨x, hx⟩ : ∃ x, x = 504291 * c + 3 ^ J * (N + 1) := ⟨_, rfl⟩
  have h3pos : 0 < 3 ^ J := by positivity
  have h2pos : 0 < 2 ^ A := by positivity
  have hxN : N + 1 ≤ x := by
    have h : 1 * (N + 1) ≤ 3 ^ J * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) (Nat.succ_le_of_lt h3pos)
    rw [Nat.one_mul] at h
    rw [hx]
    exact le_trans h (Nat.le_add_left _ _)
  have hxz : x ≤ 2 ^ A * x := by
    have h : 1 * x ≤ 2 ^ A * x := Nat.mul_le_mul_right x (Nat.succ_le_of_lt h2pos)
    rw [Nat.one_mul] at h
    exact h
  obtain ⟨hNz, hz1⟩ := pred_facts hxN hxz
  refine ⟨2 ^ A * x - 1, hNz, ⟨x, hz1⟩, ?_⟩
  have hzZ : ((2 ^ A * x - 1 : ℕ) : ℤ) + 1 =
      2 ^ A * (504291 * (c : ℤ) + 3 ^ J * ((N : ℤ) + 1)) := by
    have h : 2 ^ A * x - 1 + 1 = 2 ^ A * (504291 * c + 3 ^ J * (N + 1)) := by
      rw [← hx]
      exact hz1
    exact_mod_cast h
  have hPZ : (2 : ℤ) ^ (A + 5) * (c : ℤ) = 3 ^ J * (D : ℤ) + 1 := by exact_mod_cast hdm.symm
  refine ⟨504291 * (D : ℤ) + 2 ^ (A + 5) * ((N : ℤ) + 1), ?_⟩
  linear_combination 32 * hzZ + 504291 * hPZ

theorem exists_bound (L : List (ℕ × ℕ × ℕ)) : ∃ B, ∀ l ∈ L, l.1 ≤ B ∧ l.2.1 ≤ B := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + x.1 + x.2.1, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨by omega, by omega⟩
    · have h := hB l hl
      exact ⟨by omega, by omega⟩

/-- **No finite cover for `E ≥ 10`.**  For every finite family of lines `(a, j, r)`, each a
drop line or a merge line with exponent `E ≥ 10` on the class `r (mod 2 ^ a 3 ^ j)`, there
are arbitrarily large odd `z ≡ 2 (mod 3)` in none of the classes. -/
theorem no_finite_cover (hcensus : Census) {E : ℕ} (hE : 10 ≤ E) (L : List (ℕ × ℕ × ℕ))
    (hL : ∀ l ∈ L, DropLine l.1 l.2.2 ∨ MergeLine E l.1 l.2.1 l.2.2) (N : ℕ) :
    ∃ z, N ≤ z ∧ z % 2 = 1 ∧ z % 3 = 2 ∧
      ∀ l ∈ L, ¬ Nat.ModEq (2 ^ l.1 * 3 ^ l.2.1) z l.2.2 := by
  obtain ⟨B, hB⟩ := exists_bound L
  obtain ⟨z, hN, h2, h3⟩ := exists_point (B + 1) (B + 1) N (by omega)
  refine ⟨z, hN, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h2
    have e : z + 1 = 2 * (2 ^ B * x) := by
      rw [hx]
      ring
    omega
  · obtain ⟨e, he⟩ := h3
    have e' : 32 * (z : ℤ) = 3 * (3 ^ B * e + 168086) + 1 := by
      linear_combination he
    exact mod3_of e'
  · intro l hl hmod
    obtain ⟨ha, hj⟩ := hB l hl
    have hdvd : ((2 ^ l.1 * 3 ^ l.2.1 : ℕ) : ℤ) ∣ (l.2.2 : ℤ) - (z : ℤ) :=
      (Nat.modEq_iff_dvd).mp hmod
    push_cast at hdvd
    have hd2 : (2 : ℤ) ^ l.1 ∣ (l.2.2 : ℤ) - z := dvd_of_mul_right_dvd hdvd
    have hd3 : (3 : ℤ) ^ l.2.1 ∣ (l.2.2 : ℤ) - z := dvd_of_mul_left_dvd hdvd
    have hz2 : (2 : ℤ) ^ l.1 ∣ (z : ℤ) + 1 := by
      have h : 2 ^ l.1 ∣ z + 1 := (Nat.pow_dvd_pow 2 (by omega)).trans h2
      exact_mod_cast h
    have hz3 : (3 : ℤ) ^ l.2.1 ∣ 32 * (z : ℤ) - 504259 :=
      (pow_dvd_pow (3 : ℤ) (by omega)).trans h3
    have hp1 : 2 ^ l.1 ∣ l.2.2 + 1 := by
      have h : (2 : ℤ) ^ l.1 ∣ ((l.2.2 : ℤ) - z) + ((z : ℤ) + 1) := dvd_add hd2 hz2
      have e : ((l.2.2 : ℤ) - z) + ((z : ℤ) + 1) = ((l.2.2 + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e] at h
      exact_mod_cast h
    have hp2 : (3 : ℤ) ^ l.2.1 ∣ 32 * (l.2.2 : ℤ) - 504259 := by
      have h : (3 : ℤ) ^ l.2.1 ∣ 32 * ((l.2.2 : ℤ) - z) + (32 * (z : ℤ) - 504259) :=
        dvd_add (Dvd.dvd.mul_left hd3 32) hz3
      have e : 32 * ((l.2.2 : ℤ) - z) + (32 * (z : ℤ) - 504259) =
          32 * (l.2.2 : ℤ) - 504259 := by ring
      rw [e] at h
      exact h
    obtain ⟨hnd, hnm⟩ := no_line_at_point hcensus (a := l.1) (j := l.2.1) (r := l.2.2)
      ⟨hp1, hp2⟩
    rcases hL l hl with h | h
    · exact hnd h
    · exact hnm (merge_mono hE h)

#print axioms no_word
#print axioms no_line_at_point
#print axioms no_finite_cover

end CollatzConjecture.DyadicMixedPoint
