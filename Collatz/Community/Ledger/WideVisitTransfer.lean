import Collatz.Community.Ledger.ThreeRunVisitor

/-!
# Wide visitors: two opposite comparisons with smaller starts

Formalization of **anton's** research note n-37c8b68f12 ("The wide gaps admit a cheaper
visitor in the opposite orientation. Every least unbounded paired input needs both
equal-letter repeats"). The mathematics is anton's (his own Lean, namespace `WideVisit`,
is local and not on Principia); this file only checks it on the build server. It reuses
`x_run` and `w_run` of `Collatz/Community/Ledger/ThreeRunVisitor.lean`.

Status: a formalized claim about *least* unbounded starts (the `noDivergentOrbit` side). It
excludes a family of least unbounded starts only; it is not a step of a closing chain.

Shortcut map `shortcutStep` (`T`). The `i`-th parity triple of `x` starts at
`tri x i = T^[3i] x`. The triple is `H = 110` iff its start is `≡ 3 (mod 8)` and `L = 101` iff
its start is `≡ 1 (mod 8)` (`letterH_iff`, `letterL_iff`); on `H`, `8Y' = 9Y + 5`, on `L`,
`8Y' = 9Y + 7`. "Tiled by `H` and `L`" is `∀ i, tri x i % 8 = 1 ∨ tri x i % 8 = 3`.

* (a) `forward_relation`, `forward_transfer`: for `x ≡ 3 (mod 8)`, `x ≥ 19`, and
  `z = (x - 15)/4`, `T^3 x = 3 T z + 16`, and the relations `Y = 3W+16` / `Y = 3W+17` are
  carried along the triples as long as `LL` never occurs; then a bound on the orbit of the
  smaller start `z` bounds the orbit of `x`.
* (b) `opposite_relation`, `opposite_transfer`: for `x = 8^m u - 5` whose `m`-th triple is
  `L`, `z = 2^(2m+1) u - 1` satisfies `T^[2m+1] z = 3 V + 14` with `V = 9^m u - 5`, and the
  relations `W = 3Y+14` / `W = 9Y+44` are carried as long as `HH` never occurs from the
  first `L`; for `m ≥ 2`, `0 < z < x` and a bound on the orbit of `z` bounds that of `x`.
* (c) `wide_visit`: a least positive start with unbounded `collatzStep` orbit whose
  itinerary is tiled by `H` and `L` starts `H^m L` with `m ≥ 3` and has both `HH` and `LL`
  from the first `L` onwards. Corollaries `not_least_of_noLL`, `not_least_of_noHH`.

No `native_decide`.
-/

namespace CollatzConjecture.WideVisitTransfer

open Function CollatzConjecture CollatzConjecture.ThreeRunVisitor

/-! ### Triples and letters -/

/-- Start of the `i`-th parity triple of `x`. -/
def tri (x i : ℕ) : ℕ := shortcutStep^[3 * i] x

theorem tri_zero (x : ℕ) : tri x 0 = x := rfl

theorem tri_succ (x i : ℕ) : tri x (i + 1) = shortcutStep^[3] (tri x i) := by
  unfold tri
  rw [show 3 * (i + 1) = 3 + 3 * i by ring, iterate_add_apply]

theorem tri_succ' (x i : ℕ) : tri x (i + 1) = tri (shortcutStep^[3] x) i := by
  unfold tri
  rw [show 3 * (i + 1) = 3 * i + 3 by ring, iterate_add_apply]

theorem tri_add (x m n : ℕ) : tri x (m + n) = tri (shortcutStep^[3 * m] x) n := by
  unfold tri
  rw [show 3 * (m + n) = 3 * n + 3 * m by ring, iterate_add_apply]

theorem iter3 (y : ℕ) : shortcutStep^[3] y = shortcutStep (shortcutStep (shortcutStep y)) :=
  rfl

theorem iter2 (y : ℕ) : shortcutStep^[2] y = shortcutStep (shortcutStep y) := rfl

theorem T_spec (n : ℕ) : (n % 2 = 0 ∧ 2 * shortcutStep n = n) ∨
    (n % 2 = 1 ∧ 2 * shortcutStep n = 3 * n + 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · left; refine ⟨h, ?_⟩; rw [shortcutStep_of_even h]; omega
  · right; refine ⟨h, ?_⟩; rw [shortcutStep_of_odd h]; omega

theorem T_le (n : ℕ) : shortcutStep n ≤ 2 * n + 1 := by
  rcases T_spec n with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- The triple `H = 110` starts exactly at the residue `3 mod 8`. -/
theorem letterH_iff (y : ℕ) : y % 8 = 3 ↔
    (y % 2 = 1 ∧ shortcutStep y % 2 = 1 ∧ shortcutStep (shortcutStep y) % 2 = 0) := by
  have A := T_spec y
  have B := T_spec (shortcutStep y)
  constructor
  · intro h; omega
  · rintro ⟨a, b, c⟩; omega

/-- The triple `L = 101` starts exactly at the residue `1 mod 8`. -/
theorem letterL_iff (y : ℕ) : y % 8 = 1 ↔
    (y % 2 = 1 ∧ shortcutStep y % 2 = 0 ∧ shortcutStep (shortcutStep y) % 2 = 1) := by
  have A := T_spec y
  have B := T_spec (shortcutStep y)
  constructor
  · intro h; omega
  · rintro ⟨a, b, c⟩; omega

/-- Three shortcut steps on the residue classes used below. -/
theorem t3_spec (y : ℕ) :
    (y % 8 = 1 → 8 * shortcutStep^[3] y = 9 * y + 7) ∧
    (y % 8 = 3 → 8 * shortcutStep^[3] y = 9 * y + 5) ∧
    (y % 8 = 5 → 8 * shortcutStep^[3] y = 3 * y + 1) ∧
    (y % 8 = 6 → 8 * shortcutStep^[3] y = 9 * y + 10) ∧
    (y % 8 = 7 → 8 * shortcutStep^[3] y = 27 * y + 19) := by
  have A := T_spec y
  have B := T_spec (shortcutStep y)
  have C := T_spec (shortcutStep (shortcutStep y))
  rw [iter3]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

theorem t2_of_L {y : ℕ} (h : y % 8 = 1) : 4 * shortcutStep^[2] y = 3 * y + 1 := by
  have A := T_spec y
  have B := T_spec (shortcutStep y)
  rw [iter2]; omega

/-! ### Bounded orbits -/

/-- Bounded shortcut orbit. -/
def SBdd (n : ℕ) : Prop := ∃ B, ∀ k, shortcutStep^[k] n ≤ B

theorem sbdd_of_cbdd {n : ℕ} (h : ∃ B, ∀ k, collatzStep^[k] n ≤ B) : SBdd n := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun k => ?_⟩
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
  rw [← hi]; exact hB i

theorem collatz_cases (n : ℕ) : ∀ k, ∃ j, collatzStep^[k] n = shortcutStep^[j] n ∨
    (shortcutStep^[j] n % 2 = 1 ∧ collatzStep^[k] n = 3 * shortcutStep^[j] n + 1) := by
  intro k
  induction k with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨j, hj | ⟨hodd, hj⟩⟩ := ih
    · rw [iterate_succ_apply', hj]
      rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[j] n) with h | h
      · refine ⟨j + 1, Or.inl ?_⟩
        rw [iterate_succ_apply', shortcutStep_of_even h]
        have : Even (shortcutStep^[j] n) := by rw [Nat.even_iff]; exact h
        simp [collatzStep, this]
      · refine ⟨j, Or.inr ⟨h, ?_⟩⟩
        have : ¬ Even (shortcutStep^[j] n) := by rw [Nat.even_iff]; omega
        simp [collatzStep, this]
    · refine ⟨j + 1, Or.inl ?_⟩
      rw [iterate_succ_apply', hj, iterate_succ_apply', shortcutStep_of_odd hodd]
      have : Even (3 * shortcutStep^[j] n + 1) := by rw [Nat.even_iff]; omega
      simp [collatzStep, this]

theorem cbdd_of_sbdd {n : ℕ} (h : SBdd n) : ∃ B, ∀ k, collatzStep^[k] n ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨3 * B + 1, fun k => ?_⟩
  obtain ⟨j, hj | ⟨-, hj⟩⟩ := collatz_cases n k
  · rw [hj]; have := hB j; omega
  · rw [hj]; have := hB j; omega

theorem sbdd_of_iterate {n k : ℕ} (h : SBdd (shortcutStep^[k] n)) : SBdd n := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max B ((Finset.range k).sup fun i => shortcutStep^[i] n), fun i => ?_⟩
  by_cases hik : i < k
  · exact le_max_of_le_right
      (Finset.le_sup (f := fun i => shortcutStep^[i] n) (Finset.mem_range.2 hik))
  · have : shortcutStep^[i] n = shortcutStep^[i - k] (shortcutStep^[k] n) := by
      rw [← iterate_add_apply]; congr 1; omega
    rw [this]; exact le_max_of_le_left (hB _)

theorem sbdd_of_tri {y M : ℕ} (h : ∀ i, tri y i ≤ M) : SBdd y := by
  refine ⟨8 * M + 7, fun k => ?_⟩
  have hk : shortcutStep^[k] y = shortcutStep^[k % 3] (tri y (k / 3)) := by
    unfold tri; rw [← iterate_add_apply]; congr 1; omega
  rw [hk]
  have h0 := h (k / 3)
  have h1 := T_le (tri y (k / 3))
  have h2 := T_le (shortcutStep (tri y (k / 3)))
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with e | e | e
  · rw [e, iterate_zero_apply]; omega
  · rw [e, iterate_one]; omega
  · rw [e, iter2]; omega

/-- `x` is a least positive start whose `collatzStep` orbit is unbounded. -/
def LeastUnbounded (x : ℕ) : Prop :=
  0 < x ∧ ¬ (∃ B, ∀ k, collatzStep^[k] x ≤ B) ∧
    ∀ y, 0 < y → y < x → ∃ B, ∀ k, collatzStep^[k] y ≤ B

theorem LeastUnbounded.not_sbdd {x : ℕ} (h : LeastUnbounded x) : ¬ SBdd x :=
  fun hs => h.2.1 (cbdd_of_sbdd hs)

theorem LeastUnbounded.sbdd_of_lt {x y : ℕ} (h : LeastUnbounded x) (hy : 0 < y)
    (hyx : y < x) : SBdd y :=
  sbdd_of_cbdd (h.2.2 y hy hyx)

theorem LeastUnbounded.no_descent {x k : ℕ} (h : LeastUnbounded x)
    (h0 : 0 < shortcutStep^[k] x) (hlt : shortcutStep^[k] x < x) : False :=
  h.not_sbdd (sbdd_of_iterate (h.sbdd_of_lt h0 hlt))

/-! ### (a) The forward comparison -/

/-- **Forward comparison** (anton, n-37c8b68f12, first table). For `x ≡ 3 (mod 8)`,
`x ≥ 19`, with all triples `H` or `L` and no `LL`, the site `W_n = T^[3n+1] z` of
`z = (x-15)/4` satisfies `Y_{n+1} = 3 W_n + 16`, or `Y_{n+1} = 3 W_n + 17` right after an `L`. -/
theorem forward_relation {x : ℕ} (hx : x % 8 = 3) (hx19 : 19 ≤ x)
    (htile : ∀ i, tri x i % 8 = 1 ∨ tri x i % 8 = 3)
    (hnoLL : ∀ i, ¬ (tri x i % 8 = 1 ∧ tri x (i + 1) % 8 = 1)) :
    ∀ n, tri x (n + 1) = 3 * shortcutStep^[3 * n + 1] ((x - 15) / 4) + 16 ∨
      (tri x (n + 1) = 3 * shortcutStep^[3 * n + 1] ((x - 15) / 4) + 17 ∧
        tri x n % 8 = 1) := by
  intro n
  induction n with
  | zero =>
    left
    have h8 := (t3_spec x).2.1 hx
    have hz := T_spec ((x - 15) / 4)
    rw [show 3 * 0 + 1 = 1 by rfl, iterate_one]
    have e : tri x 1 = shortcutStep^[3] x := rfl
    omega
  | succ n ih =>
    have eW : shortcutStep^[3 * (n + 1) + 1] ((x - 15) / 4) =
        shortcutStep^[3] (shortcutStep^[3 * n + 1] ((x - 15) / 4)) := by
      rw [← iterate_add_apply]; congr 1; ring
    rw [eW, tri_succ x (n + 1)]
    have hY := t3_spec (tri x (n + 1))
    have hW := t3_spec (shortcutStep^[3 * n + 1] ((x - 15) / 4))
    have ht := htile (n + 1)
    have hll := hnoLL n
    omega

/-- **(a) Forward transfer.** Under the hypotheses of `forward_relation`, the smaller start
`z = (x-15)/4` is positive and below `x`, and a bounded shortcut orbit of `z` forces a
bounded shortcut orbit of `x`. -/
theorem forward_transfer {x : ℕ} (hx : x % 8 = 3) (hx19 : 19 ≤ x)
    (htile : ∀ i, tri x i % 8 = 1 ∨ tri x i % 8 = 3)
    (hnoLL : ∀ i, ¬ (tri x i % 8 = 1 ∧ tri x (i + 1) % 8 = 1)) :
    0 < (x - 15) / 4 ∧ (x - 15) / 4 < x ∧ (SBdd ((x - 15) / 4) → SBdd x) := by
  refine ⟨by omega, by omega, fun ⟨B, hB⟩ => ?_⟩
  apply sbdd_of_iterate (k := 3 * 1)
  refine sbdd_of_tri (M := 3 * B + 17) fun i => ?_
  rw [← tri_add, show 1 + i = i + 1 by ring]
  have := hB (3 * i + 1)
  rcases forward_relation hx hx19 htile hnoLL i with h | ⟨h, -⟩ <;> omega

/-! ### (b) The opposite comparison -/

/-- **Opposite comparison** (anton, n-37c8b68f12, second table). Let `x + 5 = 8^m u` with
`u > 0` and let the `m`-th triple of `x` be `L`. With all triples from the `m`-th on `H` or `L`
and no `HH` from there, the site `W_n = T^[2m+1+3n] z` of `z = 2^(2m+1) u - 1` satisfies
`W_n = 3 Y_{m+n} + 14`, or `W_n = 9 Y_{m+n} + 44` right after an `H`. -/
theorem opposite_relation {x m u : ℕ} (hu : 0 < u) (hx : x + 5 = 8 ^ m * u)
    (hL : tri x m % 8 = 1)
    (htile : ∀ i, m ≤ i → tri x i % 8 = 1 ∨ tri x i % 8 = 3)
    (hnoHH : ∀ i, m ≤ i → ¬ (tri x i % 8 = 3 ∧ tri x (i + 1) % 8 = 3)) :
    ∀ n, shortcutStep^[2 * m + 1 + 3 * n] (2 ^ (2 * m + 1) * u - 1) = 3 * tri x (m + n) + 14 ∨
      (shortcutStep^[2 * m + 1 + 3 * n] (2 ^ (2 * m + 1) * u - 1) = 9 * tri x (m + n) + 44 ∧
        ∃ p, n = p + 1 ∧ tri x (m + p) % 8 = 3) := by
  intro n
  induction n with
  | zero =>
    left
    have hxe : x = 8 ^ m * u - 5 := by omega
    have hV := (x_run m u hu).1
    rw [← hxe] at hV
    have hW := (w_run (2 * m + 1) u hu).1
    have h3 : 3 ^ (2 * m + 1) * u = 3 * (9 ^ m * u) := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [h3] at hW
    have hm0 : m + 0 = m := rfl
    rw [hm0, show 2 * m + 1 + 3 * 0 = 2 * m + 1 by ring, hW]
    unfold tri at hL ⊢
    rw [hV] at hL ⊢
    omega
  | succ n ih =>
    have eW : shortcutStep^[2 * m + 1 + 3 * (n + 1)] (2 ^ (2 * m + 1) * u - 1) =
        shortcutStep^[3] (shortcutStep^[2 * m + 1 + 3 * n] (2 ^ (2 * m + 1) * u - 1)) := by
      rw [← iterate_add_apply]; congr 1; ring
    rw [eW, show m + (n + 1) = m + n + 1 from rfl, tri_succ x (m + n)]
    have hY := t3_spec (tri x (m + n))
    have hW := t3_spec (shortcutStep^[2 * m + 1 + 3 * n] (2 ^ (2 * m + 1) * u - 1))
    have ht := htile (m + n) (by omega)
    rcases ih with h | ⟨h, p, rfl, hp⟩
    · rcases ht with hl | hl
      · left; omega
      · right; exact ⟨by omega, n, rfl, hl⟩
    · have hhh := hnoHH (m + p) (by omega)
      rw [show m + p + 1 = m + (p + 1) by ring] at hhh
      left; omega

/-- **(b) Opposite transfer.** Under the hypotheses of `opposite_relation` with `m ≥ 2`, the
smaller start `z = 2^(2m+1) u - 1` is positive and below `x`, and a bounded shortcut orbit of
`z` forces a bounded shortcut orbit of `x`. -/
theorem opposite_transfer {x m u : ℕ} (hu : 0 < u) (hm : 2 ≤ m) (hx : x + 5 = 8 ^ m * u)
    (hL : tri x m % 8 = 1)
    (htile : ∀ i, m ≤ i → tri x i % 8 = 1 ∨ tri x i % 8 = 3)
    (hnoHH : ∀ i, m ≤ i → ¬ (tri x i % 8 = 3 ∧ tri x (i + 1) % 8 = 3)) :
    0 < 2 ^ (2 * m + 1) * u - 1 ∧ 2 ^ (2 * m + 1) * u - 1 < x ∧
      (SBdd (2 ^ (2 * m + 1) * u - 1) → SBdd x) := by
  have h32 : 32 ≤ 2 ^ (2 * m + 1) := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 32 ≤ 2 ^ (2 * m + 1) * u := le_trans h32 (Nat.le_mul_of_pos_right _ hu)
  have h8 : 2 ^ (2 * m + 1) * 2 ≤ 8 ^ m := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 * (2 ^ (2 * m + 1) * u) ≤ 8 ^ m * u := by
    rw [← mul_assoc, mul_comm 2]; exact Nat.mul_le_mul_right u h8
  refine ⟨by omega, by omega, fun ⟨B, hB⟩ => ?_⟩
  apply sbdd_of_iterate (k := 3 * m)
  refine sbdd_of_tri (M := B) fun n => ?_
  rw [← tri_add]
  have := hB (2 * m + 1 + 3 * n)
  rcases opposite_relation hu hx hL htile hnoHH n with h | ⟨h, -⟩ <;> omega

/-! ### (c) Least unbounded starts -/

theorem allH_form : ∀ m x : ℕ, (∀ i < m, tri x i % 8 = 3) → ∃ u, 0 < u ∧ x + 5 = 8 ^ m * u := by
  intro m
  induction m with
  | zero => intro x _; exact ⟨x + 5, by omega, by simp⟩
  | succ m ih =>
    intro x h
    obtain ⟨u, hu, hy⟩ := ih (shortcutStep^[3] x)
      (fun i hi => by rw [← tri_succ']; exact h (i + 1) (by omega))
    have h0 : x % 8 = 3 := h 0 (by omega)
    have h8 := (t3_spec x).2.1 h0
    obtain ⟨a, ha⟩ : ∃ a, x + 5 = 8 * a := ⟨(x + 5) / 8, by omega⟩
    have h9 : a * 9 = 8 ^ m * u := by omega
    have hd : 8 ^ m ∣ a :=
      (Nat.Coprime.pow_left m (by norm_num : Nat.Coprime 8 9)).dvd_of_dvd_mul_right ⟨u, h9⟩
    obtain ⟨c, hc⟩ := hd
    refine ⟨c, Nat.pos_of_ne_zero ?_, ?_⟩
    · rintro rfl; simp at hc; omega
    · rw [ha, hc, pow_succ]; ring

theorem exists_L {x : ℕ} (htile : ∀ i, tri x i % 8 = 1 ∨ tri x i % 8 = 3) :
    ∃ i, tri x i % 8 = 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨u, hu, hx⟩ := allH_form (x + 5) x fun i _ => by
    rcases htile i with h | h
    · exact absurd h (hne i)
    · exact h
  have h1 : x + 5 < 8 ^ (x + 5) := Nat.lt_pow_self (by norm_num)
  have h2 : 8 ^ (x + 5) ≤ 8 ^ (x + 5) * u := Nat.le_mul_of_pos_right _ hu
  omega

/-- **anton's WideVisit theorem** (n-37c8b68f12). A least positive start `x` with unbounded
`collatzStep` orbit whose shortcut itinerary is tiled by `H = 110` and `L = 101` starts with
`H^m L` for some `m ≥ 3`, and from that first `L` on both `HH` and `LL` occur. -/
theorem wide_visit {x : ℕ} (hx : LeastUnbounded x)
    (htile : ∀ i, tri x i % 8 = 1 ∨ tri x i % 8 = 3) :
    ∃ m, 3 ≤ m ∧ (∀ i < m, tri x i % 8 = 3) ∧ tri x m % 8 = 1 ∧
      (∃ i, m ≤ i ∧ tri x i % 8 = 3 ∧ tri x (i + 1) % 8 = 3) ∧
      (∃ i, m ≤ i ∧ tri x i % 8 = 1 ∧ tri x (i + 1) % 8 = 1) := by
  classical
  have hex := exists_L htile
  have hmex : ∃ m, tri x m % 8 = 1 ∧ ∀ i < m, tri x i % 8 = 3 := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
    have := Nat.find_min hex hi
    rcases htile i with h | h
    · exact absurd h this
    · exact h
  obtain ⟨m, hm, hlt⟩ := hmex
  obtain ⟨u, hu, hxu⟩ := allH_form m x hlt
  have hx0 := hx.1
  -- `m ≥ 3`
  have hm3 : 3 ≤ m := by
    by_contra hcon
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · rw [tri_zero] at hm
      by_cases h1 : x = 1
      · subst h1
        have e : tri 1 1 = shortcutStep^[3] 1 := rfl
        have h8 := (t3_spec 1).1 (by norm_num)
        have := htile 1
        omega
      · have h4 := t2_of_L hm
        exact hx.no_descent (k := 2) (by omega) (by omega)
    · have e1 : tri x 1 = shortcutStep^[3] x := rfl
      have h0 : x % 8 = 3 := by have := hlt 0 (by omega); rwa [tri_zero] at this
      have h8 := (t3_spec x).2.1 h0
      have h4 := t2_of_L hm
      have e : shortcutStep^[5] x = shortcutStep^[2] (tri x 1) := by
        rw [e1, ← iterate_add_apply]
      exact hx.no_descent (k := 5) (by omega) (by omega)
    · have e1 : tri x 1 = shortcutStep^[3] x := rfl
      have e2 : tri x 2 = shortcutStep^[3] (tri x 1) := tri_succ x 1
      have h0 : x % 8 = 3 := by have := hlt 0 (by omega); rwa [tri_zero] at this
      have h1 : tri x 1 % 8 = 3 := hlt 1 (by omega)
      have h8 := (t3_spec x).2.1 h0
      have h8' := (t3_spec (tri x 1)).2.1 h1
      have h4 := t2_of_L hm
      have e : shortcutStep^[8] x = shortcutStep^[2] (tri x 2) := by
        rw [e2, e1, ← iterate_add_apply, ← iterate_add_apply]
      exact hx.no_descent (k := 8) (by omega) (by omega)
  refine ⟨m, hm3, hlt, hm, ?_, ?_⟩
  · -- `HH` from the first `L`: the opposite comparison
    by_contra hcon
    push Not at hcon
    obtain ⟨hz0, hzx, hzb⟩ := opposite_transfer hu (by omega) hxu hm
      (fun i _ => htile i) (fun i hi h => hcon i hi h.1 h.2)
    exact hx.not_sbdd (hzb (hx.sbdd_of_lt hz0 hzx))
  · -- `LL` from the first `L`: the forward comparison
    by_contra hcon
    push Not at hcon
    have h0 : x % 8 = 3 := by have := hlt 0 (by omega); rwa [tri_zero] at this
    have h512 : 8 ^ 3 ≤ 8 ^ m := Nat.pow_le_pow_right (by norm_num) hm3
    have hle : 8 ^ m ≤ 8 ^ m * u := Nat.le_mul_of_pos_right _ hu
    have hnoLL : ∀ i, ¬ (tri x i % 8 = 1 ∧ tri x (i + 1) % 8 = 1) := by
      intro i ⟨h1, h2⟩
      by_cases hi : m ≤ i
      · exact hcon i hi h1 h2
      · have := hlt i (by omega); omega
    obtain ⟨hz0, hzx, hzb⟩ := forward_transfer h0 (by norm_num at h512; omega) htile hnoLL
    exact hx.not_sbdd (hzb (hx.sbdd_of_lt hz0 hzx))

/-- Corollary (c): a start tiled by `H`, `L` without `LL` is not a least unbounded start. -/
theorem not_least_of_noLL {x : ℕ} (htile : ∀ i, tri x i % 8 = 1 ∨ tri x i % 8 = 3)
    (hnoLL : ∀ i, ¬ (tri x i % 8 = 1 ∧ tri x (i + 1) % 8 = 1)) : ¬ LeastUnbounded x := by
  intro hx
  obtain ⟨m, -, -, -, -, i, -, h1, h2⟩ := wide_visit hx htile
  exact hnoLL i ⟨h1, h2⟩

/-- Corollary (c): a start tiled by `H`, `L` without `HH` from its first `L` on is not a
least unbounded start. -/
theorem not_least_of_noHH {x : ℕ} (htile : ∀ i, tri x i % 8 = 1 ∨ tri x i % 8 = 3)
    (hnoHH : ∀ j i, tri x j % 8 = 1 → j ≤ i → ¬ (tri x i % 8 = 3 ∧ tri x (i + 1) % 8 = 3)) :
    ¬ LeastUnbounded x := by
  intro hx
  obtain ⟨m, -, -, hm, ⟨i, hi, h1, h2⟩, -⟩ := wide_visit hx htile
  exact hnoHH m i hm hi ⟨h1, h2⟩

end CollatzConjecture.WideVisitTransfer
