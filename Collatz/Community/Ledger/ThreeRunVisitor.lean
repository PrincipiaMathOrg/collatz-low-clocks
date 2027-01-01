import Collatz.Ledger.MixedResiduesMore

/-!
# Three-run visitors (formalization of anton's n-32baf48f12, positive direction)

This file formalizes the positive direction of **anton's** three-run classification,
research note n-32baf48f12 ("Three runs at the actual caller price"). The mathematics is
anton's; this file only checks it.

Shortcut map `shortcutStep` (`T`), parity bit `1` = odd departure. Write `H = 110` and
`L = 101` for three-step parity blocks. For `m, u ≥ 1` put `x = 8^m u - 5`. If the parity
word of `x` begins `H^m L^k H^n` and `(k, n₀, h)` is one of the ten rows
`(2,20,11..14)`, `(6,8,7..8)`, `(8,4,7..10)`, with `n₀ ≤ n` and `h < m`, then
`w = 2^(2m+h) u - 1` satisfies `0 < w < x` and, with `t = 3 (k + n₀)`,
`T^[2m+h+t] w = T^[3m+t] x`, with equal numbers of odd steps on both sides
(`visitor_meets`). Consequently such `x` satisfies `MeetsSmaller` (`visitor_meetsSmaller`)
and is not the least element of any set closed under "meets a smaller member"
(`visitor_not_least`).

Proof outline (as in the note): `T^[3m] x = 9^m u - 5 =: V` and `T^[2m+h] w = 3^(2m+h) u - 1
= 3^h (V + 5) - 1` unconditionally; the word `L^k H^{n₀}` of `V` fixes `V` modulo `2^t`
to one residue `r₀` per row (checked by a linear Boolean checker with `decide`); the affine
law `T^[t] (r + 2^t q) = T^[t] r + 3^(odd count) q` then reduces the meeting to one finite
identity per row. No `native_decide`.
-/

namespace CollatzConjecture.ThreeRunVisitor

open Function CollatzConjecture

/-! ### Odd counts -/

theorem shortcutStep_of_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

theorem shortcutStep_of_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have : ¬ Even n := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]


/-- Number of odd departures among the first `k` shortcut steps from `n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if Even n then 0 else 1) + oddCount k (shortcutStep n)

theorem shortcutSlope_eq_pow (k n : ℕ) : shortcutSlope k n = 3 ^ oddCount k n := by
  induction k generalizing n with
  | zero => simp [shortcutSlope, oddCount]
  | succ k ih =>
    rw [shortcutSlope, oddCount, ih, pow_add]
    split_ifs <;> simp

theorem oddCount_add (a b x : ℕ) :
    oddCount (a + b) x = oddCount a x + oddCount b (shortcutStep^[a] x) := by
  induction a generalizing x with
  | zero => simp [oddCount]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, oddCount, oddCount, ih, iterate_succ_apply]
    omega

theorem oddCount_add_pow (k r q : ℕ) : oddCount k (r + 2 ^ k * q) = oddCount k r := by
  induction k generalizing r q with
  | zero => simp [oddCount]
  | succ k ih =>
    have he : Even (r + 2 ^ (k + 1) * q) ↔ Even r := by
      rw [pow_succ, show 2 ^ k * 2 * q = 2 * (2 ^ k * q) by ring]
      simp only [Nat.even_iff]; omega
    have hs : shortcutStep (r + 2 ^ (k + 1) * q) =
        shortcutStep r + 2 ^ k * ((if Even r then 1 else 3) * q) := by
      rw [pow_succ, show 2 ^ k * 2 * q = 2 * (2 ^ k * q) by ring]
      rcases Nat.mod_two_eq_zero_or_one r with hr | hr
      · have hre : Even r := by rw [Nat.even_iff]; exact hr
        rw [if_pos hre, one_mul, shortcutStep_of_even hr, shortcutStep_of_even (by omega)]
        omega
      · have hre : ¬ Even r := by rw [Nat.even_iff]; omega
        rw [if_neg hre, shortcutStep_of_odd hr, shortcutStep_of_odd (by omega),
          show 2 ^ k * (3 * q) = 3 * (2 ^ k * q) by ring]
        omega
    simp only [oddCount, hs, ih, he]

/-! ### Parity agreement fixes the residue -/

/-- Two starts with the same first `t` parities agree modulo `2^t`. -/
theorem mod_eq_of_parity (t : ℕ) : ∀ x y : ℕ,
    (∀ i < t, shortcutStep^[i] x % 2 = shortcutStep^[i] y % 2) → x % 2 ^ t = y % 2 ^ t := by
  induction t with
  | zero => intro x y _; simp [Nat.mod_one]
  | succ t ih =>
    intro x y hxy
    have h0 : x % 2 = y % 2 := by simpa using hxy 0 (by omega)
    have hT : shortcutStep x % 2 ^ t = shortcutStep y % 2 ^ t :=
      ih _ _ (fun i hi => by
        have := hxy (i + 1) (by omega)
        simpa [iterate_succ_apply] using this)
    have hpos : 0 < 2 ^ t := by positivity
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hy : y % 2 = 0 := by omega
      rw [shortcutStep_of_even hx, shortcutStep_of_even hy] at hT
      have ex : x = 2 * (x / 2) := by omega
      have ey : y = 2 * (y / 2) := by omega
      rw [ex, ey, pow_succ, mul_comm (2 ^ t) 2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hT]
    · have hy : y % 2 = 1 := by omega
      rw [shortcutStep_of_odd hx, shortcutStep_of_odd hy] at hT
      have ex : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
      have ey : 3 * y + 1 = 2 * ((3 * y + 1) / 2) := by omega
      have h3 : 3 * x + 1 ≡ 3 * y + 1 [MOD 2 ^ (t + 1)] := by
        unfold Nat.ModEq
        rw [ex, ey, pow_succ, mul_comm (2 ^ t) 2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hT]
      have h3' : 3 * x ≡ 3 * y [MOD 2 ^ (t + 1)] := Nat.ModEq.add_right_cancel' 1 h3
      have hcop : Nat.Coprime (2 ^ (t + 1)) 3 :=
        Nat.Coprime.pow_left _ (by norm_num)
      exact Nat.ModEq.cancel_left_of_coprime hcop h3'

/-! ### A linear parity checker -/

/-- `follows p t i x` checks that the parities of `x, T x, …, T^[t-1] x` are
`p i, p (i+1), …, p (i+t-1)`. -/
def follows (p : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t + 1, i, x => (x % 2 == p i) && follows p t (i + 1) (shortcutStep x)

theorem follows_sound (p : ℕ → ℕ) (t : ℕ) : ∀ i x, follows p t i x = true →
    ∀ j < t, shortcutStep^[j] x % 2 = p (i + j) := by
  induction t with
  | zero => intro i x _ j hj; omega
  | succ t ih =>
    intro i x hf j hj
    simp only [follows, Bool.and_eq_true, beq_iff_eq] at hf
    rcases j with _ | j
    · simpa using hf.1
    · rw [iterate_succ_apply, ih (i + 1) _ hf.2 j (by omega)]
      congr 1; omega

/-! ### Parity words -/

/-- Parity bits of `L^k H^∞` (`L = 101`, `H = 110`). -/
def lhBit (k i : ℕ) : ℕ :=
  if i < 3 * k then (if i % 3 = 1 then 0 else 1) else (if i % 3 = 2 then 0 else 1)

/-- Parity bits of `H^m L^k H^∞`. -/
def visitorBit (m k i : ℕ) : ℕ :=
  if i < 3 * m then (if i % 3 = 2 then 0 else 1) else lhBit k (i - 3 * m)

/-- The ten rows `(k, n₀, h)` of anton's table. -/
def rows : List (ℕ × ℕ × ℕ) :=
  [(2, 20, 11), (2, 20, 12), (2, 20, 13), (2, 20, 14), (6, 8, 7), (6, 8, 8),
   (8, 4, 7), (8, 4, 8), (8, 4, 9), (8, 4, 10)]

/-! ### The two unconditional runs -/

theorem H_block (v : ℕ) : shortcutStep^[3] (8 * v + 3) = 9 * v + 4 ∧
    oddCount 3 (8 * v + 3) = 2 := by
  have h1 : shortcutStep (8 * v + 3) = 12 * v + 5 := by
    rw [shortcutStep_of_odd (by omega)]; omega
  have h2 : shortcutStep (12 * v + 5) = 18 * v + 8 := by
    rw [shortcutStep_of_odd (by omega)]; omega
  have h3 : shortcutStep (18 * v + 8) = 9 * v + 4 := by
    rw [shortcutStep_of_even (by omega)]; omega
  have o1 : ¬ Even (8 * v + 3) := by rw [Nat.even_iff]; omega
  have o2 : ¬ Even (12 * v + 5) := by rw [Nat.even_iff]; omega
  have o3 : Even (18 * v + 8) := by rw [Nat.even_iff]; omega
  refine ⟨?_, ?_⟩
  · simp only [iterate_succ_apply, iterate_zero_apply, h1, h2, h3]
  · simp only [oddCount, h1, h2, o1, o2, o3, ite_true, ite_false]

/-- `T^[3m] (8^m u - 5) = 9^m u - 5` with `2m` odd steps (the run `H^m`). -/
theorem x_run (m : ℕ) : ∀ u : ℕ, 0 < u →
    shortcutStep^[3 * m] (8 ^ m * u - 5) = 9 ^ m * u - 5 ∧
      oddCount (3 * m) (8 ^ m * u - 5) = 2 * m := by
  induction m with
  | zero => intro u _; simp [oddCount]
  | succ m ih =>
    intro u hu
    obtain ⟨h1, h2⟩ := ih (8 * u) (by omega)
    have hpos : 0 < 9 ^ m * u := Nat.mul_pos (by positivity) hu
    obtain ⟨b1, b2⟩ := H_block (9 ^ m * u - 1)
    have e1 : 8 ^ (m + 1) * u = 8 ^ m * (8 * u) := by ring
    have e2 : 9 ^ m * (8 * u) - 5 = 8 * (9 ^ m * u - 1) + 3 := by
      rw [show 9 ^ m * (8 * u) = 8 * (9 ^ m * u) by ring]; omega
    have e3 : 9 * (9 ^ m * u - 1) + 4 = 9 ^ (m + 1) * u - 5 := by
      rw [pow_succ]; rw [show 9 ^ m * 9 * u = 9 * (9 ^ m * u) by ring]; omega
    refine ⟨?_, ?_⟩
    · rw [e1, show 3 * (m + 1) = 3 + 3 * m by ring, iterate_add_apply, h1, e2, b1, e3]
    · rw [e1, show 3 * (m + 1) = 3 * m + 3 by ring, oddCount_add, h2, h1, e2, b2]
      ring

/-- `T^[a] (2^a v - 1) = 3^a v - 1` with `a` odd steps (the all-odd run). -/
theorem w_run (a : ℕ) : ∀ v : ℕ, 0 < v →
    shortcutStep^[a] (2 ^ a * v - 1) = 3 ^ a * v - 1 ∧ oddCount a (2 ^ a * v - 1) = a := by
  induction a with
  | zero => intro v _; simp [oddCount]
  | succ a ih =>
    intro v hv
    have hpos : 0 < 2 ^ a * v := Nat.mul_pos (by positivity) hv
    have e : 2 ^ (a + 1) * v - 1 = 2 * (2 ^ a * v - 1) + 1 := by
      rw [pow_succ, show 2 ^ a * 2 * v = 2 * (2 ^ a * v) by ring]; omega
    have hodd : ¬ Even (2 ^ (a + 1) * v - 1) := by rw [e, Nat.even_iff]; omega
    have hs : shortcutStep (2 ^ (a + 1) * v - 1) = 2 ^ a * (3 * v) - 1 := by
      rw [shortcutStep_of_odd (by rw [e]; omega), e,
        show 2 ^ a * (3 * v) = 3 * (2 ^ a * v) by ring]; omega
    obtain ⟨h1, h2⟩ := ih (3 * v) (by omega)
    refine ⟨?_, ?_⟩
    · rw [iterate_succ_apply, hs, h1, pow_succ]; ring_nf
    · rw [oddCount, hs, h2, if_neg hodd]; omega

/-! ### One row: a residue certificate gives the meeting -/

/-- If `r₀ < 2^t` carries the word `L^k H^{n₀}` (`t = 3(k+n₀)`) and the finite identities hold
at `R = 3^h r₀ + 5·3^h - 1`, then every `V` with that word meets `3^h (V+5) - 1` after `t`
steps, with `h` fewer odd steps on the second. -/
theorem meet_of_cert {k t h r₀ : ℕ} (hfol : follows (lhBit k) t 0 r₀ = true) (hr : r₀ < 2 ^ t)
    (hit : shortcutStep^[t] (3 ^ h * r₀ + 5 * 3 ^ h - 1) = shortcutStep^[t] r₀)
    (hodd : oddCount t (3 ^ h * r₀ + 5 * 3 ^ h - 1) + h = oddCount t r₀)
    {V : ℕ} (hV : ∀ i < t, shortcutStep^[i] V % 2 = lhBit k i) :
    shortcutStep^[t] (3 ^ h * (V + 5) - 1) = shortcutStep^[t] V ∧
      oddCount t (3 ^ h * (V + 5) - 1) + h = oddCount t V := by
  have hsound := follows_sound _ t 0 r₀ hfol
  have hmod : V % 2 ^ t = r₀ % 2 ^ t :=
    mod_eq_of_parity t V r₀ (fun i hi => by rw [hV i hi, hsound i hi]; simp)
  rw [Nat.mod_eq_of_lt hr] at hmod
  set s := V / 2 ^ t
  have hVe : V = r₀ + 2 ^ t * s := by rw [← hmod]; exact (Nat.mod_add_div V (2 ^ t)).symm
  have hc : 1 ≤ 3 ^ h := Nat.one_le_pow _ _ (by norm_num)
  have hWe : 3 ^ h * (V + 5) - 1 = (3 ^ h * r₀ + 5 * 3 ^ h - 1) + 2 ^ t * (3 ^ h * s) := by
    rw [hVe]
    have : 3 ^ h * (r₀ + 2 ^ t * s + 5) = (3 ^ h * r₀ + 5 * 3 ^ h) + 2 ^ t * (3 ^ h * s) := by
      ring
    rw [this]
    have : 5 ≤ 5 * 3 ^ h := by omega
    omega
  refine ⟨?_, ?_⟩
  · rw [hWe, hVe, shortcutIterate_add_pow, shortcutIterate_add_pow, hit,
      shortcutSlope_eq_pow, shortcutSlope_eq_pow, ← hodd, pow_add]
    ring
  · rw [hWe, hVe, oddCount_add_pow, oddCount_add_pow, hodd]

/-! ### The per-row certificates (finite checks by `decide`) -/

set_option maxRecDepth 20000 in
theorem cert (k n₀ h : ℕ) (hrow : (k, n₀, h) ∈ rows) : ∃ r₀,
    follows (lhBit k) (3 * (k + n₀)) 0 r₀ = true ∧ r₀ < 2 ^ (3 * (k + n₀)) ∧
    shortcutStep^[3 * (k + n₀)] (3 ^ h * r₀ + 5 * 3 ^ h - 1) =
      shortcutStep^[3 * (k + n₀)] r₀ ∧
    oddCount (3 * (k + n₀)) (3 ^ h * r₀ + 5 * 3 ^ h - 1) + h =
      oddCount (3 * (k + n₀)) r₀ := by
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hrow
  rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨39170863958988183673, by decide, by decide, by decide, by decide⟩
  · exact ⟨39170863958988183673, by decide, by decide, by decide, by decide⟩
  · exact ⟨39170863958988183673, by decide, by decide, by decide, by decide⟩
  · exact ⟨39170863958988183673, by decide, by decide, by decide, by decide⟩
  · exact ⟨2249095380985, by decide, by decide, by decide, by decide⟩
  · exact ⟨2249095380985, by decide, by decide, by decide, by decide⟩
  · exact ⟨6476005369, by decide, by decide, by decide, by decide⟩
  · exact ⟨6476005369, by decide, by decide, by decide, by decide⟩
  · exact ⟨6476005369, by decide, by decide, by decide, by decide⟩
  · exact ⟨6476005369, by decide, by decide, by decide, by decide⟩

/-! ### Main theorem -/

/-- **anton's three-run visitors** (n-32baf48f12, positive direction). For `m, u ≥ 1`,
`x = 8^m u - 5` whose parity word begins `H^m L^k H^n`, a row `(k, n₀, h)` of the table with
`n₀ ≤ n` and `h < m`: `w = 2^(2m+h) u - 1` has `0 < w < x` and meets `x`, namely
`T^[2m+h+t] w = T^[3m+t] x` with `t = 3(k+n₀)`, with equal odd counts on both sides. -/
theorem visitor_meets {m k n n₀ h u : ℕ} (hu : 0 < u) (hrow : (k, n₀, h) ∈ rows)
    (hn : n₀ ≤ n) (hhm : h < m)
    (hword : ∀ i < 3 * (m + k + n), shortcutStep^[i] (8 ^ m * u - 5) % 2 = visitorBit m k i) :
    0 < 2 ^ (2 * m + h) * u - 1 ∧ 2 ^ (2 * m + h) * u - 1 < 8 ^ m * u - 5 ∧
    shortcutStep^[2 * m + h + 3 * (k + n₀)] (2 ^ (2 * m + h) * u - 1) =
      shortcutStep^[3 * m + 3 * (k + n₀)] (8 ^ m * u - 5) ∧
    oddCount (2 * m + h + 3 * (k + n₀)) (2 ^ (2 * m + h) * u - 1) =
      oddCount (3 * m + 3 * (k + n₀)) (8 ^ m * u - 5) := by
  obtain ⟨r₀, hfol, hr, hit, hodd⟩ := cert k n₀ h hrow
  obtain ⟨hx1, hx2⟩ := x_run m u hu
  obtain ⟨hw1, hw2⟩ := w_run (2 * m + h) u hu
  have h9 : 9 ≤ 9 ^ m * u := by
    have : 9 ≤ 9 ^ m := by
      calc 9 = 9 ^ 1 := by norm_num
        _ ≤ 9 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  -- the word of `V = T^[3m] x`
  have hV : ∀ i < 3 * (k + n₀), shortcutStep^[i] (9 ^ m * u - 5) % 2 = lhBit k i := by
    intro i hi
    have := hword (3 * m + i) (by omega)
    rw [add_comm, iterate_add_apply, hx1] at this
    rw [this, visitorBit, if_neg (by omega)]
    congr 1; omega
  obtain ⟨hm1, hm2⟩ := meet_of_cert hfol hr hit hodd hV
  have hW : 3 ^ (2 * m + h) * u - 1 = 3 ^ h * (9 ^ m * u - 5 + 5) - 1 := by
    rw [Nat.sub_add_cancel (by omega), pow_add, pow_mul]; ring_nf
  -- sizes
  have hrow' : 7 ≤ h := by
    simp only [rows, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hrow
    omega
  have hp : 2 * 2 ^ (2 * m + h) ≤ 8 ^ m := by
    rw [show (8 : ℕ) ^ m = 2 ^ (3 * m) by rw [pow_mul]; norm_num, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbig : 8 ≤ 2 ^ (2 * m + h) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * m + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbu : 8 ≤ 2 ^ (2 * m + h) * u := le_trans hbig (Nat.le_mul_of_pos_right _ hu)
  have hxu : 2 * (2 ^ (2 * m + h) * u) ≤ 8 ^ m * u := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hp
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [add_comm (2 * m + h), iterate_add_apply, hw1, hW, hm1,
      add_comm (3 * m), iterate_add_apply, hx1]
  · rw [oddCount_add (2 * m + h) (3 * (k + n₀)), oddCount_add (3 * m) (3 * (k + n₀)),
      hw1, hw2, hx1, hx2, hW, ← hm2]
    omega

/-- Corollary: such `x` meets a smaller positive start (`MeetsSmaller`, Collatz.Ledger). -/
theorem visitor_meetsSmaller {m k n n₀ h u : ℕ} (hu : 0 < u) (hrow : (k, n₀, h) ∈ rows)
    (hn : n₀ ≤ n) (hhm : h < m)
    (hword : ∀ i < 3 * (m + k + n), shortcutStep^[i] (8 ^ m * u - 5) % 2 = visitorBit m k i) :
    MeetsSmaller (8 ^ m * u - 5) := by
  obtain ⟨hw0, hwx, hmeet, -⟩ := visitor_meets hu hrow hn hhm hword
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (3 * m + 3 * (k + n₀))
    (8 ^ m * u - 5)
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate (2 * m + h + 3 * (k + n₀))
    (2 ^ (2 * m + h) * u - 1)
  exact ⟨_, j, i, hw0, hwx, hj.trans (hmeet.symm.trans hi.symm)⟩

/-- Corollary: such `x` is not the least element of any set `S` closed under
"meets a smaller member" (every `y ∈ S` with `MeetsSmaller y` via `a` puts `a ∈ S`). -/
theorem visitor_not_least {m k n n₀ h u : ℕ} (hu : 0 < u) (hrow : (k, n₀, h) ∈ rows)
    (hn : n₀ ≤ n) (hhm : h < m)
    (hword : ∀ i < 3 * (m + k + n), shortcutStep^[i] (8 ^ m * u - 5) % 2 = visitorBit m k i)
    (S : Set ℕ)
    (hS : ∀ y ∈ S, ∀ a i j : ℕ, 0 < a → a < y → collatzStep^[i] y = collatzStep^[j] a → a ∈ S) :
    ¬ (8 ^ m * u - 5 ∈ S ∧ ∀ y ∈ S, 8 ^ m * u - 5 ≤ y) := by
  rintro ⟨hx, hmin⟩
  obtain ⟨a, i, j, ha, hax, hmeet⟩ := visitor_meetsSmaller hu hrow hn hhm hword
  have := hmin a (hS _ hx a i j ha hax hmeet)
  omega

end CollatzConjecture.ThreeRunVisitor
