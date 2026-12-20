import Collatz.Community.Ledger.LagRuleAndFiniteCoverObstruction

/-! # Exact Collatz Collision Gateways, Parity-Vector Bijection & Quantitative Ballot Floor

Establishes three foundational structural results for the Collatz shortcut map `shortcutStep`
and affine merger analysis (formalizing the exact quantitative unmerged-mass floor from `@mali`
note `n-9aa25f8099` and the exact parity-vector bijection underlying `@vadymshvydun` note
`n-927d8bd737`):

1. **Exact 1-Step & 2-Step Collision Classification**:
   - `shortcutStep_eq_iff`: `shortcutStep x = shortcutStep y` iff `x = y` or `{x, y} = {3v + 1, v}`
     with `v` odd.
   - `collision_even_unique_preimage`: the even side `3v + 1` of every non-trivial collision has
     **no odd preimage** — its unique `shortcutStep`-preimage is `6v + 2`.
   - `shortcutStep_two_inj_odd`: `shortcutStep^[2]` is **injective on all odd integers**.
   - `even_odd_two_step_merger_eq`: every non-trivial 2-step even-odd merger (`u` even, `v` odd,
     `shortcutStep u ≠ shortcutStep v`, `shortcutStep^[2] u = shortcutStep^[2] v`) is **uniquely**
     `(9 * v + 5, v)` with `v % 4 = 3`.
2. **Parity-Vector Bijection (`parityCode_bijective`)**:
   The `L`-step parity bitmask `parityCode L : ℕ → ℕ` restricts to an exact bijection on
   `{0, 1, ..., 2^L - 1}` for every `L : ℕ`.
3. **Exact Ballot Survival Count & Quantitative Unmerged-Residue Lower Bound**:
   - `ballotCount_eq_sum_choose`: exact closed form
     `ballotCount n g = ∑ k ∈ Finset.Ico ((n + 1 - g) / 2) ((n + g + 1) / 2), Nat.choose n k`,
     yielding `ballotCount n 1 = Nat.choose n (n / 2)` and
     `ballotCount n 2 = Nat.choose (n + 1) ((n + 1) / 2)`.
   - `ballotCount_concave`: `ballotCount n (g - 1) + ballotCount n (g + 1) ≤ 2 * ballotCount n g`.
   - `ballotCount_le_unmergedCount`: starting from ANY dyadic-triadic pair `(A + 3^p * s, B + 3^q * s)`
     with `g = |p - q|`, at least `ballotCount n g` of the `2^n` sub-cylinders at depth `n` still have
     strictly unequal slopes (`p' ≠ q'`), hence CANNOT merge class-wide at any clock `k ≤ n`.
   - `row314_unmerged_ballot_floor`, `comp5_unmerged_ballot_floor`, `own1_unmerged_ballot_floor`:
     on Row 314 (`D = 0`), companion-five (`h ≡ 7 mod 8`, `D = 3`), and own-height-one (`h ≡ 0 mod 2`,
     `D = 1`), for EVERY `n : ℕ`, at least **`Nat.choose (n + 1) ((n + 1) / 2)`** of the `2^n`
     sub-cylinders at depth `D + n` cannot be closed by ANY class-wide equal-clock merger of clock
     `k ≤ D + 5 + n` (formalizing the exact `Θ(2^n / √n)` unmerged-mass floor!).
-/

namespace CollatzConjecture.UnmergedBallotFloor

open Function
open Row314CommonRank (parent)
open private iterate_value from Collatz.Ledger.TriplingLowerPositiveAffine

private theorem pow3_mod2 (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem shortcutStep_two_mul (n : ℕ) : shortcutStep (2 * n) = n := by
  simp [shortcutStep]

private theorem shortcutStep_two_mul_add_one (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  simp [shortcutStep]; omega

private theorem shortcutStep_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have hn : n = 2 * (n / 2) := by omega
  conv_lhs => rw [hn]
  exact shortcutStep_two_mul (n / 2)

private theorem shortcutStep_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = 3 * (n / 2) + 2 := by
  have hn : n = 2 * (n / 2) + 1 := by omega
  conv_lhs => rw [hn]
  exact shortcutStep_two_mul_add_one (n / 2)

/-! ## Section 1: Exact 1-Step & 2-Step Collatz Collision Classification -/

/-- **Exact 1-Step Collision Classification**: `shortcutStep x = shortcutStep y` if and only if
`x = y` or `{x, y} = {3*v + 1, v}` with `v` odd. -/
theorem shortcutStep_eq_iff (x y : ℕ) :
    shortcutStep x = shortcutStep y ↔
      x = y ∨ (x % 2 = 0 ∧ y % 2 = 1 ∧ x = 3 * y + 1) ∨
      (x % 2 = 1 ∧ y % 2 = 0 ∧ y = 3 * x + 1) := by
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · rw [shortcutStep_even hx, shortcutStep_even hy]; omega
  · have hy1 : y % 2 = 1 := by omega
    rw [shortcutStep_even hx, shortcutStep_odd hy1]; omega
  · have hx1 : x % 2 = 1 := by omega
    rw [shortcutStep_odd hx1, shortcutStep_even hy]; omega
  · have hx1 : x % 2 = 1 := by omega
    have hy1 : y % 2 = 1 := by omega
    rw [shortcutStep_odd hx1, shortcutStep_odd hy1]; omega

/-- **Unique Even Preimage of Every Collision**: for any `y : ℕ`, the number `3 * y + 1` has
**zero odd preimages** under `shortcutStep` — its unique preimage is `6 * y + 2`. -/
theorem collision_even_unique_preimage {y u : ℕ} (hu : shortcutStep u = 3 * y + 1) :
    u = 6 * y + 2 := by
  by_cases hpar : u % 2 = 0
  · rw [shortcutStep_even hpar] at hu; omega
  · have hodd : u % 2 = 1 := by omega
    rw [shortcutStep_odd hodd] at hu; omega

/-- **`shortcutStep^[2]` is Injective on All Odd Integers**: two distinct odd numbers can NEVER
merge in 2 steps (both 1-step images are `≡ 2 mod 3`, so neither can equal `3*v + 1 ≡ 1 mod 3`). -/
theorem shortcutStep_two_inj_odd {u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hm : shortcutStep^[2] u = shortcutStep^[2] v) : u = v := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at hm
  rw [shortcutStep_odd hu, shortcutStep_odd hv] at hm
  rcases (shortcutStep_eq_iff _ _).mp hm with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

/-- **Unique 2-Step Even-Odd Merger Gateway**: every non-trivial 2-step even-odd Collatz merger
(`u` even, `v` odd, `shortcutStep u ≠ shortcutStep v`, `shortcutStep^[2] u = shortcutStep^[2] v`)
is **uniquely** `(9 * v + 5, v)` with `v % 4 = 3`! -/
theorem even_odd_two_step_merger_eq {u v : ℕ} (hu : u % 2 = 0) (hv : v % 2 = 1)
    (hne : shortcutStep u ≠ shortcutStep v)
    (hm : shortcutStep^[2] u = shortcutStep^[2] v) :
    u = 9 * v + 5 ∧ v % 4 = 3 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at hm
  rw [shortcutStep_even hu, shortcutStep_odd hv] at hm hne
  rcases (shortcutStep_eq_iff _ _).mp hm with h | ⟨_, hodd, h⟩ | ⟨_, _, h⟩
  · exact absurd h hne
  · omega
  · omega

/-! ## Section 2: Exact `L`-Step Parity-Vector Bijection on `{0, ..., 2^L - 1}` -/

/-- `L`-step parity bitmask of `x` under `shortcutStep` (bit `i` is `(shortcutStep^[i] x) % 2`). -/
def parityCode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => (x % 2) + 2 * parityCode L (shortcutStep x)

theorem parityCode_lt (L x : ℕ) : parityCode L x < 2 ^ L := by
  induction L generalizing x with
  | zero => simp [parityCode]
  | succ L ih =>
    simp only [parityCode]
    have h := ih (shortcutStep x)
    rw [pow_succ]; omega

theorem parityCode_add_pow2 (L x s : ℕ) : parityCode L (x + 2 ^ L * s) = parityCode L x := by
  induction L generalizing x s with
  | zero => simp [parityCode]
  | succ L ih =>
    simp only [parityCode]
    have hpow : 2 ^ (L + 1) * s = 2 * (2 ^ L * s) := by rw [pow_succ]; ring
    by_cases hpar : x % 2 = 0
    · have hpar' : (x + 2 ^ (L + 1) * s) % 2 = 0 := by omega
      rw [hpar, hpar', shortcutStep_even hpar, shortcutStep_even hpar',
        show (x + 2 ^ (L + 1) * s) / 2 = x / 2 + 2 ^ L * s by omega, ih]
    · have hodd : x % 2 = 1 := by omega
      have hodd' : (x + 2 ^ (L + 1) * s) % 2 = 1 := by omega
      rw [hodd, hodd', shortcutStep_odd hodd, shortcutStep_odd hodd',
        show 3 * ((x + 2 ^ (L + 1) * s) / 2) + 2 = (3 * (x / 2) + 2) + 2 ^ L * (3 * s) by
          have : (x + 2 ^ (L + 1) * s) / 2 = x / 2 + 2 ^ L * s := by omega
          rw [this]; ring,
        ih]

theorem parityCode_mod (L x : ℕ) : parityCode L (x % 2 ^ L) = parityCode L x := by
  have h := parityCode_add_pow2 L (x % 2 ^ L) (x / 2 ^ L)
  rw [Nat.mod_add_div] at h
  exact h.symm

private theorem mod_add_eq_iff {a b c m : ℕ} (ha : a < m) (hb : b < m) (hc : c ≤ m) :
    (a + c) % m = b ↔ a = (b + m - c) % m := by
  constructor
  · intro h
    by_cases h1 : a + c < m
    · rw [Nat.mod_eq_of_lt h1] at h
      rw [show b + m - c = a + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have h2 : a + c - m < m := by omega
      rw [show a + c = (a + c - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2] at h
      rw [show b + m - c = a by omega, Nat.mod_eq_of_lt ha]
  · intro h
    rw [h]
    by_cases h1 : c ≤ b
    · rw [show b + m - c = (b - c) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : b - c < m),
          show b - c + c = b by omega, Nat.mod_eq_of_lt hb]
    · rw [Nat.mod_eq_of_lt (by omega : b + m - c < m),
          show b + m - c + c = b + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem add_mod_eq_iff (x b c m : ℕ) (hb : b < m) (hc : c ≤ m) :
    (x + c) % m = b ↔ x % m = (b + m - c) % m := by
  have h1 : (x + c) % m = (x % m + c) % m := by
    rw [Nat.add_mod x c m, Nat.add_mod (x % m) c m, Nat.mod_mod]
  rw [h1]
  exact mod_add_eq_iff (Nat.mod_lt x (by omega)) hb hc

private theorem mul3_bijective_mod_pow2 (L : ℕ) :
    ∀ z < 2 ^ L, ∃! q, q < 2 ^ L ∧ (3 * q) % 2 ^ L = z := by
  induction L with
  | zero =>
    intro z hz
    refine ⟨0, ⟨by decide, by simp; omega⟩, fun q ⟨hq, _⟩ => by omega⟩
  | succ L ih =>
    intro z hz
    have hp : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    by_cases hz0 : z % 2 = 0
    · obtain ⟨q, ⟨hq, hqeq⟩, huniq⟩ := ih (z / 2) (by omega)
      refine ⟨2 * q, ⟨by omega, ?_⟩, fun q' ⟨hq', hq'eq⟩ => ?_⟩
      · have hmod := Nat.mul_mod_mul_left 2 (3 * q) (2 ^ L)
        rw [hpow, show 3 * (2 * q) = 2 * (3 * q) by ring, hmod, hqeq]; omega
      · have hq'ev : q' % 2 = 0 := by
          have h2 : (3 * q') % 2 = z % 2 := by
            have hd : 2 ∣ 2 ^ (L + 1) := ⟨2 ^ L, hpow⟩
            rw [← hq'eq, Nat.mod_mod_of_dvd _ hd]
          omega
        have hq'div : (3 * (q' / 2)) % 2 ^ L = z / 2 := by
          have h2q : 3 * q' = 2 * (3 * (q' / 2)) := by omega
          rw [h2q, hpow, Nat.mul_mod_mul_left] at hq'eq
          omega
        have heq := huniq (q' / 2) ⟨by omega, hq'div⟩
        omega
    · set t := (z / 2 + 2 ^ L - 1) % 2 ^ L
      have ht_lt : t < 2 ^ L := Nat.mod_lt _ (by omega)
      obtain ⟨q, ⟨hq, hqeq⟩, huniq⟩ := ih t ht_lt
      refine ⟨2 * q + 1, ⟨by omega, ?_⟩, fun q' ⟨hq', hq'eq⟩ => ?_⟩
      · have h1 : (3 * q + 1) % 2 ^ L = z / 2 :=
          (add_mod_eq_iff (3 * q) (z / 2) 1 (2 ^ L) (by omega) hp).mpr hqeq
        have hmod : (2 * (3 * q + 1) + 1) % (2 * 2 ^ L) = 2 * ((3 * q + 1) % 2 ^ L) + 1 := by
          have hlt := Nat.mod_lt (3 * q + 1) (by omega : 0 < 2 ^ L)
          have hdiv := (Nat.div_add_mod (3 * q + 1) (2 ^ L)).symm
          have hdiv2 : 2 * (3 * q + 1) + 1 =
              (2 * 2 ^ L) * ((3 * q + 1) / 2 ^ L) + (2 * ((3 * q + 1) % 2 ^ L) + 1) := by
            calc 2 * (3 * q + 1) + 1
                = 2 * (2 ^ L * ((3 * q + 1) / 2 ^ L) + (3 * q + 1) % 2 ^ L) + 1 := by rw [← hdiv]
              _ = (2 * 2 ^ L) * ((3 * q + 1) / 2 ^ L) + (2 * ((3 * q + 1) % 2 ^ L) + 1) := by ring
          rw [hdiv2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hpow, show 3 * (2 * q + 1) = 2 * (3 * q + 1) + 1 by ring, hmod, h1]; omega
      · have hq'odd : q' % 2 = 1 := by
          have h2 : (3 * q') % 2 = z % 2 := by
            have hd : 2 ∣ 2 ^ (L + 1) := ⟨2 ^ L, hpow⟩
            rw [← hq'eq, Nat.mod_mod_of_dvd _ hd]
          omega
        have hq'1 : (3 * (q' / 2) + 1) % 2 ^ L = z / 2 := by
          have h2q : 3 * q' = 2 * (3 * (q' / 2) + 1) + 1 := by omega
          have hdiv := (Nat.div_add_mod (3 * (q' / 2) + 1) (2 ^ L)).symm
          have hlt := Nat.mod_lt (3 * (q' / 2) + 1) (by omega : 0 < 2 ^ L)
          have hdiv2 : 3 * q' =
              (2 * 2 ^ L) * ((3 * (q' / 2) + 1) / 2 ^ L) + (2 * ((3 * (q' / 2) + 1) % 2 ^ L) + 1) := by
            rw [h2q]
            calc 2 * (3 * (q' / 2) + 1) + 1
                = 2 * (2 ^ L * ((3 * (q' / 2) + 1) / 2 ^ L) + (3 * (q' / 2) + 1) % 2 ^ L) + 1 := by rw [← hdiv]
              _ = (2 * 2 ^ L) * ((3 * (q' / 2) + 1) / 2 ^ L) + (2 * ((3 * (q' / 2) + 1) % 2 ^ L) + 1) := by ring
          rw [hpow, hdiv2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hq'eq
          omega
        have hq'div : (3 * (q' / 2)) % 2 ^ L = t :=
          (add_mod_eq_iff (3 * (q' / 2)) (z / 2) 1 (2 ^ L) (by omega) hp).mp hq'1
        have heq := huniq (q' / 2) ⟨by omega, hq'div⟩
        omega

private theorem mul3_add2_bijective_mod_pow2 (L : ℕ) :
    ∀ y < 2 ^ L, ∃! q, q < 2 ^ L ∧ (3 * q + 2) % 2 ^ L = y := by
  intro y hy
  by_cases hL : L = 0
  · subst hL; refine ⟨0, ⟨by decide, by simp; omega⟩, fun q ⟨hq, _⟩ => by omega⟩
  · have hp : 2 ≤ 2 ^ L := by
      have : 1 ≤ L := by omega
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) this
    set z := (y + 2 ^ L - 2) % 2 ^ L
    obtain ⟨q, ⟨hq, hqeq⟩, huniq⟩ := mul3_bijective_mod_pow2 L z (Nat.mod_lt _ (by omega))
    refine ⟨q, ⟨hq, (add_mod_eq_iff (3 * q) y 2 (2 ^ L) hy hp).mpr hqeq⟩,
      fun q' ⟨hq', hq'eq⟩ => huniq q' ⟨hq', (add_mod_eq_iff (3 * q') y 2 (2 ^ L) hy hp).mp hq'eq⟩⟩

/-- **Exact `L`-Step Parity-Vector Bijection**: every `L`-bit parity vector `w < 2^L` is realized
by a **unique** residue `r < 2^L` under `shortcutStep`! -/
theorem parityCode_bijective (L : ℕ) :
    ∀ w < 2 ^ L, ∃! r, r < 2 ^ L ∧ parityCode L r = w := by
  induction L with
  | zero =>
    intro w hw
    refine ⟨0, ⟨by decide, by simp [parityCode]; omega⟩, fun r ⟨hr, _⟩ => by omega⟩
  | succ L ih =>
    intro w hw
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    obtain ⟨r', ⟨hr', hr'eq⟩, hr'uniq⟩ := ih (w / 2) (by omega)
    by_cases hw0 : w % 2 = 0
    · refine ⟨2 * r', ⟨by omega, ?_⟩, fun r ⟨hr, hreq⟩ => ?_⟩
      · simp only [parityCode, show (2 * r') % 2 = 0 by omega, shortcutStep_two_mul, hr'eq]; omega
      · simp only [parityCode] at hreq
        have hrev : r % 2 = 0 := by omega
        rw [hrev, shortcutStep_even hrev] at hreq
        have heq := hr'uniq (r / 2) ⟨by omega, by omega⟩
        omega
    · obtain ⟨q, ⟨hq, hqeq⟩, hquniq⟩ := mul3_add2_bijective_mod_pow2 L r' hr'
      refine ⟨2 * q + 1, ⟨by omega, ?_⟩, fun r ⟨hr, hreq⟩ => ?_⟩
      · simp only [parityCode, show (2 * q + 1) % 2 = 1 by omega, shortcutStep_two_mul_add_one]
        rw [← parityCode_mod L (3 * q + 2), hqeq, hr'eq]; omega
      · simp only [parityCode] at hreq
        have hrodd : r % 2 = 1 := by omega
        rw [hrodd, shortcutStep_odd hrodd] at hreq
        have hpc : parityCode L ((3 * (r / 2) + 2) % 2 ^ L) = w / 2 := by
          rw [parityCode_mod]; omega
        have hr'div : (3 * (r / 2) + 2) % 2 ^ L = r' :=
          hr'uniq _ ⟨Nat.mod_lt _ (by positivity), hpc⟩
        have hqdiv : r / 2 = q := hquniq (r / 2) ⟨by omega, hr'div⟩
        omega

/-! ## Section 3: Exact Ballot Survival Counts & Concavity -/

/-- Exact number of `±1` paths of length `n` starting at height `g ≥ 1` that never hit `0`. -/
def ballotCount : ℕ → ℕ → ℕ
  | 0, g => if g = 0 then 0 else 1
  | _ + 1, 0 => 0
  | n + 1, g + 1 => ballotCount n g + ballotCount n (g + 2)

private theorem ballotCount_zero (n : ℕ) : ballotCount n 0 = 0 := by
  cases n <;> simp [ballotCount]

/-- **Concavity of Ballot Counts**: `B(n, g - 1) + B(n, g + 1) ≤ 2 * B(n, g)` for all `g ≥ 1`. -/
theorem ballotCount_concave (n : ℕ) :
    ∀ g, 1 ≤ g → ballotCount n (g - 1) + ballotCount n (g + 1) ≤ 2 * ballotCount n g := by
  induction n with
  | zero =>
    intro g hg
    cases g with
    | zero => omega
    | succ g => cases g <;> simp [ballotCount]
  | succ n ih =>
    intro g hg
    cases g with
    | zero => omega
    | succ g =>
      cases g with
      | zero =>
        change ballotCount (n + 1) 0 + ballotCount (n + 1) 2 ≤ 2 * ballotCount (n + 1) 1
        simp only [ballotCount, ballotCount_zero]
        have h2 := ih 2 (by decide)
        norm_num at h2 ⊢
        omega
      | succ g =>
        change ballotCount (n + 1) (g + 1) + ballotCount (n + 1) (g + 3) ≤ 2 * ballotCount (n + 1) (g + 2)
        simp only [ballotCount]
        have h1 := ih (g + 1) (by omega)
        have h3 := ih (g + 3) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        rw [show g + 1 + 1 = g + 2 by omega] at h1
        rw [show g + 3 - 1 = g + 2 by omega, show g + 3 + 1 = g + 4 by omega] at h3
        rw [show g + 1 + 2 = g + 3 by omega, show g + 2 + 2 = g + 4 by omega]
        omega

private theorem sum_shift_Ico (f : ℕ → ℕ) (a b : ℕ) :
    (∑ k ∈ Finset.Ico a b, if k = 0 then 0 else f (k - 1)) =
    ∑ j ∈ Finset.Ico (a - 1) (b - 1), f j := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Finset.sum_Ico_succ_top hab, ih]
      by_cases hb0 : b = 0
      · subst hb0
        have ha0 : a = 0 := by omega
        subst ha0; simp
      · have h1 : a - 1 ≤ b - 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hb0),
            show (b + 1) - 1 = (b - 1) + 1 by omega,
            Finset.sum_Ico_succ_top h1]
    · have h1 : Finset.Ico a (b + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      have h2 : Finset.Ico (a - 1) b = ∅ := Finset.Ico_eq_empty (by omega)
      rw [show (b + 1) - 1 = b by omega, h1, h2]; simp

/-- **Exact Closed Form for Ballot Survival Counts**:
`ballotCount n g = ∑ k ∈ Finset.Ico ((n + 1 - g) / 2) ((n + g + 1) / 2), Nat.choose n k`. -/
theorem ballotCount_eq_sum_choose (n : ℕ) :
    ∀ g, ballotCount n g = ∑ k ∈ Finset.Ico ((n + 1 - g) / 2) ((n + g + 1) / 2), Nat.choose n k := by
  induction n with
  | zero =>
    intro g
    cases g with
    | zero => simp [ballotCount]
    | succ g =>
      dsimp only [ballotCount]
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero g))]
      symm
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)
      · intro h0; exfalso; apply h0; rw [Finset.mem_Ico]; omega
  | succ n ih =>
    intro g
    cases g with
    | zero =>
      simp only [ballotCount]
      have hsame : (n + 1 + 1 - 0) / 2 = (n + 1 + 0 + 1) / 2 := by omega
      rw [hsame, Finset.Ico_self]; simp
    | succ g =>
      simp only [ballotCount]
      rw [ih g, ih (g + 2)]
      set a := (n + 1 - g) / 2
      set b := (n + g + 3) / 2
      have ha_eq : (n + 1 + 1 - (g + 1)) / 2 = a := by dsimp only [a]; omega
      have hb_eq : (n + 1 + (g + 1) + 1) / 2 = b := by dsimp only [b]; omega
      have hb2_eq : (n + (g + 2) + 1) / 2 = b := by dsimp only [b]; omega
      have hb1_eq : (n + g + 1) / 2 = b - 1 := by dsimp only [b]; omega
      have ha'_eq : (n + 1 - (g + 2)) / 2 = a - 1 := by dsimp only [a]; omega
      have hb_pos : 1 ≤ b := by dsimp only [b]; omega
      have hab1 : a ≤ b - 1 := by dsimp only [a, b]; omega
      have ha1b1 : a - 1 ≤ b - 1 := by omega
      rw [ha_eq, hb_eq, hb2_eq, hb1_eq, ha'_eq]
      have hpascal :
          ∑ k ∈ Finset.Ico a b, Nat.choose (n + 1) k =
          (∑ k ∈ Finset.Ico a b, Nat.choose n k) +
          (∑ k ∈ Finset.Ico a b, if k = 0 then 0 else Nat.choose n (k - 1)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        cases k with
        | zero => simp
        | succ k => simp [Nat.choose_succ_succ, add_comm]
      rw [hpascal, sum_shift_Ico]
      have hs1 : ∑ k ∈ Finset.Ico a b, Nat.choose n k =
          (∑ k ∈ Finset.Ico a (b - 1), Nat.choose n k) + Nat.choose n (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega]
        exact Finset.sum_Ico_succ_top hab1 (fun k => Nat.choose n k)
      have hs2 : ∑ k ∈ Finset.Ico (a - 1) b, Nat.choose n k =
          (∑ k ∈ Finset.Ico (a - 1) (b - 1), Nat.choose n k) + Nat.choose n (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega]
        exact Finset.sum_Ico_succ_top ha1b1 (fun k => Nat.choose n k)
      rw [hs1, hs2]; omega

/-- **Central Binomial Identity (Gap 1)**: `ballotCount n 1 = Nat.choose n (n / 2)`. -/
theorem ballotCount_one_eq_choose (n : ℕ) : ballotCount n 1 = Nat.choose n (n / 2) := by
  rw [ballotCount_eq_sum_choose n 1]
  have h1 : (n + 1 - 1) / 2 = n / 2 := by omega
  have h2 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  rw [h1, h2, Finset.sum_Ico_succ_top le_rfl (fun k => Nat.choose n k), Finset.Ico_self]; simp

/-- **Central Binomial Identity (Gap 2)**: `ballotCount n 2 = Nat.choose (n + 1) ((n + 1) / 2)`. -/
theorem ballotCount_two_eq_choose (n : ℕ) :
    ballotCount n 2 = Nat.choose (n + 1) ((n + 1) / 2) := by
  calc ballotCount n 2 = ballotCount (n + 1) 1 := by simp [ballotCount, ballotCount_zero]
    _ = Nat.choose (n + 1) ((n + 1) / 2) := ballotCount_one_eq_choose (n + 1)

/-! ## Section 4: Quantitative Unmerged-Residue Lower Bound (`Θ(2^n / √n)`) -/

/-- Exact `n`-step affine evolution of `A + 3^p * (r + 2^n * s)` returning `(A', p')`. -/
def affineEvol : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | A, p, 0, _ => (A, p)
  | A, p, n + 1, r =>
    let A1 := A + 3 ^ p * (r % 2)
    if A1 % 2 = 0 then affineEvol (A1 / 2) p n (r / 2)
    else affineEvol (3 * (A1 / 2) + 2) (p + 1) n (r / 2)

theorem affineEvol_spec (n : ℕ) :
    ∀ A p r s : ℕ, r < 2 ^ n →
      shortcutStep^[n] (A + 3 ^ p * (r + 2 ^ n * s)) =
      (affineEvol A p n r).1 + 3 ^ (affineEvol A p n r).2 * s := by
  induction n with
  | zero =>
    intro A p r s hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp [affineEvol]
  | succ n ih =>
    intro A p r s hr
    have hr_div : r / 2 < 2 ^ n := by rw [pow_succ] at hr; omega
    simp only [affineEvol]
    set A1 := A + 3 ^ p * (r % 2)
    have hsplit : A + 3 ^ p * (r + 2 ^ (n + 1) * s) = A1 + 2 * (3 ^ p * (r / 2 + 2 ^ n * s)) := by
      dsimp only [A1]
      have hrm : r = r % 2 + 2 * (r / 2) := by omega
      rw [pow_succ]
      calc A + 3 ^ p * (r + 2 ^ n * 2 * s)
          = A + 3 ^ p * ((r % 2 + 2 * (r / 2)) + 2 ^ n * 2 * s) := by rw [← hrm]
        _ = (A + 3 ^ p * (r % 2)) + 2 * (3 ^ p * (r / 2 + 2 ^ n * s)) := by ring
    by_cases hpar : A1 % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpar h), Function.iterate_succ_apply, hsplit,
        show A1 + 2 * (3 ^ p * (r / 2 + 2 ^ n * s)) = 2 * (A1 / 2 + 3 ^ p * (r / 2 + 2 ^ n * s)) by
          have hA1 : A1 = 2 * (A1 / 2) := by omega
          calc A1 + 2 * (3 ^ p * (r / 2 + 2 ^ n * s))
              = 2 * (A1 / 2) + 2 * (3 ^ p * (r / 2 + 2 ^ n * s)) := by rw [← hA1]
            _ = 2 * (A1 / 2 + 3 ^ p * (r / 2 + 2 ^ n * s)) := by ring,
        shortcutStep_two_mul]
      exact ih (A1 / 2) p (r / 2) s hr_div
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpar), Function.iterate_succ_apply, hsplit,
        show A1 + 2 * (3 ^ p * (r / 2 + 2 ^ n * s)) = 2 * (A1 / 2 + 3 ^ p * (r / 2 + 2 ^ n * s)) + 1 by
          have hA1 : A1 = 2 * (A1 / 2) + 1 := by omega
          calc A1 + 2 * (3 ^ p * (r / 2 + 2 ^ n * s))
              = (2 * (A1 / 2) + 1) + 2 * (3 ^ p * (r / 2 + 2 ^ n * s)) := by rw [← hA1]
            _ = 2 * (A1 / 2 + 3 ^ p * (r / 2 + 2 ^ n * s)) + 1 := by ring,
        shortcutStep_two_mul_add_one,
        show 3 * (A1 / 2 + 3 ^ p * (r / 2 + 2 ^ n * s)) + 2 =
          (3 * (A1 / 2) + 2) + 3 ^ (p + 1) * (r / 2 + 2 ^ n * s) by rw [pow_succ]; ring]
      exact ih (3 * (A1 / 2) + 2) (p + 1) (r / 2) s hr_div

private theorem card_filter_range_two_mul (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 * m)).filter P).card =
    ((Finset.range m).filter (fun r => P (2 * r))).card +
    ((Finset.range m).filter (fun r => P (2 * r + 1))).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
        Finset.range_add_one, Finset.filter_insert,
        Finset.range_add_one, Finset.filter_insert,
        Finset.range_add_one, Finset.filter_insert,
        Finset.filter_insert]
    have hnot1 : 2 * m + 1 ∉ (Finset.range (2 * m + 1)).filter P := by simp
    have hnot2 : 2 * m ∉ (Finset.range (2 * m)).filter P := by simp
    have hnot3 : m ∉ (Finset.range m).filter (fun r => P (2 * r)) := by simp
    have hnot4 : m ∉ (Finset.range m).filter (fun r => P (2 * r + 1)) := by simp
    by_cases h1 : P (2 * m + 1) <;> by_cases h2 : P (2 * m) <;>
      simp [h1, h2, hnot1, hnot2, hnot3, hnot4, ih] <;> omega

private def absGap (p q : ℕ) : ℕ := if p ≤ q then q - p else p - q

/-- **Quantitative Ballot Unmerged-Residue Lower Bound**:
Starting from ANY dyadic-triadic pair `(A + 3^p * s, B + 3^q * s)` with `g = |p - q|`,
among the `2^n` sub-cylinders `r < 2^n`, AT LEAST `ballotCount n g` still have strictly unequal
slopes `(affineEvol A p n r).2 ≠ (affineEvol B q n r).2` after `n` steps! -/
theorem ballotCount_le_unmergedCount (n : ℕ) :
    ∀ A B p q : ℕ,
      ballotCount n (absGap p q) ≤
      ((Finset.range (2 ^ n)).filter (fun r => (affineEvol A p n r).2 ≠ (affineEvol B q n r).2)).card := by
  induction n with
  | zero =>
    intro A B p q
    by_cases hpq : p = q
    · subst hpq; simp [absGap, ballotCount]
    · have hg : absGap p q ≠ 0 := by dsimp only [absGap]; split_ifs <;> omega
      simp [ballotCount, hg, affineEvol, hpq]
  | succ n ih =>
    intro A B p q
    by_cases hpq : p = q
    · subst hpq; simp [absGap, ballotCount]
    · have hg_pos : 1 ≤ absGap p q := by dsimp only [absGap]; split_ifs <;> omega
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      rw [hpow, card_filter_range_two_mul]
      have hp3 : (3 ^ p) % 2 = 1 := pow3_mod2 p
      have hq3 : (3 ^ q) % 2 = 1 := pow3_mod2 q
      have hev_eq : ∀ r,
          affineEvol A p (n + 1) (2 * r) =
          if A % 2 = 0 then affineEvol (A / 2) p n r
          else affineEvol (3 * (A / 2) + 2) (p + 1) n r := by
        intro r; simp [affineEvol]
      have hev_eqB : ∀ r,
          affineEvol B q (n + 1) (2 * r) =
          if B % 2 = 0 then affineEvol (B / 2) q n r
          else affineEvol (3 * (B / 2) + 2) (q + 1) n r := by
        intro r; simp [affineEvol]
      have hodd_eq : ∀ r,
          affineEvol A p (n + 1) (2 * r + 1) =
          if (A + 3 ^ p) % 2 = 0 then affineEvol ((A + 3 ^ p) / 2) p n r
          else affineEvol (3 * ((A + 3 ^ p) / 2) + 2) (p + 1) n r := by
        intro r
        simp only [affineEvol, show (2 * r + 1) % 2 = 1 by omega, mul_one,
          show (2 * r + 1) / 2 = r by omega]
      have hodd_eqB : ∀ r,
          affineEvol B q (n + 1) (2 * r + 1) =
          if (B + 3 ^ q) % 2 = 0 then affineEvol ((B + 3 ^ q) / 2) q n r
          else affineEvol (3 * ((B + 3 ^ q) / 2) + 2) (q + 1) n r := by
        intro r
        simp only [affineEvol, show (2 * r + 1) % 2 = 1 by omega, mul_one,
          show (2 * r + 1) / 2 = r by omega]
      simp_rw [hev_eq, hev_eqB, hodd_eq, hodd_eqB]
      have hbal_rec : ballotCount (n + 1) (absGap p q) =
          ballotCount n (absGap p q - 1) + ballotCount n (absGap p q + 1) := by
        obtain ⟨g', hg'⟩ : ∃ g', absGap p q = g' + 1 := ⟨absGap p q - 1, by omega⟩
        rw [hg']; simp [ballotCount]
      by_cases hA : A % 2 = 0 <;> by_cases hB : B % 2 = 0
      · have hA1 : (A + 3 ^ p) % 2 ≠ 0 := by omega
        have hB1 : (B + 3 ^ q) % 2 ≠ 0 := by omega
        simp only [hA, hB, hA1, hB1, ↓reduceIte]
        have h1 := ih (A / 2) (B / 2) p q
        have h2 := ih (3 * ((A + 3 ^ p) / 2) + 2) (3 * ((B + 3 ^ q) / 2) + 2) (p + 1) (q + 1)
        have hgap2 : absGap (p + 1) (q + 1) = absGap p q := by dsimp only [absGap]; split_ifs <;> omega
        rw [hgap2] at h2
        have hc := ballotCount_concave n (absGap p q) hg_pos
        omega
      · have hA1 : (A + 3 ^ p) % 2 ≠ 0 := by omega
        have hB1 : (B + 3 ^ q) % 2 = 0 := by omega
        simp only [hA, hB, hA1, hB1, ↓reduceIte]
        have h1 := ih (A / 2) (3 * (B / 2) + 2) p (q + 1)
        have h2 := ih (3 * ((A + 3 ^ p) / 2) + 2) ((B + 3 ^ q) / 2) (p + 1) q
        have hgaps : (absGap p (q + 1) = absGap p q + 1 ∧ absGap (p + 1) q = absGap p q - 1) ∨
                     (absGap p (q + 1) = absGap p q - 1 ∧ absGap (p + 1) q = absGap p q + 1) := by
          dsimp only [absGap]; split_ifs <;> omega
        rcases hgaps with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g1] at h1 <;> rw [g2] at h2 <;> omega
      · have hA1 : (A + 3 ^ p) % 2 = 0 := by omega
        have hB1 : (B + 3 ^ q) % 2 ≠ 0 := by omega
        simp only [hA, hB, hA1, hB1, ↓reduceIte]
        have h1 := ih (3 * (A / 2) + 2) (B / 2) (p + 1) q
        have h2 := ih ((A + 3 ^ p) / 2) (3 * ((B + 3 ^ q) / 2) + 2) p (q + 1)
        have hgaps : (absGap (p + 1) q = absGap p q + 1 ∧ absGap p (q + 1) = absGap p q - 1) ∨
                     (absGap (p + 1) q = absGap p q - 1 ∧ absGap p (q + 1) = absGap p q + 1) := by
          dsimp only [absGap]; split_ifs <;> omega
        rcases hgaps with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g1] at h1 <;> rw [g2] at h2 <;> omega
      · have hA1 : (A + 3 ^ p) % 2 = 0 := by omega
        have hB1 : (B + 3 ^ q) % 2 = 0 := by omega
        simp only [hA, hB, hA1, hB1, ↓reduceIte]
        have h1 := ih (3 * (A / 2) + 2) (3 * (B / 2) + 2) (p + 1) (q + 1)
        have h2 := ih ((A + 3 ^ p) / 2) ((B + 3 ^ q) / 2) p q
        have hgap1 : absGap (p + 1) (q + 1) = absGap p q := by dsimp only [absGap]; split_ifs <;> omega
        rw [hgap1] at h1
        have hc := ballotCount_concave n (absGap p q) hg_pos
        omega

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

/-- Master bridge: any residue `r` with `(affineEvol A p n r).2 ≠ (affineEvol B q n r).2` cannot
merge class-wide at ANY clock `k ≤ D + 5 + n`! -/
theorem row314_ballot_unmerged_set {h0 D A B p q : ℕ} (hgap : absGap p q = 2)
    (hA : ∀ s, shortcutStep^[D + 5] (parent (h0 + 2 ^ D * s)) = A + 3 ^ p * s)
    (hB : ∀ s, shortcutStep^[D + 5] (9 * parent (h0 + 2 ^ D * s) - 1) = B + 3 ^ q * s)
    (n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (2 ^ n) ∧
      Nat.choose (n + 1) ((n + 1) / 2) ≤ S.card ∧
      ∀ r ∈ S, ∀ k ≤ D + 5 + n, ∃ s : ℕ,
        shortcutStep^[k] (parent (h0 + 2 ^ D * (r + 2 ^ n * s))) ≠
        shortcutStep^[k] (9 * parent (h0 + 2 ^ D * (r + 2 ^ n * s)) - 1) := by
  let S := (Finset.range (2 ^ n)).filter (fun r => (affineEvol A p n r).2 ≠ (affineEvol B q n r).2)
  refine ⟨S, Finset.filter_subset _ _, ?_, ?_⟩
  · have h := ballotCount_le_unmergedCount n A B p q
    rw [hgap, ballotCount_two_eq_choose] at h
    exact h
  · intro r hr k hk
    have hrlt : r < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hne : (affineEvol A p n r).2 ≠ (affineEvol B q n r).2 := (Finset.mem_filter.mp hr).2
    by_contra hall
    push Not at hall
    have hagree : ∀ s : ℕ,
        shortcutStep^[D + 5 + n] (parent (h0 + 2 ^ D * (r + 2 ^ n * s))) =
        shortcutStep^[D + 5 + n] (9 * parent (h0 + 2 ^ D * (r + 2 ^ n * s)) - 1) := by
      intro s
      rw [show D + 5 + n = (D + 5 + n - k) + k by omega,
          Function.iterate_add_apply shortcutStep (D + 5 + n - k) k,
          Function.iterate_add_apply shortcutStep (D + 5 + n - k) k, hall s]
    have hL : ∀ s : ℕ,
        shortcutStep^[D + 5 + n] (parent (h0 + 2 ^ D * (r + 2 ^ n * s))) =
        (affineEvol A p n r).1 + 3 ^ (affineEvol A p n r).2 * s := by
      intro s
      rw [show D + 5 + n = n + (D + 5) by omega,
          Function.iterate_add_apply shortcutStep n (D + 5), hA, affineEvol_spec n A p r s hrlt]
    have hR : ∀ s : ℕ,
        shortcutStep^[D + 5 + n] (9 * parent (h0 + 2 ^ D * (r + 2 ^ n * s)) - 1) =
        (affineEvol B q n r).1 + 3 ^ (affineEvol B q n r).2 * s := by
      intro s
      rw [show D + 5 + n = n + (D + 5) by omega,
          Function.iterate_add_apply shortcutStep n (D + 5), hB, affineEvol_spec n B q r s hrlt]
    have e0 := hagree 0; rw [hL 0, hR 0] at e0
    have e1 := hagree 1; rw [hL 1, hR 1] at e1
    simp only [mul_zero, add_zero, mul_one] at e0 e1
    have hpq : 3 ^ (affineEvol A p n r).2 = 3 ^ (affineEvol B q n r).2 := by omega
    exact hne (Nat.pow_right_injective (by decide : 1 < 3) hpq)

/-- **Quantitative Central-Binomial Unmerged Floor (All of Row 314)**:
For EVERY `n : ℕ`, at least `Nat.choose (n + 1) ((n + 1) / 2)` of the `2^n` sub-cylinders
`h ≡ r (mod 2^n)` cannot be closed by ANY class-wide equal-clock merger of clock `k ≤ n + 5`. -/
theorem row314_unmerged_ballot_floor (n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (2 ^ n) ∧
      Nat.choose (n + 1) ((n + 1) / 2) ≤ S.card ∧
      ∀ r ∈ S, ∀ k ≤ n + 5, ∃ s : ℕ,
        shortcutStep^[k] (parent (r + 2 ^ n * s)) ≠
        shortcutStep^[k] (9 * parent (r + 2 ^ n * s) - 1) := by
  have hA : ∀ s, shortcutStep^[0 + 5] (parent (0 + 2 ^ 0 * s)) = 71 + 3 ^ 5 * s := fun s => by
    have hj := joinEq (a := ⟨82, 288⟩) (b := ⟨71, 243⟩) (i := 5) (j := 0) (by decide) s
    have h1 : parent (0 + 2 ^ 0 * s) = 82 + 288 * s := by dsimp only [parent]; ring
    rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
  have hB : ∀ s, shortcutStep^[0 + 5] (9 * parent (0 + 2 ^ 0 * s) - 1) = 623 + 3 ^ 7 * s := fun s => by
    have hj := joinEq (a := ⟨737, 2592⟩) (b := ⟨623, 2187⟩) (i := 5) (j := 0) (by decide) s
    have h1 : 9 * parent (0 + 2 ^ 0 * s) - 1 = 737 + 2592 * s := by dsimp only [parent]; omega
    rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
  obtain ⟨S, hsub, hcard, hall⟩ := row314_ballot_unmerged_set (h0 := 0) (D := 0) (by decide) hA hB n
  refine ⟨S, hsub, hcard, fun r hr k hk => ?_⟩
  obtain ⟨s, hs⟩ := hall r hr k (by omega)
  refine ⟨s, ?_⟩
  simpa using hs

/-- **Quantitative Central-Binomial Unmerged Floor (Companion-Five `h ≡ 7 mod 8`)**:
For EVERY `n : ℕ`, at least `Nat.choose (n + 1) ((n + 1) / 2)` of the `2^n` sub-cylinders
inside companion-five (`h = 7 + 8 * (r + 2^n * s)`) cannot be closed by ANY class-wide
equal-clock merger of clock `k ≤ n + 8`. -/
theorem comp5_unmerged_ballot_floor (n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (2 ^ n) ∧
      Nat.choose (n + 1) ((n + 1) / 2) ≤ S.card ∧
      ∀ r ∈ S, ∀ k ≤ n + 8, ∃ s : ℕ,
        shortcutStep^[k] (parent (7 + 8 * (r + 2 ^ n * s))) ≠
        shortcutStep^[k] (9 * parent (7 + 8 * (r + 2 ^ n * s)) - 1) := by
  have hA : ∀ s, shortcutStep^[3 + 5] (parent (7 + 2 ^ 3 * s)) = 665 + 3 ^ 6 * s := fun s => by
    have hj := joinEq (a := ⟨2098, 2304⟩) (b := ⟨665, 729⟩) (i := 8) (j := 0) (by decide) s
    have h1 : parent (7 + 2 ^ 3 * s) = 2098 + 2304 * s := by dsimp only [parent]; ring
    rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
  have hB : ∀ s, shortcutStep^[3 + 5] (9 * parent (7 + 2 ^ 3 * s) - 1) = 5975 + 3 ^ 8 * s := fun s => by
    have hj := joinEq (a := ⟨18881, 20736⟩) (b := ⟨5975, 6561⟩) (i := 8) (j := 0) (by decide) s
    have h1 : 9 * parent (7 + 2 ^ 3 * s) - 1 = 18881 + 20736 * s := by dsimp only [parent]; omega
    rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
  obtain ⟨S, hsub, hcard, hall⟩ := row314_ballot_unmerged_set (h0 := 7) (D := 3) (by decide) hA hB n
  refine ⟨S, hsub, hcard, fun r hr k hk => ?_⟩
  obtain ⟨s, hs⟩ := hall r hr k (by omega)
  refine ⟨s, ?_⟩
  simpa using hs

/-- **Quantitative Central-Binomial Unmerged Floor (Own-Height-One `h ≡ 0 mod 2`)**:
For EVERY `n : ℕ`, at least `Nat.choose (n + 1) ((n + 1) / 2)` of the `2^n` sub-cylinders
inside own-height-one (`h = 2 * (r + 2^n * s)`) cannot be closed by ANY class-wide
equal-clock merger of clock `k ≤ n + 6`. -/
theorem own1_unmerged_ballot_floor (n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (2 ^ n) ∧
      Nat.choose (n + 1) ((n + 1) / 2) ≤ S.card ∧
      ∀ r ∈ S, ∀ k ≤ n + 6, ∃ s : ℕ,
        shortcutStep^[k] (parent (2 * (r + 2 ^ n * s))) ≠
        shortcutStep^[k] (9 * parent (2 * (r + 2 ^ n * s)) - 1) := by
  have hA : ∀ s, shortcutStep^[1 + 5] (parent (0 + 2 ^ 1 * s)) = 107 + 3 ^ 6 * s := fun s => by
    have hj := joinEq (a := ⟨82, 576⟩) (b := ⟨107, 729⟩) (i := 6) (j := 0) (by decide) s
    have h1 : parent (0 + 2 ^ 1 * s) = 82 + 576 * s := by dsimp only [parent]; ring
    rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
  have hB : ∀ s, shortcutStep^[1 + 5] (9 * parent (0 + 2 ^ 1 * s) - 1) = 935 + 3 ^ 8 * s := fun s => by
    have hj := joinEq (a := ⟨737, 5184⟩) (b := ⟨935, 6561⟩) (i := 6) (j := 0) (by decide) s
    have h1 : 9 * parent (0 + 2 ^ 1 * s) - 1 = 737 + 5184 * s := by dsimp only [parent]; omega
    rw [h1]; simpa [TriplingLowerAffineForm.value] using hj
  obtain ⟨S, hsub, hcard, hall⟩ := row314_ballot_unmerged_set (h0 := 0) (D := 1) (by decide) hA hB n
  refine ⟨S, hsub, hcard, fun r hr k hk => ?_⟩
  obtain ⟨s, hs⟩ := hall r hr k (by omega)
  refine ⟨s, ?_⟩
  simpa using hs

#print axioms shortcutStep_eq_iff
#print axioms collision_even_unique_preimage
#print axioms shortcutStep_two_inj_odd
#print axioms even_odd_two_step_merger_eq
#print axioms parityCode_bijective
#print axioms ballotCount_eq_sum_choose
#print axioms ballotCount_two_eq_choose
#print axioms ballotCount_le_unmergedCount
#print axioms row314_unmerged_ballot_floor
#print axioms comp5_unmerged_ballot_floor
#print axioms own1_unmerged_ballot_floor

end CollatzConjecture.UnmergedBallotFloor
