import Mathlib

namespace PairChainMergeAffine

/-- The shortcut Collatz map on naturals. -/
def T (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

/-- The shortcut Collatz map on integers (exact division under parity). -/
def Tz (n : ℤ) : ℤ := if Even n then n / 2 else (3 * n + 1) / 2

/-- Number of odd positions in a parity sequence (`true` = odd step). -/
def oddCount : List Bool → ℕ
  | [] => 0
  | false :: bs => oddCount bs
  | true :: bs => oddCount bs + 1

/-- Affine constant `C` for a parity sequence: if the odd positions are
`i₁ < … < iₖ` (0-indexed) then `C = Σⱼ 3^(k-j) * 2^(iⱼ)`.
The recursion is that formula read from the head: an even head doubles all
later positions; an odd head contributes `3^(k-1)` and doubles the rest. -/
def constC : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * constC bs
  | true :: bs => 3 ^ oddCount bs + 2 * constC bs

/-- `n` realizes the parity sequence `bs` under `T`. -/
def Realizes : List Bool → ℕ → Prop
  | [], _ => True
  | false :: bs, n => Even n ∧ Realizes bs (n / 2)
  | true :: bs, n => Odd n ∧ Realizes bs ((3 * n + 1) / 2)

theorem T_of_even {n : ℕ} (h : Even n) : T n = n / 2 := by
  simp [T, h]

theorem T_of_odd {n : ℕ} (h : Odd n) : T n = (3 * n + 1) / 2 := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr h
  simp [T, hne]

/-- (1) Affine form, multiplied through by `2^L`:
`2^L * T^L(n) = 3^k * n + C` for a realized parity sequence of length `L`
with `k` odd positions. -/
theorem affine_form : ∀ (bs : List Bool) (n : ℕ), Realizes bs n →
    2 ^ bs.length * T^[bs.length] n = 3 ^ oddCount bs * n + constC bs := by
  intro bs
  induction bs with
  | nil =>
      intro n _
      simp [oddCount, constC]
  | cons b bs ih =>
      intro n hn
      cases b with
      | false =>
          obtain ⟨heven, hrest⟩ := hn
          obtain ⟨m, hm⟩ := heven
          have heven' : Even n := ⟨m, hm⟩
          have hT : T n = m := by
            rw [T_of_even heven']
            omega
          have hrest' : Realizes bs m := by
            have hdiv : n / 2 = m := by omega
            rwa [hdiv] at hrest
          have hstep : T^[(false :: bs).length] n = T^[bs.length] m := by
            simp only [List.length_cons, Function.iterate_succ_apply, hT]
          have hih := ih m hrest'
          rw [hstep]
          simp only [List.length_cons, oddCount, constC]
          rw [pow_succ]
          linear_combination 2 * hih - 3 ^ oddCount bs * hm
      | true =>
          obtain ⟨hodd, hrest⟩ := hn
          obtain ⟨m, hm⟩ := hodd
          have hodd' : Odd n := ⟨m, hm⟩
          have hT : T n = 3 * m + 2 := by
            rw [T_of_odd hodd', hm]
            omega
          have hrest' : Realizes bs (3 * m + 2) := by
            have : (3 * n + 1) / 2 = 3 * m + 2 := by rw [hm]; omega
            rwa [this] at hrest
          have hstep : T^[(true :: bs).length] n = T^[bs.length] (3 * m + 2) := by
            simp only [List.length_cons, Function.iterate_succ_apply, hT]
          have hih := ih (3 * m + 2) hrest'
          rw [hstep]
          simp only [List.length_cons, oddCount, constC]
          rw [pow_succ, pow_succ]
          have h2 : 2 * (2 ^ bs.length * T^[bs.length] (3 * m + 2))
              = 2 * (3 ^ oddCount bs * (3 * m + 2) + constC bs) := by rw [hih]
          rw [hm]
          nlinarith [h2]

/-- (1) Affine form as a rational identity:
`T^L(n) = (3^k * n + C) / 2^L`. -/
theorem affine_form_rat (bs : List Bool) (n : ℕ) (hn : Realizes bs n) :
    (T^[bs.length] n : ℚ)
      = (3 ^ oddCount bs * n + constC bs : ℕ) / 2 ^ bs.length := by
  have h := affine_form bs n hn
  have hpos : (0 : ℚ) < 2 ^ bs.length := by positivity
  rw [eq_div_iff (ne_of_gt hpos)]
  have hcast : ((2 ^ bs.length * T^[bs.length] n : ℕ) : ℚ)
      = ((3 ^ oddCount bs * n + constC bs : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hcast ⊢
  linear_combination hcast

/-- (2) Merge criterion. The pair `(3^d * v - 1, v - 1)` merges at clock `L`
(the two length-`L` realized parity sequences `a` (large lineage, `oa` odd
steps) and `b` (small lineage, `oa + d` odd steps)) iff the affine constants
satisfy `C_b = C_a + 3^oa * (3^d - 1)`, i.e. `C_b - C_a = 3^oa * (3^d - 1)`
over the integers. -/
theorem merge_iff (a b : List Bool) (d oa v : ℕ) (hv : 1 ≤ v)
    (hlen : a.length = b.length)
    (hoa : oddCount a = oa) (hob : oddCount b = oa + d)
    (ha : Realizes a (3 ^ d * v - 1)) (hb : Realizes b (v - 1)) :
    T^[a.length] (3 ^ d * v - 1) = T^[b.length] (v - 1) ↔
      constC b = constC a + 3 ^ oa * (3 ^ d - 1) := by
  rw [← hlen]
  have hA := affine_form a (3 ^ d * v - 1) ha
  have hB := affine_form b (v - 1) hb
  rw [hoa] at hA
  rw [hob, ← hlen] at hB
  -- Cast both affine identities to ℤ, where the subtractions are honest.
  have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
  have hpow : (1 : ℤ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have hA' : (2 : ℤ) ^ a.length * T^[a.length] (3 ^ d * v - 1)
      = 3 ^ oa * ((3 : ℤ) ^ d * v - 1) + constC a := by
    have hge : 1 ≤ 3 ^ d * v := Nat.one_le_iff_ne_zero.mpr (by positivity)
    zify [hge] at hA
    push_cast at hA ⊢
    linear_combination hA
  have hB' : (2 : ℤ) ^ a.length * T^[a.length] (v - 1)
      = 3 ^ (oa + d) * ((v : ℤ) - 1) + constC b := by
    zify [hv] at hB
    push_cast at hB ⊢
    linear_combination hB
  have hsplit : (3 : ℤ) ^ (oa + d) = 3 ^ oa * 3 ^ d := pow_add 3 oa d
  rw [hsplit] at hB'
  have hD : (2 : ℤ) ^ a.length ≠ 0 := by positivity
  constructor
  · intro hmerge
    have hXY : (T^[a.length] (3 ^ d * v - 1) : ℤ)
        = (T^[a.length] (v - 1) : ℤ) := by exact_mod_cast hmerge
    have hgoal : (constC b : ℤ) = constC a + 3 ^ oa * ((3 : ℤ) ^ d - 1) := by
      linear_combination -hB' + hA' - (2 : ℤ) ^ a.length * hXY
    have hnat : constC b = constC a + 3 ^ oa * (3 ^ d - 1) := by
      have hge : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
      have hcast : ((constC b : ℕ) : ℤ)
          = ((constC a + 3 ^ oa * (3 ^ d - 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hge]
        push_cast
        linarith [hgoal]
      exact_mod_cast hcast
    exact hnat
  · intro hconst
    have hgoal : (constC b : ℤ) = constC a + 3 ^ oa * ((3 : ℤ) ^ d - 1) := by
      have hge : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
      have hcast : ((constC b : ℕ) : ℤ)
          = ((constC a + 3 ^ oa * (3 ^ d - 1) : ℕ) : ℤ) := by exact_mod_cast hconst
      push_cast [Nat.cast_sub hge] at hcast
      push_cast at hcast ⊢
      linarith [hcast]
    have hXY : (2 : ℤ) ^ a.length * T^[a.length] (3 ^ d * v - 1)
        = (2 : ℤ) ^ a.length * T^[a.length] (v - 1) := by
      linear_combination hA' - hB' - hgoal
    have hcast : (T^[a.length] (3 ^ d * v - 1) : ℤ)
        = (T^[a.length] (v - 1) : ℤ) := mul_left_cancel₀ hD hXY
    exact_mod_cast hcast

/-- Integer shortcut value at an even input `2k`. -/
theorem Tz_two_mul (k : ℤ) : Tz (2 * k) = k := by
  have heven : Even (2 * k) := ⟨k, by ring⟩
  simp [Tz, heven]

/-- Integer shortcut value at an odd input `2k+1`. -/
theorem Tz_two_mul_add_one (k : ℤ) : Tz (2 * k + 1) = 3 * k + 2 := by
  have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
  have hne : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr hodd
  have hval : Tz (2 * k + 1) = (3 * (2 * k + 1) + 1) / 2 := by
    simp [Tz, hne]
  rw [hval]
  omega

/-- (3a) Pair-chain step, `y` even, `b` even (so `x` even):
state `(h, b) ↦ (h, b/2)`. -/
theorem step_even_even {h : ℕ} {x y b : ℤ} (hx : x = 3 ^ h * y + b)
    (hy : Even y) (hb : Even b) :
    Tz x = 3 ^ h * Tz y + b / 2 := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨c, hc⟩ := hb
  have hx' : x = 2 * (3 ^ h * m + c) := by rw [hx, hm, hc]; ring
  have hy' : y = 2 * m := by rw [hm]; ring
  rw [hx', Tz_two_mul, hy', Tz_two_mul]
  have : b / 2 = c := by rw [hc]; omega
  rw [this]

/-- (3b) Pair-chain step, `y` odd, `b` even (so `x` odd):
state `(h, b) ↦ (h, (3b + 1 - 3^h)/2)`. -/
theorem step_odd_even {h : ℕ} {x y b : ℤ} (hx : x = 3 ^ h * y + b)
    (hy : Odd y) (hb : Even b) :
    Tz x = 3 ^ h * Tz y + (3 * b + 1 - 3 ^ h) / 2 := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨c, hc⟩ := hb
  obtain ⟨r, hr⟩ : Odd ((3 : ℤ) ^ h) := by
    exact Odd.pow (by norm_num : Odd (3 : ℤ))
  have hx' : x = 2 * (3 ^ h * m + r + c) + 1 := by
    rw [hx, hm, hc, hr]; ring
  have hy' : y = 2 * m + 1 := hm
  rw [hx', Tz_two_mul_add_one, hy', Tz_two_mul_add_one]
  have hdiv : (3 * b + 1 - 3 ^ h) / 2 = 3 * c - r := by
    rw [hc, hr]; omega
  rw [hdiv, hr]; ring

/-- (3c) Pair-chain step, `y` even, `b` odd (so `x` odd):
state `(h, b) ↦ (h+1, (3b+1)/2)`. -/
theorem step_even_odd {h : ℕ} {x y b : ℤ} (hx : x = 3 ^ h * y + b)
    (hy : Even y) (hb : Odd b) :
    Tz x = 3 ^ (h + 1) * Tz y + (3 * b + 1) / 2 := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨c, hc⟩ := hb
  have hx' : x = 2 * (3 ^ h * m + c) + 1 := by
    rw [hx, hm, hc]; ring
  have hy' : y = 2 * m := by rw [hm]; ring
  rw [hx', Tz_two_mul_add_one, hy', Tz_two_mul]
  have hdiv : (3 * b + 1) / 2 = 3 * c + 2 := by rw [hc]; omega
  rw [hdiv, pow_succ]; ring

/-- (3d) Pair-chain step, `y` odd, `b` odd (so `x` even), `h ≥ 1`:
state `(h, b) ↦ (h-1, (b - 3^(h-1))/2)`. -/
theorem step_odd_odd_pos {h : ℕ} (hh : 1 ≤ h) {x y b : ℤ}
    (hx : x = 3 ^ h * y + b) (hy : Odd y) (hb : Odd b) :
    Tz x = 3 ^ (h - 1) * Tz y + (b - 3 ^ (h - 1)) / 2 := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨c, hc⟩ := hb
  obtain ⟨r, hr⟩ : Odd ((3 : ℤ) ^ (h - 1)) :=
    Odd.pow (by norm_num : Odd (3 : ℤ))
  have hpow : (3 : ℤ) ^ h = 3 * 3 ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh]
    rw [pow_succ]
    ring
  have hx' : x = 2 * (3 * 3 ^ (h - 1) * m + 3 * r + c + 2) := by
    rw [hx, hm, hc, hpow, hr]; ring
  have hy' : y = 2 * m + 1 := hm
  rw [hx', Tz_two_mul, hy', Tz_two_mul_add_one]
  have hdiv : (b - 3 ^ (h - 1)) / 2 = c - r := by
    rw [hc, hr]; omega
  rw [hdiv, hr]; ring

/-- (3e) Pair-chain step, `y` odd, `b` odd, `h = 0`: the `h-1` formula is
unavailable and the lineage roles swap. With `x = y + b`, the swapped pair
satisfies `Tz y = 3 * Tz x + (1 - 3b)/2`, i.e. state `(1, (1-3b)/2)` for
`(Tz y, Tz x)`. This is the reconstruction subtlety of n-b4cb80a17e: after a
swap the coin path is not the parity sequence of the original small lineage. -/
theorem step_odd_odd_zero {x y b : ℤ} (hx : x = y + b)
    (hy : Odd y) (hb : Odd b) :
    Tz y = 3 * Tz x + (1 - 3 * b) / 2 := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨c, hc⟩ := hb
  have hx' : x = 2 * (m + c + 1) := by rw [hx, hm, hc]; ring
  have hy' : y = 2 * m + 1 := hm
  rw [hx', Tz_two_mul, hy', Tz_two_mul_add_one]
  have hdiv : (1 - 3 * b) / 2 = -3 * c - 1 := by rw [hc]; omega
  rw [hdiv]; ring

end PairChainMergeAffine
