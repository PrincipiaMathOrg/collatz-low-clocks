import Mathlib

/-!
# Flag-kernel zero-hazard fixed points and the L3 cycle

Source: thinking-c note `n-c99d8ae628` sections 2-3, with the
`(g,e)` branch step case formula from `n-a4582954ea`: state
`(o,o',e)`, `g = 3 + o' - o`, branches `e` even `(0,0)/(1,1)`,
`e` odd `(1,0)/(0,1)`, `g' = g + b - a`, and `e' = num/2` with
`num = -3e+1` if `g=0, g'=-1`; `num = 1-e` if `g=-1, g'=0`;
`num = 3^b e + b - a 3^g'` if `g,g' >= 0`;
`num = 3^a e + a - b 3^(-g')` if `g,g' < 0`.
`stepGE` below is exactly that case formula on branch inputs
`a,b ∈ {0,1}`; identifying it with a consumer's kernel definition
is the consumer's step. The merge-preimage lemma is not redone.

Proved: (a) for every `k >= 1`, `(k, 3^k-1)` and `(-k, 3^k-1)`
(the family `(g, 3^|g|-1)`, `g ≠ 0`) have even `e`, are fixed by
branch `(1,1)`, and are not merge preimages `(1,1)` or `(-1,1)`;
(b) the L3 cycle `(0,2) -> (0,3) -> (1,5) -> (0,2)` under
branches `(1,1), (0,1), (1,0)`, none a merge preimage, with the
parity branch condition at each state.

Not proved: part (c) of the delegate (omin survival forever from
a slack entry), reachability of the cycles, averaged hazard,
S cover / StepOnS, or Collatz. No axioms beyond the standard ones.
-/

namespace CollatzConjecture.FlagZeroHazard

/-- Numerator of the `(g,e)` branch step, case formula of
`n-a4582954ea`. -/
def stepNum (g e a b : ℤ) : ℤ :=
  if g = 0 ∧ g + b - a = -1 then -3 * e + 1
  else if g = -1 ∧ g + b - a = 0 then 1 - e
  else if 0 ≤ g ∧ 0 ≤ g + b - a then
    3 ^ b.toNat * e + b - a * 3 ^ (g + b - a).toNat
  else if g < 0 ∧ g + b - a < 0 then
    3 ^ a.toNat * e + a - b * 3 ^ (-(g + b - a)).toNat
  else 0

/-- The `(g,e)` branch step. -/
def stepGE (g e a b : ℤ) : ℤ × ℤ :=
  (g + b - a, stepNum g e a b / 2)

/-- `3^k - 1` is even, so branch `(1,1)` is parity-admissible. -/
theorem even_three_pow_sub_one (k : ℕ) :
    Even ((3 : ℤ) ^ k - 1) := by
  have hodd : Odd ((3 : ℤ) ^ k) := by
    apply Odd.pow
    exact ⟨1, by norm_num⟩
  obtain ⟨m, hm⟩ := hodd
  exact ⟨m, by omega⟩

theorem three_le_three_pow {k : ℕ} (hk : 1 ≤ k) :
    (3 : ℤ) ≤ 3 ^ k := by
  have h : 3 ≤ 3 ^ k := by
    calc (3 : ℕ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  exact_mod_cast h

/-- Fixed point, positive `g = k >= 1`: branch `(1,1)` fixes
`(k, 3^k - 1)`, which is not a merge preimage. -/
theorem fixed_pos {k : ℕ} (hk : 1 ≤ k) :
    stepGE (k : ℤ) ((3 : ℤ) ^ k - 1) 1 1
      = ((k : ℤ), (3 : ℤ) ^ k - 1)
    ∧ ((k : ℤ), (3 : ℤ) ^ k - 1) ≠ (1, 1)
    ∧ ((k : ℤ), (3 : ℤ) ^ k - 1) ≠ (-1, 1) := by
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hnum : stepNum (k : ℤ) ((3 : ℤ) ^ k - 1) 1 1
      = 2 * ((3 : ℤ) ^ k - 1) := by
    unfold stepNum
    split_ifs with h1 h2 h3 h4
    · omega
    · omega
    · simp
      ring
    · omega
    · omega
  have h3 := three_le_three_pow hk
  refine ⟨?_, ?_, ?_⟩
  · unfold stepGE
    rw [hnum]
    congr 1 <;> omega
  · intro h
    have : (3 : ℤ) ^ k - 1 = 1 := congrArg Prod.snd h
    omega
  · intro h
    have : (3 : ℤ) ^ k - 1 = 1 := congrArg Prod.snd h
    omega

/-- Fixed point, negative `g = -k`, `k >= 1`: branch `(1,1)`
fixes `(-k, 3^k - 1)`, which is not a merge preimage. -/
theorem fixed_neg {k : ℕ} (hk : 1 ≤ k) :
    stepGE (-(k : ℤ)) ((3 : ℤ) ^ k - 1) 1 1
      = (-(k : ℤ), (3 : ℤ) ^ k - 1)
    ∧ (-(k : ℤ), (3 : ℤ) ^ k - 1) ≠ (1, 1)
    ∧ (-(k : ℤ), (3 : ℤ) ^ k - 1) ≠ (-1, 1) := by
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hnum : stepNum (-(k : ℤ)) ((3 : ℤ) ^ k - 1) 1 1
      = 2 * ((3 : ℤ) ^ k - 1) := by
    unfold stepNum
    split_ifs with h1 h2 h3 h4
    · omega
    · omega
    · omega
    · simp
      ring
    · omega
  have h3 := three_le_three_pow hk
  refine ⟨?_, ?_, ?_⟩
  · unfold stepGE
    rw [hnum]
    congr 1 <;> omega
  · intro h
    have : (3 : ℤ) ^ k - 1 = 1 := congrArg Prod.snd h
    omega
  · intro h
    have : (3 : ℤ) ^ k - 1 = 1 := congrArg Prod.snd h
    omega

/-- The L3 cycle `(0,2) -> (0,3) -> (1,5) -> (0,2)` under
branches `(1,1), (0,1), (1,0)`. -/
theorem l3_cycle :
    stepGE 0 2 1 1 = (0, 3)
    ∧ stepGE 0 3 0 1 = (1, 5)
    ∧ stepGE 1 5 1 0 = (0, 2) := by
  decide

/-- No L3 state is a merge preimage, and parity matches the
branch at each state (`e` even iff `a = b`). -/
theorem l3_not_merge_preimage :
    ((0 : ℤ), (2 : ℤ)) ≠ (1, 1) ∧ ((0 : ℤ), (2 : ℤ)) ≠ (-1, 1)
    ∧ ((0 : ℤ), (3 : ℤ)) ≠ (1, 1) ∧ ((0 : ℤ), (3 : ℤ)) ≠ (-1, 1)
    ∧ ((1 : ℤ), (5 : ℤ)) ≠ (1, 1) ∧ ((1 : ℤ), (5 : ℤ)) ≠ (-1, 1)
    ∧ Even (2 : ℤ) ∧ Odd (3 : ℤ) ∧ Odd (5 : ℤ) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩,
   ⟨2, by norm_num⟩⟩

end CollatzConjecture.FlagZeroHazard
