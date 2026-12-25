import Mathlib

/-! The signed peel of n-2f5ca7cbc7 and the 172 chain of n-63a978770c.
The finite search for the input at level four is a separate hypothesis.
Levels are numbered from the bottom, with the last odd coefficient at zero. -/

namespace CollatzConjecture.PeelShift172

/-- Remove the full power of two. We use the total convention oddPart 0 = 0. -/
def oddPart (n : ℕ) : ℕ := n / 2^(n.factorization 2)

/-- Signed odd part, including the negative coefficients near the bottom. -/
def strip (z : ℤ) : ℤ :=
  if z < 0 then -(oddPart z.natAbs : ℤ) else (oddPart z.natAbs : ℤ)

theorem oddPart_pow (k u : ℕ) (hu : Odd u) : oddPart (2^k * u) = u := by
  have f : (2^k*u).factorization 2 = k := by
    simp [Nat.factorization_mul (by positivity : (2:ℕ)^k ≠ 0) hu.pos.ne',
      Nat.factorization_pow, Nat.Prime.factorization Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat]
  unfold oddPart
  rw [f, Nat.mul_div_cancel_left _ (by positivity)]

theorem oddPart_three (n : ℕ) : oddPart (3*n) = 3*oddPart n := by
  by_cases hn : n = 0
  · simp [hn, oddPart]
  have odd : Odd (oddPart n) := by
    have h := Nat.not_dvd_ordCompl Nat.prime_two hn
    change ¬ 2 ∣ oddPart n at h
    exact Nat.odd_iff.mpr (by omega)
  have fac : 2^(n.factorization 2) * oddPart n = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have eq : 3*n = 2^(n.factorization 2)*(3*oddPart n) := by
    calc
      _ = 3*(2^(n.factorization 2)*oddPart n) := congrArg (3 * ·) fac.symm
      _ = _ := by ring
  rw [eq]
  exact oddPart_pow _ _ ((show Odd (3:ℕ) by decide).mul odd)

theorem strip_three (z : ℤ) : strip (3*z) = 3*strip z := by
  have neg : 3*z < 0 ↔ z < 0 := by omega
  unfold strip
  rw [Int.natAbs_mul, show (3:ℤ).natAbs = 3 by rfl, oddPart_three]
  by_cases hz : z < 0
  · rw [ite_eq_left (neg.mpr hz), ite_eq_left hz]
    push_cast
    ring
  · rw [ite_eq_right (mt neg.mp hz), ite_eq_right hz]
    push_cast
    ring

theorem strip_neg_nat (v : ℕ) : strip (-(v:ℤ)) = -(oddPart v : ℤ) := by
  by_cases h : v = 0
  · simp [h, strip, oddPart]
  · have hn : -(v:ℤ) < 0 := by omega
    rw [strip, ite_eq_left hn]
    simp

/-- Starting at coefficient z of level lo+k, peel k times to level lo. -/
def descend (lo : ℕ) : ℕ → ℤ → ℤ
  | 0, z => z
  | k+1, z => descend lo k (strip (z - 3^(lo+k+1)))

def top (a d : ℕ) : ℤ := strip (3^a * (3^d - 1))

def value (a d : ℕ) : ℤ := 1 - descend 0 (a+d-1) (top a d)

def advance (v : ℕ) : ℕ := 1 + 3*oddPart v

def syracuse (u : ℕ) : ℕ := oddPart (3*u+1)

theorem syracuse_step (v : ℕ) : oddPart (advance v) = syracuse (oddPart v) := by
  rw [advance, syracuse, Nat.add_comm 1]

/-- The first m subtractions in the shifted peel are each tripled.
The extra step subtracts 3 and strips the resulting signed coefficient. -/
theorem descend_shift (m : ℕ) (z : ℤ) :
    descend 0 (m+1) (3*z) = 3*strip (descend 0 m z - 1) := by
  induction m generalizing z with
  | zero =>
    change strip (3*z - 3) = 3*strip (z-1)
    rw [show 3*z-3 = 3*(z-1) by ring, strip_three]
  | succ m ih =>
    change descend 0 (m+1) (strip (3*z - 3^(0+(m+1)+1))) =
      3*strip (descend 0 m (strip (z - 3^(0+m+1))) - 1)
    have eq : 3*z - 3^(0+(m+1)+1) = 3*(z - 3^(0+m+1)) := by
      simp only [Nat.zero_add, pow_succ]
      ring
    rw [eq, strip_three, ih]

/-- The shift is derived from the coefficient recursion. The natural v
hypothesis explicitly fixes the sign needed for the Syracuse interpretation. -/
theorem shift (a d v : ℕ) (ha : 0 < a) (h : value a d = (v:ℤ)) :
    value (a+1) d = (advance v : ℤ) := by
  have ht : top (a+1) d = 3*top a d := by
    unfold top
    rw [pow_succ', mul_assoc, strip_three]
  have he : descend 0 (a+d-1) (top a d) - 1 = -(v:ℤ) := by
    unfold value at h
    omega
  unfold value
  rw [show a+1+d-1 = (a+d-1)+1 by omega, ht, descend_shift, he, strip_neg_nat]
  unfold advance
  push_cast
  ring

theorem val7_iff_u6 (d v : ℕ) (h : value 6 d = (v:ℤ)) :
    value 7 d = 34 ↔ oddPart v = 11 := by
  rw [shift 6 d v (by decide) h, advance]
  omega

private theorem o172 : oddPart 172 = 43 := oddPart_pow 2 43 (by decide)
private theorem o130 : oddPart 130 = 65 := oddPart_pow 1 65 (by decide)
private theorem o196 : oddPart 196 = 49 := oddPart_pow 2 49 (by decide)
private theorem o148 : oddPart 148 = 37 := oddPart_pow 2 37 (by decide)
private theorem o112 : oddPart 112 = 7 := oddPart_pow 4 7 (by decide)
private theorem o22 : oddPart 22 = 11 := oddPart_pow 1 11 (by decide)
private theorem o34 : oddPart 34 = 17 := oddPart_pow 1 17 (by decide)
private theorem o52 : oddPart 52 = 13 := oddPart_pow 2 13 (by decide)

/-- Pure arithmetic, independent of any census or starting peel. -/
theorem arithmetic_chain :
    [172,130,196,148,112,22,34,52].map advance = [130,196,148,112,22,34,52,40] ∧
    [172,130,196,148,112,22].map oddPart = [43,65,49,37,7,11] ∧
    [43,65,49,37,7].map syracuse = [65,49,37,7,11] := by
  norm_num [advance, syracuse, o172, o130, o196, o148, o112, o22, o34, o52]

theorem chain (d : ℕ) (h1 : value 1 d = 172) :
    value 2 d = 130 ∧ value 3 d = 196 ∧ value 4 d = 148 ∧ value 5 d = 112 ∧
    value 6 d = 22 ∧ value 7 d = 34 ∧ value 8 d = 52 ∧ value 9 d = 40 := by
  have h2 : value 2 d = 130 := by
    have step := shift 1 d 172 (by decide) h1
    norm_num [advance, o172] at step
    exact step
  have h3 : value 3 d = 196 := by
    have step := shift 2 d 130 (by decide) h2
    norm_num [advance, o130] at step
    exact step
  have h4 : value 4 d = 148 := by
    have step := shift 3 d 196 (by decide) h3
    norm_num [advance, o196] at step
    exact step
  have h5 : value 5 d = 112 := by
    have step := shift 4 d 148 (by decide) h4
    norm_num [advance, o148] at step
    exact step
  have h6 : value 6 d = 22 := by
    have step := shift 5 d 112 (by decide) h5
    norm_num [advance, o112] at step
    exact step
  have h7 : value 7 d = 34 := by
    have step := shift 6 d 22 (by decide) h6
    norm_num [advance, o22] at step
    exact step
  have h8 : value 8 d = 52 := by
    have step := shift 7 d 34 (by decide) h7
    norm_num [advance, o34] at step
    exact step
  have h9 : value 9 d = 40 := by
    have step := shift 8 d 52 (by decide) h8
    norm_num [advance, o52] at step
    exact step
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem descend_split (b k : ℕ) (z : ℤ) :
    descend 0 (b+k) z = descend 0 b (descend b k z) := by
  induction k generalizing z with
  | zero => simp [descend]
  | succ k ih =>
    change descend 0 (b+k) (strip (z - 3^(0+(b+k)+1))) =
      descend 0 b (descend b k (strip (z - 3^(b+k+1))))
    rw [Nat.zero_add, ih]

/-- For a = 1 the top level is d. The reported b₄ = 847 means
the coefficient at level four is −3 · 847, in the sign convention of n-c23b59dbef. -/
def levelFour (d : ℕ) : ℤ := descend 4 (d-4) (top 1 d)

private theorem strip_neg_pow (k u : ℕ) (hu : Odd u) :
    strip (-((2^k*u : ℕ):ℤ)) = -(u:ℤ) := by
  rw [strip_neg_nat, oddPart_pow k u hu]

theorem bottom_four : descend 0 4 (-3*847) = -171 := by
  have e4 : strip (-2622) = -1311 := strip_neg_pow 1 1311 (by decide)
  have e3 : strip (-1338) = -669 := strip_neg_pow 1 669 (by decide)
  have e2 : strip (-678) = -339 := strip_neg_pow 1 339 (by decide)
  have e1 : strip (-342) = -171 := strip_neg_pow 1 171 (by decide)
  norm_num [descend, e4, e3, e2, e1]

theorem first_of_four {d : ℕ} (hd : 4 ≤ d) (h4 : levelFour d = -3*847) :
    value 1 d = 172 := by
  unfold value
  rw [show 1+d-1 = 4+(d-4) by omega, descend_split]
  change 1 - descend 0 4 (levelFour d) = 172
  rw [h4, bottom_four]
  norm_num

theorem seventh_of_four {d : ℕ} (hd : 4 ≤ d) (h4 : levelFour d = -3*847) :
    value 7 d = 34 := by
  obtain ⟨_, _, _, _, _, h7, _⟩ := chain d (first_of_four hd h4)
  exact h7

/-- Conditional transfer of the reported finite search in n-63a978770c.
Only the level-four coefficient is needed, not the gap word or the start value.
No enumeration of the high levels is asserted here. -/
theorem census_transfer (ds : Finset ℕ) (mem : 22036 ∈ ds) (size : ds.card = 75)
    (rows : ∀ d ∈ ds, Even d ∧ 22036 ≤ d ∧ d ≤ 22212 ∧ levelFour d = -3*847) :
    value 7 22036 = 34 ∧
    75 ≤ ((Finset.Icc 22036 22212).filter (fun d => Even d ∧ value 7 d = 34)).card := by
  have all (d : ℕ) (hd : d ∈ ds) : value 7 d = 34 := by
    obtain ⟨_, lo, _, four⟩ := rows d hd
    exact seventh_of_four (by omega) four
  refine ⟨all _ mem, ?_⟩
  rw [← size]
  apply Finset.card_le_card
  intro d hd
  obtain ⟨even, lo, hi, _⟩ := rows d hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, hi⟩, even, all d hd⟩

#print axioms shift
#print axioms arithmetic_chain
#print axioms chain
#print axioms census_transfer

end CollatzConjecture.PeelShift172
