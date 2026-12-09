import Collatz.Community.Ledger.HV18Survival

/-!
# Excluding repeated-word deep HV18 histories

The generic centered affine endpoint budget already appears in
Collatz/Ledger/AffinePacketEndpointBudget.lean.  This file derives the
actual restricted-word consumer: every square or higher power is excluded
as a deep backward witness above shell 3, uniformly in its block length.
A terminal power after an arbitrary small-cost prefix is also excluded.

The fixed-run Evertse and terminal constant-run results belong to their
separate authors.  No bound on the number of B-runs is used here.
This is a partial arithmetic exclusion, not eventual JointShell emptiness.
-/

namespace CollatzConjecture.HV18RepeatedWitness

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds

/-- Concatenate exactly m copies of W. -/
def copies (W : List Letter) : ℕ → List Letter
  | 0 => []
  | m + 1 => W ++ copies W m

private def carry : List Letter → ℕ
  | [] => 0
  | A :: W => 2 * carry W
  | B :: W => 3 ^ ternaryCost W + 8 * carry W

private theorem carry_affine {W : List Letter} {w u : ℕ} (h : Path W w u) :
    2 ^ binaryCost W * u = 3 ^ ternaryCost W * w + carry W := by
  induction h with
  | nil w => simp [binaryCost, ternaryCost, carry]
  | @cons l W w v u hs ht ih =>
    cases l with
    | A =>
      change 2 * v = 3 * w at hs
      change 2 ^ (1 + binaryCost W) * u =
        3 ^ (1 + ternaryCost W) * w + 2 * carry W
      simp only [pow_add, pow_one]
      calc
        _ = 2 * (2 ^ binaryCost W * u) := by ring
        _ = 3 ^ ternaryCost W * (2 * v) + 2 * carry W := by rw [ih]; ring
        _ = _ := by rw [hs]; ring
    | B =>
      change 8 * v = 9 * w + 1 at hs
      change 2 ^ (3 + binaryCost W) * u =
        3 ^ (2 + ternaryCost W) * w + (3 ^ ternaryCost W + 8 * carry W)
      rw [pow_add, pow_add]
      norm_num only [show (2 : ℕ)^3 = 8 from rfl, show (3 : ℕ)^2 = 9 from rfl]
      calc
        _ = 8 * (2 ^ binaryCost W * u) := by ring
        _ = 3 ^ ternaryCost W * (8 * v) + 8 * carry W := by rw [ih]; ring
        _ = _ := by rw [hs]; ring

private theorem carry_bound (W : List Letter) :
    2 ^ binaryCost W + carry W ≤ 3 ^ ternaryCost W := by
  induction W with
  | nil => simp [binaryCost, ternaryCost, carry]
  | cons l W ih =>
    cases l with
    | A =>
      change 2 ^ (1 + binaryCost W) + 2 * carry W ≤ 3 ^ (1 + ternaryCost W)
      simp only [pow_add, pow_one]
      nlinarith only [ih, Nat.zero_le (3 ^ ternaryCost W)]
    | B =>
      change 2 ^ (3 + binaryCost W) + (3 ^ ternaryCost W + 8 * carry W) ≤
        3 ^ (2 + ternaryCost W)
      rw [pow_add, pow_add]
      norm_num only [show (2 : ℕ)^3 = 8 from rfl, show (3 : ℕ)^2 = 9 from rfl]
      nlinarith only [ih]

private theorem binary_lt_ternary {W : List Letter} (hW : W ≠ []) :
    2 ^ binaryCost W < 3 ^ ternaryCost W := by
  cases W with
  | nil => exact (hW rfl).elim
  | cons l W =>
    have hle : 2 ^ binaryCost W ≤ 3 ^ ternaryCost W := by
      have hc := carry_bound W
      omega
    have hp : 0 < (3 : ℕ) ^ ternaryCost W := by positivity
    cases l with
    | A =>
      change 2 ^ (1 + binaryCost W) < 3 ^ (1 + ternaryCost W)
      simp only [pow_add, pow_one]
      nlinarith only [hle, hp]
    | B =>
      change 2 ^ (3 + binaryCost W) < 3 ^ (2 + ternaryCost W)
      rw [pow_add, pow_add]
      norm_num only [show (2 : ℕ)^3 = 8 from rfl, show (3 : ℕ)^2 = 9 from rfl]
      nlinarith only [hle, hp]

private theorem centered_step {W : List Letter} {w u : ℕ} (h : Path W w u) :
    let q := 2 ^ binaryCost W
    let p := 3 ^ ternaryCost W
    let d := p - q
    q * (d * u + carry W) = p * (d * w + carry W) := by
  dsimp only
  let q := 2 ^ binaryCost W
  let p := 3 ^ ternaryCost W
  let d := p - q
  have hp : q + d = p := by
    have hc := carry_bound W
    dsimp [q, p, d]
    omega
  have ha : q * u = p * w + carry W := carry_affine h
  change q * (d * u + carry W) = p * (d * w + carry W)
  calc
    _ = d * (q * u) + q * carry W := by ring
    _ = d * (p * w + carry W) + q * carry W := by rw [ha]
    _ = p * (d * w) + (q + d) * carry W := by ring
    _ = _ := by rw [hp]; ring

private theorem centered_copies {W : List Letter} {m w u : ℕ}
    (h : Path (copies W m) w u) :
    let q := 2 ^ binaryCost W
    let p := 3 ^ ternaryCost W
    let d := p - q
    q ^ m * (d * u + carry W) = p ^ m * (d * w + carry W) := by
  dsimp only
  induction m generalizing w with
  | zero =>
    change Path [] w u at h
    cases h
    simp
  | succ m ih =>
    change Path (W ++ copies W m) w u at h
    obtain ⟨v, hW, hV⟩ := path_append_split h
    have hi := ih hV
    have hs := centered_step hW
    dsimp only at hs
    rw [pow_succ, pow_succ]
    calc
      _ = 2 ^ binaryCost W *
          ((2 ^ binaryCost W) ^ m *
            ((3 ^ ternaryCost W - 2 ^ binaryCost W) * u + carry W)) := by ring
      _ = (3 ^ ternaryCost W) ^ m *
          (2 ^ binaryCost W *
            ((3 ^ ternaryCost W - 2 ^ binaryCost W) * v + carry W)) := by rw [hi]; ring
      _ = _ := by rw [hs]; ring

private theorem copies_cost (W : List Letter) (m : ℕ) :
    ternaryCost (copies W m) = m * ternaryCost W := by
  induction m with
  | zero => simp [copies, ternaryCost]
  | succ m ih =>
    rw [copies, ternaryCost_append, ih]
    ring

/-- Full repeated-block ternary divisibility is paid at the actual terminal height. -/
private theorem repeated_endpoint {W : List Letter} {m w u : ℕ}
    (hW : W ≠ []) (hm : 1 ≤ m) (hw : 0 < w) (h : Path (copies W m) w u) :
    3 ^ ((m - 1) * ternaryCost W) ≤ u := by
  let q := 2 ^ binaryCost W
  let p := 3 ^ ternaryCost W
  let d := p - q
  have hqp : q < p := binary_lt_ternary hW
  have hd : 0 < d := by dsimp [d]; omega
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hppos : 0 < p := by dsimp [p]; positivity
  have hu : 0 < u := hw.trans_le (path_le h)
  have hc : carry W ≤ d := by
    have hh := carry_bound W
    dsimp [q, p, d]
    omega
  have hi : q ^ m * (d * u + carry W) = p ^ m * (d * w + carry W) :=
    centered_copies h
  have hcop : Nat.Coprime (q ^ m) (p ^ m) := by
    dsimp [q, p]
    rw [← pow_mul, ← pow_mul]
    exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  have hdiv : p ^ m ∣ d * u + carry W :=
    hcop.symm.dvd_of_dvd_mul_left ⟨d * w + carry W, hi⟩
  have hpow : p ^ m ≤ d * u + carry W :=
    Nat.le_of_dvd (by positivity) hdiv
  have hlt : p ^ m < p * (u + 1) := by
    calc
      _ ≤ d * u + carry W := hpow
      _ ≤ d * (u + 1) := by nlinarith only [hc]
      _ < p * (u + 1) := Nat.mul_lt_mul_of_pos_right (by dsimp [d]; omega) (by omega)
  have he : p * p ^ (m - 1) = p ^ m := by
    rw [← pow_succ']
    congr 1
    omega
  rw [← he] at hlt
  have hh : p ^ (m - 1) < u + 1 := Nat.lt_of_mul_lt_mul_left hlt
  have hb : p ^ (m - 1) ≤ u := by omega
  simpa only [p, ← pow_mul, Nat.mul_comm] using hb

/-- No square or higher power of ANY nonempty word can be a deep backward
witness at shell K >= 4.  The period and number of B-runs are unrestricted. -/
theorem no_deep_power {W : List Letter} {m w u K : ℕ}
    (hW : W ≠ []) (hm : 2 ≤ m) (hw : 0 < w) (h : Path (copies W m) w u)
    (hu : u < 2 ^ (K + 1)) (hK : 4 ≤ K)
    (hdeep : 2 ^ (5 * K) ≤ 3 ^ (2 * ternaryCost (copies W m))) : False := by
  have hb := repeated_endpoint hW (by omega : 1 ≤ m) hw h
  have he : m * ternaryCost W ≤ 2 * ((m - 1) * ternaryCost W) := by
    calc
      _ ≤ (2 * (m - 1)) * ternaryCost W := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ht : 3 ^ ternaryCost (copies W m) ≤ u ^ 2 := by
    rw [copies_cost]
    calc
      _ ≤ 3 ^ (2 * ((m - 1) * ternaryCost W)) :=
        Nat.pow_le_pow_right (by decide) he
      _ = (3 ^ ((m - 1) * ternaryCost W)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      _ ≤ u ^ 2 := Nat.pow_le_pow_left hb 2
  have hsq : 3 ^ (2 * ternaryCost (copies W m)) ≤ u ^ 4 := by
    have hh := Nat.pow_le_pow_left ht 2
    simpa only [← pow_mul, Nat.mul_comm, show (2 : ℕ) * 2 = 4 from rfl] using hh
  have hsmall : u ^ 4 < 2 ^ (4 * K + 4) := by
    have hh := Nat.pow_lt_pow_left hu (by decide : (4 : ℕ) ≠ 0)
    convert hh using 1; rw [← pow_mul]; congr 1; ring
  have hh := (hdeep.trans hsq).trans_lt hsmall
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hh
  omega

/-- The prefix may itself have arbitrarily many runs; only its ternary cost
relative to the repeated suffix is restricted. -/
theorem no_deep_terminal_power {P W : List Letter} {m w u K : ℕ}
    (hW : W ≠ []) (hm : 2 ≤ m) (hw : 0 < w)
    (h : Path (P ++ copies W m) w u)
    (hbudget : 4 * ternaryCost P ≤ (m - 1) * ternaryCost W)
    (hu : u < 2 ^ (K + 1)) (hK : 9 ≤ K)
    (hdeep : 2 ^ (5 * K) ≤ 3 ^ (2 * ternaryCost (P ++ copies W m))) : False := by
  obtain ⟨v, hP, hV⟩ := path_append_split h
  have hv : 0 < v := hw.trans_le (path_le hP)
  have hb := repeated_endpoint hW (by omega : 1 ≤ m) hv hV
  have he : m * ternaryCost W ≤ 2 * ((m - 1) * ternaryCost W) := by
    calc
      _ ≤ (2 * (m - 1)) * ternaryCost W := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ht : 4 * ternaryCost (P ++ copies W m) ≤
      9 * ((m - 1) * ternaryCost W) := by
    rw [ternaryCost_append, copies_cost]
    omega
  have hpow : 3 ^ (4 * ternaryCost (P ++ copies W m)) ≤ u ^ 9 := by
    calc
      _ ≤ 3 ^ (9 * ((m - 1) * ternaryCost W)) := Nat.pow_le_pow_right (by decide) ht
      _ = (3 ^ ((m - 1) * ternaryCost W)) ^ 9 := by rw [← pow_mul]; congr 1; ring
      _ ≤ u ^ 9 := Nat.pow_le_pow_left hb 9
  have hdeep2 : 2 ^ (10 * K) ≤ 3 ^ (4 * ternaryCost (P ++ copies W m)) := by
    have hh := Nat.pow_le_pow_left hdeep 2
    convert hh using 1 <;> rw [← pow_mul] <;> congr 1 <;> ring
  have hsmall : u ^ 9 < 2 ^ (9 * K + 9) := by
    have hh := Nat.pow_lt_pow_left hu (by decide : (9 : ℕ) ≠ 0)
    convert hh using 1; rw [← pow_mul]; congr 1; ring
  have hh := (hdeep2.trans hpow).trans_lt hsmall
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hh
  omega

#print axioms no_deep_power
#print axioms no_deep_terminal_power

end CollatzConjecture.HV18RepeatedWitness
