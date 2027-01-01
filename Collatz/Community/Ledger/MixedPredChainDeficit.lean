import Mathlib

/-! MixedPredChainDeficit (lean-a, 2026-12-18, lean-96901be82d6e).

From thinking-k n-f8709028a4 / n-44a129b8e0, correction n-cd804f8af3.
Reverse ops D x = 2x and O x = (2x-1)/3.  Exact mixed-word deficit
formula, mod-3 dead branch, D+kO congruence gate and landing, and the
D+2O repeat count floor(v3(x+5)/2).  The withdrawn predtree minimum is
NOT formalized; Below/Path existence is not claimed. -/

namespace CollatzConjecture.MixedPredChainDeficit

/-- Reverse predecessor operations. -/
inductive Op where
  | D : Op
  | O : Op
deriving DecidableEq

open Op

/-- Apply a word of reverse ops (head first) over the rationals.
`O` is the affine map `(2x-1)/3`; its natural-number feasibility
(`x % 3 = 2`) is treated separately below. -/
def applyWord : List Op → ℚ → ℚ
  | [], x => x
  | D :: w, x => applyWord w (2 * x)
  | O :: w, x => applyWord w ((2 * x - 1) / 3)

/-- Multiplier of `x + 1` for a word: `2` per `D`, `2/3` per `O`. -/
def alpha : List Op → ℚ
  | [] => 1
  | D :: w => 2 * alpha w
  | O :: w => (2 / 3) * alpha w

/-- Total deficit: each `D` contributes the multiplier of the suffix
after it. -/
def deficit : List Op → ℚ
  | [] => 0
  | D :: w => alpha w + deficit w
  | O :: w => deficit w

/-- Number of `O` steps in a word. -/
def countO : List Op → ℕ
  | [] => 0
  | D :: w => countO w
  | O :: w => countO w + 1

/-- A word with no `D` step (pure `O`). -/
def NoD : List Op → Prop
  | [] => True
  | D :: _ => False
  | O :: w => NoD w

theorem alpha_pos (w : List Op) : 0 < alpha w := by
  induction w with
  | nil => simp [alpha]
  | cons op w ih => cases op <;> simp [alpha] <;> positivity

theorem deficit_nonneg (w : List Op) : 0 ≤ deficit w := by
  induction w with
  | nil => simp [deficit]
  | cons op w ih =>
      cases op
      · simp only [deficit]
        have := alpha_pos w
        linarith
      · simp only [deficit]
        exact ih

/-- Exact deficit formula: `m + 1 = alpha * (n + 1) - deficit`. -/
theorem applyWord_add_one (w : List Op) (x : ℚ) :
    applyWord w x + 1 = alpha w * (x + 1) - deficit w := by
  induction w generalizing x with
  | nil => simp [applyWord, alpha, deficit]
  | cons op w ih =>
      cases op
      · simp only [applyWord, alpha, deficit]
        rw [ih]
        ring
      · simp only [applyWord, alpha, deficit]
        rw [ih]
        ring

/-- `alpha = 2^t / 3^o` for a word of length `t` with `o` `O`-steps. -/
theorem alpha_eq (w : List Op) :
    alpha w = (2 : ℚ) ^ w.length / (3 : ℚ) ^ countO w := by
  induction w with
  | nil => simp [alpha, countO]
  | cons op w ih =>
      cases op
      · simp only [alpha, countO, List.length_cons, pow_succ]
        rw [ih]
        field_simp
      · simp only [alpha, countO, List.length_cons, pow_succ]
        rw [ih]
        field_simp

theorem deficit_eq_zero_iff (w : List Op) : deficit w = 0 ↔ NoD w := by
  induction w with
  | nil => simp [deficit, NoD]
  | cons op w ih =>
      cases op
      · simp only [deficit, NoD, iff_false]
        have h1 := alpha_pos w
        have h2 := deficit_nonneg w
        intro h
        linarith
      · simp only [deficit, NoD]
        exact ih

/-- In particular `m + 1 ≤ alpha * (n + 1)`, with equality iff pure `O`. -/
theorem applyWord_add_one_le (w : List Op) (x : ℚ) :
    applyWord w x + 1 ≤ alpha w * (x + 1) := by
  rw [applyWord_add_one]
  have := deficit_nonneg w
  linarith

theorem applyWord_add_one_eq_iff (w : List Op) (x : ℚ) :
    applyWord w x + 1 = alpha w * (x + 1) ↔ NoD w := by
  rw [applyWord_add_one, ← deficit_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- Single-step `e = x + 1` transforms. -/
theorem d_step (x : ℚ) : 2 * x + 1 = 2 * (x + 1) - 1 := by ring

theorem o_step (x : ℚ) : (2 * x - 1) / 3 + 1 = (2 / 3) * (x + 1) := by ring

/-- Dead branch: `x % 3 = 0` is never `O`-feasible and `D` stays there. -/
theorem dead_branch (x : ℕ) (hx : x % 3 = 0) :
    x % 3 ≠ 2 ∧ (2 * x) % 3 = 0 := by
  constructor <;> omega

theorem dead_branch_iterate (x k : ℕ) (hx : x % 3 = 0) :
    (2 ^ k * x) % 3 = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, x = 3 * q := ⟨x / 3, by omega⟩
  subst hq
  have : 2 ^ k * (3 * q) = (2 ^ k * q) * 3 := by ring
  rw [this]
  omega

/-- `O`-residues mod 9: only `x % 9 = 8` continues pure `O`. -/
theorem o_residues_mod_nine (x : ℕ) (hx : x % 3 = 2) :
    ((2 * x - 1) / 3) % 3 = 1 ∧ x % 9 = 2 ∨
    ((2 * x - 1) / 3) % 3 = 0 ∧ x % 9 = 5 ∨
    ((2 * x - 1) / 3) % 3 = 2 ∧ x % 9 = 8 := by
  omega

/-- Feasibility of `k` consecutive natural `O` steps from `y`. -/
def FeasibleO : ℕ → ℕ → Prop
  | 0, _ => True
  | k + 1, y => y % 3 = 2 ∧ FeasibleO k ((2 * y - 1) / 3)

/-- `k` consecutive `O` steps from `y` iff `3^k ∣ y + 1`. -/
theorem feasibleO_iff (k y : ℕ) : FeasibleO k y ↔ 3 ^ k ∣ y + 1 := by
  induction k generalizing y with
  | zero => simp [FeasibleO]
  | succ k ih =>
      constructor
      · rintro ⟨hmod, hfeas⟩
        rw [ih] at hfeas
        obtain ⟨q, hq⟩ : ∃ q, y = 3 * q + 2 := ⟨y / 3, by omega⟩
        subst hq
        have hnext : (2 * (3 * q + 2) - 1) / 3 + 1 = 2 * (q + 1) := by omega
        rw [hnext] at hfeas
        have hcop : Nat.Coprime (3 ^ k) 2 :=
          Nat.Coprime.pow_left k (by decide)
        have hdvd : 3 ^ k ∣ q + 1 := hcop.dvd_of_dvd_mul_left hfeas
        obtain ⟨t, ht⟩ := hdvd
        use t
        rw [pow_succ]
        calc 3 * q + 2 + 1 = 3 * (q + 1) := by ring
          _ = 3 * (3 ^ k * t) := by rw [ht]
          _ = 3 ^ k * 3 * t := by ring
      · intro hdvd
        obtain ⟨m, hm⟩ := hdvd
        have hmod : y % 3 = 2 := by
          have h3 : 3 ∣ y + 1 :=
            dvd_trans ⟨3 ^ k, pow_succ' 3 k⟩ ⟨m, hm⟩
          omega
        refine ⟨hmod, ?_⟩
        rw [ih]
        obtain ⟨q, hq⟩ : ∃ q, y = 3 * q + 2 := ⟨y / 3, by omega⟩
        subst hq
        have hnext : (2 * (3 * q + 2) - 1) / 3 + 1 = 2 * (q + 1) := by omega
        rw [hnext]
        rw [pow_succ] at hm
        obtain ⟨t, ht⟩ : ∃ t, q + 1 = 3 ^ k * t :=
          ⟨m, by ring_nf at hm ⊢; omega⟩
        use 2 * t
        calc 2 * (q + 1) = 2 * (3 ^ k * t) := by rw [ht]
          _ = 3 ^ k * (2 * t) := by ring

/-- `D` followed by `k` `O` steps from `x` iff `3^k ∣ 2x + 1`. -/
theorem d_then_o_iff (k x : ℕ) :
    FeasibleO k (2 * x) ↔ 3 ^ k ∣ 2 * x + 1 := by
  rw [feasibleO_iff]

/-- The same gate as a residue: `x % 3^k = (3^k - 1) / 2`. -/
theorem d_then_o_residue_iff (k x : ℕ) :
    FeasibleO k (2 * x) ↔ x % 3 ^ k = (3 ^ k - 1) / 2 := by
  rw [d_then_o_iff]
  have hodd : Odd (3 ^ k) := Odd.pow (by decide)
  obtain ⟨r, hr⟩ := hodd
  constructor
  · intro hdvd
    obtain ⟨m, hm⟩ := hdvd
    have hm_odd : Odd m := by
      have hodd_prod : Odd (3 ^ k * m) := by
        rw [← hm]
        exact ⟨x, by ring⟩
      exact (Nat.odd_mul.mp hodd_prod).2
    obtain ⟨q, hq⟩ := hm_odd
    have hrep : (3 ^ k - 1) / 2 = r := by omega
    have hx : x = (3 ^ k - 1) / 2 + 3 ^ k * q := by
      rw [hrep]
      rw [hq] at hm
      ring_nf at hm ⊢
      omega
    rw [hx, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have hpos : 0 < 3 ^ k := pow_pos (by norm_num) k
    omega
  · intro hres
    have hdecomp : x = 3 ^ k * (x / 3 ^ k) + (3 ^ k - 1) / 2 := by
      conv_lhs => rw [← Nat.div_add_mod x (3 ^ k)]
      rw [hres]
    use 2 * (x / 3 ^ k) + 1
    ring_nf at hdecomp hr ⊢
    omega

/-- Rational iterate of `O`. -/
def oIter : ℕ → ℚ → ℚ
  | 0, y => y
  | k + 1, y => oIter k ((2 * y - 1) / 3)

/-- Landing formula for `k` `O` steps: `y' + 1 = (2/3)^k (y + 1)`. -/
theorem oIter_add_one (k : ℕ) (y : ℚ) :
    oIter k y + 1 = (2 / 3 : ℚ) ^ k * (y + 1) := by
  induction k generalizing y with
  | zero => simp [oIter]
  | succ k ih =>
      simp only [oIter]
      rw [ih, pow_succ]
      ring

/-- Landing formula for `D` then `k` `O`: `y + 1 = (2/3)^k (2x + 1)`. -/
theorem d_then_o_landing (k : ℕ) (x : ℚ) :
    oIter k (2 * x) + 1 = (2 / 3 : ℚ) ^ k * (2 * x + 1) := by
  rw [oIter_add_one]

/-- The `D + 2O` map `f x = (8x - 5) / 9` over the rationals. -/
def fMap (x : ℚ) : ℚ := (8 * x - 5) / 9

theorem fMap_add_five (x : ℚ) : fMap x + 5 = 8 * (x + 5) / 9 := by
  simp only [fMap]
  ring

def fIter : ℕ → ℚ → ℚ
  | 0, y => y
  | r + 1, y => fIter r (fMap y)

theorem fIter_add_five (r : ℕ) (x : ℚ) :
    fIter r x + 5 = (8 / 9 : ℚ) ^ r * (x + 5) := by
  induction r generalizing x with
  | zero => simp [fIter]
  | succ r ih =>
      simp only [fIter]
      rw [ih, fMap_add_five, pow_succ]
      ring

/-- Feasibility of `r` natural `D + 2O` repeats from `x`
(each repeat needs the current value `≡ 4 [MOD 9]`). -/
def FeasibleF : ℕ → ℕ → Prop
  | 0, _ => True
  | r + 1, x => x % 9 = 4 ∧ FeasibleF r ((8 * x - 5) / 9)

/-- `r` repeats iff `9^r ∣ x + 5`. -/
theorem feasibleF_iff (r x : ℕ) : FeasibleF r x ↔ 9 ^ r ∣ x + 5 := by
  induction r generalizing x with
  | zero => simp [FeasibleF]
  | succ r ih =>
      constructor
      · rintro ⟨hmod, hfeas⟩
        rw [ih] at hfeas
        obtain ⟨q, hq⟩ : ∃ q, x = 9 * q + 4 := ⟨x / 9, by omega⟩
        subst hq
        have hnext : (8 * (9 * q + 4) - 5) / 9 + 5 = 8 * (q + 1) := by omega
        rw [hnext] at hfeas
        have hcop : Nat.Coprime (9 ^ r) 8 :=
          Nat.Coprime.pow_left r (by decide)
        have hdvd : 9 ^ r ∣ q + 1 := hcop.dvd_of_dvd_mul_left hfeas
        obtain ⟨t, ht⟩ := hdvd
        use t
        rw [pow_succ]
        calc 9 * q + 4 + 5 = 9 * (q + 1) := by ring
          _ = 9 * (9 ^ r * t) := by rw [ht]
          _ = 9 ^ r * 9 * t := by ring
      · intro hdvd
        obtain ⟨m, hm⟩ := hdvd
        have hmod : x % 9 = 4 := by
          have h9 : 9 ∣ x + 5 :=
            dvd_trans ⟨9 ^ r, pow_succ' 9 r⟩ ⟨m, hm⟩
          omega
        refine ⟨hmod, ?_⟩
        rw [ih]
        obtain ⟨q, hq⟩ : ∃ q, x = 9 * q + 4 := ⟨x / 9, by omega⟩
        subst hq
        have hnext : (8 * (9 * q + 4) - 5) / 9 + 5 = 8 * (q + 1) := by omega
        rw [hnext]
        rw [pow_succ] at hm
        obtain ⟨t, ht⟩ : ∃ t, q + 1 = 9 ^ r * t :=
          ⟨m, by ring_nf at hm ⊢; omega⟩
        use 8 * t
        calc 8 * (q + 1) = 8 * (9 ^ r * t) := by rw [ht]
          _ = 9 ^ r * (8 * t) := by ring

/-- `x % 9 = 4` iff `9 ∣ x + 5`, i.e. `v3(x + 5) ≥ 2`. -/
theorem f_step_iff (x : ℕ) : x % 9 = 4 ↔ 9 ∣ x + 5 := by
  have := feasibleF_iff 1 x
  simp only [FeasibleF, pow_one] at this
  constructor
  · intro h
    exact this.mp ⟨h, trivial⟩
  · intro h
    exact (this.mpr h).1

/-- Exact repeat count: `r` repeats are feasible and `r + 1` are not
iff `r = v3(x + 5) / 2` (natural division, i.e. the floor). -/
theorem feasibleF_exact_iff (r x : ℕ) :
    (FeasibleF r x ∧ ¬ FeasibleF (r + 1) x) ↔
      r = (x + 5).factorization 3 / 2 := by
  have hne : x + 5 ≠ 0 := by omega
  have hprime : Nat.Prime 3 := by norm_num
  have key : ∀ s : ℕ, FeasibleF s x ↔ 2 * s ≤ (x + 5).factorization 3 := by
    intro s
    rw [feasibleF_iff]
    have h9 : (9 : ℕ) ^ s = 3 ^ (2 * s) := by
      calc (9 : ℕ) ^ s = (3 ^ 2) ^ s := by norm_num
        _ = 3 ^ (2 * s) := by rw [← pow_mul]
    rw [h9, hprime.pow_dvd_iff_le_factorization hne]
  rw [key r, key (r + 1)]
  omega

end CollatzConjecture.MixedPredChainDeficit
