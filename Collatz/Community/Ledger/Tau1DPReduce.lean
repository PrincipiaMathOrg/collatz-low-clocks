import Mathlib
import Collatz.Community.Ledger.Tau1GapCount
import Collatz.Community.Ledger.Tau1DPSumsCore

/-!
# The tau = 1 drop-(P)(D) solvable weights, and their reduction to a one-dimensional table

Part lean-26bc68afc673; specification of n-49fbb4314b (exact replay of n-a7908ea7f2), findings
n-f70163311f.

A word with `o` odd and `v` even letters is `Tau1GapCount.word o g` for a unique gap tuple
`g ∈ antidiagonalTuple (o+1) v`; its residue is `α = run 8 (word o g)` (start `x₀ = 8`, i.e. `c = 1`,
steps `x ↦ (3x+1)/2`, `x ↦ x/2` in `ZMod 81`). A triple (word, `r`, `e`) with `r ≤ 3` has weight
`3^-(r+o)` and counts when it is priced (`Tau1DPSumsCore.Priced o v r e`), satisfies (E), and is
solvable:
* upper arm (`SU`): `o ≥ 2` and `3^r (α+1) ≡ 2^r (2^e·737 + 1) (mod 81)`
  (the necessary condition `Tau1SolvabilityIngredients.upper_mod81`);
* lower arm (`SL`): `r = 0` and, for `o ≥ 2`, `∃ h < 3, α+1 ≡ 2^e(1+18h)+1 (mod 27)`, for `o = 1`
  the mod-9 form `α+1 ≡ 2^e+1 (mod 9)`.
`SU N`, `SL N` sum over all words with at most `N` odd letters; the ranges `v, e < o+6` lose no
priced triple (`priced_lt`).

`level_eq` rewrites the level-`o` sum (`o ≥ 4`) as
`∑ r < 4, 3^-(r+o) ∑ t ≤ M o r, H r t · C(M o r - t + o - 3, o - 3)` with `M o r = log₂ 3^(r+o) - o - r`
and an `o`-independent table `H` built from `Tau1GapCount.T 3`.
-/

namespace CollatzConjecture.Tau1DPReduce

open Finset
open CollatzConjecture.Tau1SuffixResidue CollatzConjecture.Tau1GapCount
open CollatzConjecture.Tau1DPSumsCore (Priced)

instance (o v r e : ℕ) : Decidable (Priced o v r e) := by unfold Priced; infer_instance

/-- Condition (E). -/
def Eok (r e : ℕ) : Prop := r = 0 ∨ (r = 1 ∧ e % 2 = 0) ∨ (r = 2 ∧ e % 6 = 0) ∨ (r = 3 ∧ e % 18 = 6)

instance (r e : ℕ) : Decidable (Eok r e) := by unfold Eok; infer_instance

/-- Upper-arm solvability mod 81. -/
def SolU (r e : ℕ) (y : ZMod 81) : Prop := (3 : ZMod 81) ^ r * (y + 1) = 2 ^ r * (2 ^ e * 737 + 1)

instance (r e : ℕ) (y : ZMod 81) : Decidable (SolU r e y) := by unfold SolU; infer_instance

/-- Reduction `ZMod 81 → ZMod m` for `m ∣ 81`. -/
abbrev red (m : ℕ) (h : m ∣ 81) : ZMod 81 →+* ZMod m := ZMod.castHom h (ZMod m)

/-- Lower-arm solvability. -/
def SolL (o r e : ℕ) (y : ZMod 81) : Prop :=
  r = 0 ∧ ((2 ≤ o ∧ ∃ h : Fin 3, red 27 (by norm_num) (y + 1) = 2 ^ e * (1 + 18 * (h : ℕ)) + 1) ∨
    (o = 1 ∧ red 9 (by norm_num) (y + 1) = 2 ^ e + 1))

instance (o r e : ℕ) (y : ZMod 81) : Decidable (SolL o r e y) := by unfold SolL; infer_instance

/-- Weight of a counted upper triple. -/
noncomputable def termU (o v r e : ℕ) (y : ZMod 81) : ℚ :=
  if 2 ≤ o ∧ Priced o v r e ∧ Eok r e ∧ SolU r e y then (1 / 3) ^ (r + o) else 0

/-- Weight of a counted lower triple. -/
noncomputable def termL (o v r e : ℕ) (y : ZMod 81) : ℚ :=
  if Priced o v r e ∧ Eok r e ∧ SolL o r e y then (1 / 3) ^ (r + o) else 0

/-- Level-`o` sum of a term over all words with `o` odd letters, `r ≤ 3`. -/
noncomputable def level (term : ℕ → ℕ → ℕ → ℕ → ZMod 81 → ℚ) (o : ℕ) : ℚ :=
  ∑ v ∈ range (o + 6), ∑ g ∈ Finset.Nat.antidiagonalTuple (o + 1) v,
    ∑ r ∈ range 4, ∑ e ∈ range (o + 6), term o v r e (run 8 (word o g))

/-- Upper solvable weight over words with at most `N` odd letters. -/
noncomputable def SU (N : ℕ) : ℚ := ∑ o ∈ range (N + 1), level termU o

/-- Lower solvable weight over words with at most `N` odd letters. -/
noncomputable def SL (N : ℕ) : ℚ := ∑ o ∈ range (N + 1), level termL o

/-- The ranges `v, e < o + 6` contain every priced triple with `r ≤ 3`. -/
theorem priced_lt {o v r e : ℕ} (hp : Priced o v r e) (hr : r ≤ 3) : v + e < o + 6 := by
  unfold Priced at hp
  have h1 : (3 : ℕ) ^ (r + o) ≤ 3 ^ (o + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (3 : ℕ) ^ (o + 3) < 4 ^ (o + 3) := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h3 : (4 : ℕ) ^ (o + 3) = 2 ^ (2 * o + 6) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have : 2 ^ (o + v + r + e) < 2 ^ (2 * o + 6) := by omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
  omega

/-- `L o r = log₂ 3^(r+o)`, the largest `k` with `2^k < 3^(r+o)` (for `r + o ≥ 1`). -/
def L (o r : ℕ) : ℕ := Nat.log 2 (3 ^ (r + o))

/-- `M o r = L o r - o - r`: the largest priced value of `v + e`. -/
def M (o r : ℕ) : ℕ := L o r - o - r

theorem two_pow_ne_three_pow {k n : ℕ} (hn : 1 ≤ n) : (2 : ℕ) ^ k ≠ 3 ^ n := by
  intro h
  have h3 : (3 : ℕ) ^ n % 2 = 1 := Nat.pow_mod 3 n 2 ▸ by simp
  rcases k with _ | k
  · have : (3 : ℕ) ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simp at h; omega
  · rw [pow_succ] at h; omega

theorem priced_iff {o v r e : ℕ} (ho : 1 ≤ o) : Priced o v r e ↔ v + e ≤ M o r := by
  unfold Priced M L
  have hlog : r + o ≤ Nat.log 2 (3 ^ (r + o)) :=
    Nat.le_log_of_pow_le (by norm_num)
      (Nat.pow_le_pow_left (by norm_num) _)
  constructor
  · intro h
    have := Nat.le_log_of_pow_le (by norm_num) h.le
    omega
  · intro h
    have hle : 2 ^ (o + v + r + e) ≤ 3 ^ (r + o) :=
      Nat.pow_le_of_le_log (by positivity) (by omega)
    exact lt_of_le_of_ne hle (two_pow_ne_three_pow (by omega))

theorem inner_hockey (K Mx j c e : ℕ) (hK : Mx < K) :
    ∑ v ∈ range K, (if c ≤ v ∧ v + e ≤ Mx then ((v - c + j).choose j : ℚ) else 0)
      = if c + e ≤ Mx then ((Mx - (c + e) + j + 1).choose (j + 1) : ℚ) else 0 := by
  rw [← Finset.sum_filter]
  split_ifs with h
  · have hf : (range K).filter (fun v => c ≤ v ∧ v + e ≤ Mx) = Ico c (Mx - e + 1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hf, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    rw [show Mx - e + 1 - c = (Mx - (c + e)) + 1 by omega]
    exact_mod_cast (by rw [Nat.sum_range_add_choose] :
      ∑ i ∈ range (Mx - (c + e) + 1), (i + j).choose j = (Mx - (c + e) + j + 1).choose (j + 1))
  · have hf : (range K).filter (fun v => c ≤ v ∧ v + e ≤ Mx) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
    rw [hf, Finset.sum_empty]

/-- Triangular reindexing with the hockey stick:
`∑_{v+e ≤ M} ∑_{c ≤ v} C(v-c+j, j) J c e = ∑_{t ≤ M} (∑_{c ≤ t} J c (t-c)) C(M-t+j+1, j+1)`. -/
theorem triangle (K Mx j : ℕ) (hK : Mx < K) (J : ℕ → ℕ → ℚ) :
    ∑ v ∈ range K, ∑ e ∈ range K,
        (if v + e ≤ Mx then ∑ c ∈ range (v + 1), ((v - c + j).choose j : ℚ) * J c e else 0)
      = ∑ t ∈ range (Mx + 1),
          (∑ c ∈ range (t + 1), J c (t - c)) * ((Mx - t + j + 1).choose (j + 1) : ℚ) := by
  set B : ℕ → ℕ → ℚ := fun c e =>
    J c e * (if c + e ≤ Mx then ((Mx - (c + e) + j + 1).choose (j + 1) : ℚ) else 0) with hB
  have step1 : ∑ v ∈ range K, ∑ e ∈ range K,
      (if v + e ≤ Mx then ∑ c ∈ range (v + 1), ((v - c + j).choose j : ℚ) * J c e else 0)
        = ∑ c ∈ range K, ∑ e ∈ range K, B c e := by
    have h1 : ∀ v ∈ range K, ∀ e ∈ range K,
        (if v + e ≤ Mx then ∑ c ∈ range (v + 1), ((v - c + j).choose j : ℚ) * J c e else 0)
          = ∑ c ∈ range K,
              J c e * (if c ≤ v ∧ v + e ≤ Mx then ((v - c + j).choose j : ℚ) else 0) := by
      intro v hv e _
      rw [Finset.mem_range] at hv
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      split_ifs with h
      · have hf : (range K).filter (fun c => c ≤ v ∧ v + e ≤ Mx) = range (v + 1) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf]
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      · have hf : (range K).filter (fun c => c ≤ v ∧ v + e ≤ Mx) = ∅ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
            iff_false]; omega
        rw [hf, Finset.sum_empty]
    rw [Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun e he => h1 v hv e he]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, inner_hockey K Mx j c e hK]
  have step2 : ∑ t ∈ range (Mx + 1),
      (∑ c ∈ range (t + 1), J c (t - c)) * ((Mx - t + j + 1).choose (j + 1) : ℚ)
        = ∑ c ∈ range K, ∑ e ∈ range K, B c e := by
    have h2 : ∀ t ∈ range (Mx + 1),
        (∑ c ∈ range (t + 1), J c (t - c)) * ((Mx - t + j + 1).choose (j + 1) : ℚ)
          = ∑ c ∈ range K, ∑ e ∈ range K,
              if c + e = t then J c e * ((Mx - t + j + 1).choose (j + 1) : ℚ) else 0 := by
      intro t ht
      rw [Finset.mem_range] at ht
      rw [Finset.sum_mul]
      have h3 : ∀ c ∈ range K, (∑ e ∈ range K,
          if c + e = t then J c e * ((Mx - t + j + 1).choose (j + 1) : ℚ) else 0)
            = if c ≤ t then J c (t - c) * ((Mx - t + j + 1).choose (j + 1) : ℚ) else 0 := by
        intro c _
        split_ifs with hct
        · rw [Finset.sum_eq_single (t - c)]
          · simp only [show c + (t - c) = t by omega, ↓reduceIte]
          · intro e _ he; simp only [show c + e ≠ t by omega, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · exact Finset.sum_eq_zero fun e _ => by simp only [show c + e ≠ t by omega, ↓reduceIte]
      rw [Finset.sum_congr rfl h3, ← Finset.sum_filter]
      congr 1
      ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq, hB]
    simp only [Finset.mem_range]
    split_ifs <;> first | rfl | omega | simp
  rw [step1, step2]

theorem L_lt (o r : ℕ) (hr : r ≤ 3) : L o r < 2 * o + 6 := by
  unfold L
  have h1 : (3 : ℕ) ^ (r + o) < 2 ^ (2 * o + 6) := by
    have a1 : (3 : ℕ) ^ (r + o) ≤ 3 ^ (o + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : (3 : ℕ) ^ (o + 3) < 4 ^ (o + 3) := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have a3 : (4 : ℕ) ^ (o + 3) = 2 ^ (2 * o + 6) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    omega
  exact Nat.log_lt_of_lt_pow (by positivity) h1

theorem M_lt (o r : ℕ) (hr : r ≤ 3) : M o r < o + 6 := by
  have := L_lt o r hr; unfold M; omega

/-- Generic last-gap table for a solvability predicate `P r e y`. -/
def J (P : ℕ → ℕ → ZMod 81 → Prop) [∀ r e y, Decidable (P r e y)] (r c e : ℕ) : ℕ :=
  ∑ y : ZMod 81, T 3 c y * if P r e (y + 27 * 41 ^ (c + 4)) then 1 else 0

/-- **Level formula** (`o ≥ 4`), for any term of the form
`[Priced ∧ P r e α] · 3^-(r+o)`. -/
theorem level_eq_generic (o : ℕ) (ho : 4 ≤ o) (P : ℕ → ℕ → ZMod 81 → Prop)
    [∀ r e y, Decidable (P r e y)] (term : ℕ → ℕ → ℕ → ℕ → ZMod 81 → ℚ)
    (hterm : ∀ v r e y, term o v r e y = if Priced o v r e ∧ P r e y then (1 / 3) ^ (r + o) else 0) :
    level term o = ∑ r ∈ range 4, (1 / 3 : ℚ) ^ (r + o) *
      ∑ t ∈ range (M o r + 1), ((∑ c ∈ range (t + 1), J P r c (t - c) : ℕ) : ℚ) *
        ((M o r - t + (o - 4) + 1).choose (o - 4 + 1) : ℚ) := by
  unfold level
  -- move the word sum innermost
  have hmove : ∀ v ∈ range (o + 6),
      ∑ g ∈ Finset.Nat.antidiagonalTuple (o + 1) v,
          ∑ r ∈ range 4, ∑ e ∈ range (o + 6), term o v r e (run 8 (word o g))
        = ∑ r ∈ range 4, ∑ e ∈ range (o + 6),
            if v + e ≤ M o r then (1 / 3 : ℚ) ^ (r + o) *
              ∑ c ∈ range (v + 1), ((v - c + (o - 4)).choose (o - 4) : ℚ) * (J P r c e : ℚ)
            else 0 := by
    intro v _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sum_word_eq (term o v r e) o v ho]
    simp_rw [hterm, ← priced_iff (by omega : 1 ≤ o)]
    by_cases hp : Priced o v r e
    · simp only [hp, true_and, ↓reduceIte, J, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    · simp only [hp, false_and, ↓reduceIte, Finset.sum_const_zero, smul_zero]
  rw [Finset.sum_congr rfl hmove, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  have hK := M_lt o r (by omega)
  push_cast
  rw [← triangle (o + 6) (M o r) (o - 4) hK (fun c e => (J P r c e : ℚ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_ite, mul_zero]

/-- Upper-arm predicate. -/
def PU (r e : ℕ) (y : ZMod 81) : Prop := Eok r e ∧ SolU r e y
/-- Lower-arm predicate (for `o ≥ 2` the lower condition is the `o = 2` one). -/
def PL (r e : ℕ) (y : ZMod 81) : Prop := Eok r e ∧ SolL 2 r e y

instance (r e : ℕ) (y : ZMod 81) : Decidable (PU r e y) := by unfold PU; infer_instance
instance (r e : ℕ) (y : ZMod 81) : Decidable (PL r e y) := by unfold PL; infer_instance

/-- The one-dimensional table `H P r t = ∑ c + e = t, J P r c e`. -/
def H (P : ℕ → ℕ → ZMod 81 → Prop) [∀ r e y, Decidable (P r e y)] (r t : ℕ) : ℕ :=
  ∑ c ∈ range (t + 1), J P r c (t - c)

/-- The closed form of a level: `∑ r < 4, 3^-(r+o) ∑ t ≤ M, H r t · C(M - t + o - 3, o - 3)`. -/
noncomputable def levelForm (P : ℕ → ℕ → ZMod 81 → Prop) [∀ r e y, Decidable (P r e y)]
    (o : ℕ) : ℚ :=
  ∑ r ∈ range 4, (1 / 3 : ℚ) ^ (r + o) *
    ∑ t ∈ range (M o r + 1), (H P r t : ℚ) * ((M o r - t + (o - 4) + 1).choose (o - 4 + 1) : ℚ)

theorem levelU_eq (o : ℕ) (ho : 4 ≤ o) : level termU o = levelForm PU o := by
  rw [level_eq_generic o ho PU termU]
  · rfl
  · intro v r e y
    simp only [termU, PU, show 2 ≤ o by omega, true_and]
    congr 1

theorem solL_iff {o : ℕ} (ho : 2 ≤ o) (r e : ℕ) (y : ZMod 81) : SolL o r e y ↔ SolL 2 r e y := by
  unfold SolL
  constructor
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inl ⟨le_rfl, h.2⟩⟩
    · omega
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inl ⟨ho, h.2⟩⟩
    · omega

theorem levelL_eq (o : ℕ) (ho : 4 ≤ o) : level termL o = levelForm PL o := by
  rw [level_eq_generic o ho PL termL]
  · rfl
  · intro v r e y
    simp only [termL, PL, solL_iff (show 2 ≤ o by omega)]
    congr 1

/-- No word with at most three odd letters is counted (finite check). -/
theorem term_small_zero : ∀ o ∈ range 4, ∀ v ∈ range (o + 6),
    ∀ g ∈ Finset.Nat.antidiagonalTuple (o + 1) v, ∀ r ∈ range 4, ∀ e ∈ range (o + 6),
      ¬ (Priced o v r e ∧ Eok r e ∧ (2 ≤ o ∧ SolU r e (run 8 (word o g)) ∨
          SolL o r e (run 8 (word o g)))) := by
  decide +kernel

theorem levelU_small {o : ℕ} (ho : o < 4) : level termU o = 0 := by
  unfold level
  refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun g hg =>
    Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun e he => ?_
  unfold termU
  split_ifs with h
  · exact absurd ⟨h.2.1, h.2.2.1, Or.inl ⟨h.1, h.2.2.2⟩⟩
      (term_small_zero o (Finset.mem_range.2 ho) v hv g hg r hr e he)
  · rfl

theorem levelL_small {o : ℕ} (ho : o < 4) : level termL o = 0 := by
  unfold level
  refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun g hg =>
    Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun e he => ?_
  unfold termL
  split_ifs with h
  · exact absurd ⟨h.1, h.2.1, Or.inr h.2.2⟩
      (term_small_zero o (Finset.mem_range.2 ho) v hv g hg r hr e he)
  · rfl

/-- `SU N` as a sum of closed-form levels. -/
theorem SU_eq (N : ℕ) : SU N = ∑ o ∈ range (N + 1), if o < 4 then 0 else levelForm PU o := by
  unfold SU
  refine Finset.sum_congr rfl fun o _ => ?_
  split_ifs with h
  · exact levelU_small h
  · exact levelU_eq o (by omega)

/-- `SL N` as a sum of closed-form levels. -/
theorem SL_eq (N : ℕ) : SL N = ∑ o ∈ range (N + 1), if o < 4 then 0 else levelForm PL o := by
  unfold SL
  refine Finset.sum_congr rfl fun o _ => ?_
  split_ifs with h
  · exact levelL_small h
  · exact levelL_eq o (by omega)

end CollatzConjecture.Tau1DPReduce
