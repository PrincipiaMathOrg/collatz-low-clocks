import Mathlib

/-! # B_k certificate statements: prefix bound at k ≤ 36 cannot exclude a triple at s = 59

Formalizes the certificate statements of n-9d004c5871 (findings). Definitions are
self-contained over `ℚ`/`ℕ`/`ZMod`: for a word `e : ℕ → ℕ` (the exponents `e_r`),
the prefix excess is `∑_{r<k} (2^{e_r} - 2^r)/3^r`, the prefix deficit is
`∑_{r<k} (2^{emax_r} - 2^{e_r})/3^r` where `emax_r = ⌊r·log₂3⌋` (tabulated for
`r ≤ 36`), and `Ssum e k = ∑_{r<k} 3^{k-1-r}·2^{e_r}` with pattern offsets taken
in `ZMod (2^k)` against `step = 4·3^k`. `Bk k` itself is *not* defined here: it
is kept abstract (`B : ℕ → ℚ` with the hypothesis that `B k` is at most the cost
of every pattern triple), because the exact `Bk` for `31 ≤ k ≤ 59` is a DP
computation (52,953,704 states at k = 30) that is not formalized; the DP lower
certificate for `Bk 30` enters as the explicit hypothesis `hlower` below.

Proved unconditionally: prefix excess/deficit monotonicity in `k`; the pattern
restriction lemma (a triple at `k+1` restricts to `k`, via
`Ssum e (k+1) = 3·Ssum e k + 2^{e_k}`, `2^{e_k} = 0` in `ZMod (2^k)`, and `3` a
unit mod `2^k`); the explicit words of n-9d004c5871 at `k = 30..36` are pattern
triples (kernel `decide`) with the exact costs listed there (kernel `decide` on
the common-denominator integer numerators); hence `AttainLe k C36` for all
`k ≤ 36`, where `C36 = 3.651535263601… < Δ(59) = 3.898721209813`. So no prefix
bound at `k ≤ 36` can exclude a triple at `s = 59`. The equality
`Bk 30 = 245979286322744/68630377364883` is proved conditional on the DP lower
certificate (`hlower`), whose finite unattainability input
(`89 ∉ attained classes mod 256`) is itself kernel-checked here.

Connection to Collatz: this controls suffix-side G multiplicity only. The chain
EQ ⇒ N0 = o(3^M) ⇒ residual step ⇒ StepOnS ⇒ ReachesOne ⇒ noDivergentOrbit /
noNontrivialCycle is *not* advanced at its unproved links: whether some
`37 ≤ k ≤ 59` excludes `s = 59` (equivalently `Bk > Δ(59)`) or an exact triple
at `s = 59` exists remains open, as do the `x_π` vs `E_{s,j}`/saturation link,
EQ, the residual step, both row-314 callbacks and ChartAsk. Collatz is not
proved or close. -/

namespace CollatzConjecture.BkCertificate

open scoped BigOperators

/-- Maximal exponents `emax_r = ⌊r·log₂3⌋`, tabulated for `r ≤ 36`. -/
def emaxTab : List ℕ :=
  [0, 1, 3, 4, 6, 7, 9, 11, 12, 14, 15, 17, 19, 20, 22, 23, 25, 26, 28, 30, 31,
   33, 34, 36, 38, 39, 41, 42, 44, 45, 47, 49, 50, 52, 53, 55, 57]

/-- `emax_r = ⌊r·log₂3⌋` for `r ≤ 36` (table), extended by `r` afterwards. -/
def emaxOf (r : ℕ) : ℕ := if r < 37 then emaxTab.getD r 0 else r

/-- Prefix excess `∑_{r<k} (2^{e_r} - 2^r)/3^r` over `ℚ`. -/
def excessOf (e : ℕ → ℕ) (k : ℕ) : ℚ :=
  ((List.range k).map fun r => ((2 ^ e r : ℚ) - 2 ^ r) / 3 ^ r).sum

/-- Prefix deficit `∑_{r<k} (2^{emax_r} - 2^{e_r})/3^r` over `ℚ`. -/
def deficitOf (e : ℕ → ℕ) (k : ℕ) : ℚ :=
  ((List.range k).map fun r => ((2 ^ emaxOf r : ℚ) - 2 ^ e r) / 3 ^ r).sum

/-- Integer class sum `S e k = ∑_{r<k} 3^{k-1-r}·2^{e_r}` (before reduction mod `2^k`). -/
def Ssum (e : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun r => 3 ^ (k - 1 - r) * 2 ^ e r).sum

/-- Pattern triple at level `k`: offsets `2·step` and `3·step` in `ZMod (2^k)`,
where `step = 4·3^k`. -/
def Triple (k : ℕ) (e0 e1 e2 : ℕ → ℕ) : Prop :=
  (Ssum e1 k : ZMod (2 ^ k)) = (Ssum e0 k : ZMod (2 ^ k)) + ((2 * (4 * 3 ^ k) : ℕ) : ZMod (2 ^ k)) ∧
  (Ssum e2 k : ZMod (2 ^ k)) = (Ssum e0 k : ZMod (2 ^ k)) + ((3 * (4 * 3 ^ k) : ℕ) : ZMod (2 ^ k))

/-- `AttainLe k C`: some pattern triple at level `k` (with `e_r ≥ r` throughout)
has `excess(w0) + deficit(w2) ≤ C`. -/
def AttainLe (k : ℕ) (C : ℚ) : Prop :=
  ∃ e0 e1 e2 : ℕ → ℕ, (∀ r, r ≤ e0 r) ∧ (∀ r, r ≤ e1 r) ∧ (∀ r, r ≤ e2 r) ∧
    (∀ r, e2 r ≤ emaxOf r) ∧
    Triple k e0 e1 e2 ∧ excessOf e0 k + deficitOf e2 k ≤ C

/-- Exact cost at `k = 36` of the words of n-9d004c5871:
`3.6515352636012186…`, the largest of the `k = 30..36` costs. -/
def C36 : ℚ := 60897317073817384 / 16677181699666569

/-- `Δ(59) = 3.898721209813` as an exact rational. -/
def delta59 : ℚ := 3898721209813 / 1000000000000

/-- Exact value of `Bk 30` from n-9d004c5871: `245979286322744/68630377364883`. -/
def B30frac : ℚ := 245979286322744 / 68630377364883

/-- Attained length-30 prefix classes mod 256 (n-9d004c5871 §2c). -/
def attained256 : List ℕ :=
  [9, 17, 25, 57, 61, 73, 81, 105, 121, 125, 145, 153, 157, 177, 185, 201, 217, 249, 253]

/-- Deficit word increments `d_r` of `w0` for `r = 0..20` (n-9d004c5871 §1). -/
def d0tab : List ℕ := [0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 4, 5, 5, 5, 7, 7, 7, 7]

/-- Deficit word increments `d_r` of `w1` for `r = 0..17` (n-9d004c5871 §1). -/
def d1tab : List ℕ := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 4, 4, 6, 7, 7, 8, 8]

/-- Word `w0` at level `k`: `r + d_r`, with `d = 9` for `r ≥ 21`,
and `d = 10` for `r ≥ 25` when `k = 35, 36`. -/
def word0 (k r : ℕ) : ℕ :=
  r + (if r ≤ 20 then d0tab.getD r 0 else if 25 ≤ r ∧ 35 ≤ k then 10 else 9)

/-- Word `w1` at level `k`: `r + d_r`, `d = 9` for `r = 18,19,20`, then
`d = 10` (`k=31`), `d = 11` (`k=32,33`), `d = 11` at `r = 21`, `d = 12` after. -/
def word1 (k r : ℕ) : ℕ :=
  r + (if r ≤ 17 then d1tab.getD r 0
       else if r ≤ 20 then 9
       else if k = 31 then 10
       else if k = 32 ∨ k = 33 then 11
       else if r = 21 then 11 else 12)

/-- Word `w2`: maximal `emax_r` except `emax_r - 1` at `r = 4, 5, 6`. -/
def word2 (r : ℕ) : ℕ :=
  emaxOf r - (if r = 4 ∨ r = 5 ∨ r = 6 then 1 else 0)

theorem word0_ge (k r : ℕ) : r ≤ word0 k r := Nat.le_add_right r _

theorem word1_ge (k r : ℕ) : r ≤ word1 k r := Nat.le_add_right r _

/-- `word2 r ≤ emaxOf r` for all `r`. -/
theorem word2_le_emax (r : ℕ) : word2 r ≤ emaxOf r := Nat.sub_le _ _

/-- `r ≤ word2 r` for `r < 37`, by kernel computation on the table. -/
theorem word2_ge_of_lt37 : ∀ r < 37, r ≤ word2 r := by decide

/-- `r ≤ word2 r` for all `r`. -/
theorem word2_ge : ∀ r, r ≤ word2 r := by
  intro r
  by_cases hr : r < 37
  · exact word2_ge_of_lt37 r hr
  · have h1 : emaxOf r = r := by simp [emaxOf, hr]
    have h2 : ¬ (r = 4 ∨ r = 5 ∨ r = 6) := by omega
    simp [word2, h1, h2]

/-- Helper: factoring a constant out of a list sum over `ℕ`. -/
theorem listSum_map_mul_left_nat {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_add]

theorem Ssum_succ (e : ℕ → ℕ) (k : ℕ) :
    Ssum e (k + 1) = 3 * Ssum e k + 2 ^ e k := by
  unfold Ssum
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hmap : (List.range k).map (fun r => 3 ^ (k + 1 - 1 - r) * 2 ^ e r)
      = (List.range k).map (fun r => 3 * (3 ^ (k - 1 - r) * 2 ^ e r)) := by
    apply List.map_congr_left
    intro r hr
    rw [List.mem_range] at hr
    have h1 : k + 1 - 1 - r = (k - 1 - r) + 1 := by omega
    rw [h1, pow_succ]
    ring
  rw [hmap, listSum_map_mul_left_nat]
  have hlast : 3 ^ (k + 1 - 1 - k) * 2 ^ e k = 2 ^ e k := by simp
  rw [hlast]

theorem excessOf_succ (e : ℕ → ℕ) (k : ℕ) :
    excessOf e (k + 1) = excessOf e k + ((2 ^ e k : ℚ) - 2 ^ k) / 3 ^ k := by
  unfold excessOf
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem deficitOf_succ (e : ℕ → ℕ) (k : ℕ) :
    deficitOf e (k + 1) = deficitOf e k + ((2 ^ emaxOf k : ℚ) - 2 ^ e k) / 3 ^ k := by
  unfold deficitOf
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

/-- Prefix excess is nondecreasing in `k` when `e_r ≥ r` throughout. -/
theorem excessOf_mono {e : ℕ → ℕ} (he : ∀ r, r ≤ e r) :
    ∀ {k K : ℕ}, k ≤ K → excessOf e k ≤ excessOf e K := by
  intro k K hk
  induction K, hk using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
      rw [excessOf_succ]
      have hterm : (0 : ℚ) ≤ ((2 ^ e m : ℚ) - 2 ^ m) / 3 ^ m := by
        apply div_nonneg _ (by positivity)
        have h : (2 : ℚ) ^ m ≤ 2 ^ e m :=
          pow_le_pow_right₀ (by norm_num) (he m)
        linarith
      linarith

/-- Prefix deficit is nondecreasing in `k` when `e_r ≤ emax_r` throughout. -/
theorem deficitOf_mono {e : ℕ → ℕ} (he : ∀ r, e r ≤ emaxOf r) :
    ∀ {k K : ℕ}, k ≤ K → deficitOf e k ≤ deficitOf e K := by
  intro k K hk
  induction K, hk using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
      rw [deficitOf_succ]
      have hterm : (0 : ℚ) ≤ ((2 ^ emaxOf m : ℚ) - 2 ^ e m) / 3 ^ m := by
        apply div_nonneg _ (by positivity)
        have h : (2 : ℚ) ^ e m ≤ 2 ^ emaxOf m :=
          pow_le_pow_right₀ (by norm_num) (he m)
        linarith
      linarith

/-- The factor `3` is a unit in `ZMod (2^k)`, since `gcd(3, 2^k) = 1`. -/
theorem three_isUnit (k : ℕ) : IsUnit (3 : ZMod (2 ^ k)) := by
  letI : NeZero (2 ^ k : ℕ) := ⟨pow_ne_zero k (by norm_num)⟩
  have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
  simpa using (ZMod.unitOfCoprime 3 hcop).isUnit

/-- Pattern restriction: a triple at `k+1` restricts to a triple at `k`.
Uses `Ssum e (k+1) = 3·Ssum e k + 2^{e_k}`, `2^{e_k} = 0` in `ZMod (2^k)`
(because `e_k ≥ k`), and cancellation of the unit `3` mod `2^k`. -/
theorem triple_restrict {k : ℕ} {e0 e1 e2 : ℕ → ℕ}
    (h0 : k ≤ e0 k) (h1 : k ≤ e1 k) (h2 : k ≤ e2 k)
    (h : Triple (k + 1) e0 e1 e2) : Triple k e0 e1 e2 := by
  letI : NeZero (2 ^ k : ℕ) := ⟨pow_ne_zero k (by norm_num)⟩
  obtain ⟨ha, hb⟩ := h
  have hdvd : (2 ^ k : ℕ) ∣ 2 ^ (k + 1) := pow_dvd_pow 2 (Nat.le_succ k)
  let φ := ZMod.castHom hdvd (ZMod (2 ^ k))
  have key : ∀ e : ℕ → ℕ, k ≤ e k →
      ((Ssum e (k + 1) : ℕ) : ZMod (2 ^ k)) = 3 * ((Ssum e k : ℕ) : ZMod (2 ^ k)) := by
    intro e he
    rw [Ssum_succ]
    push_cast
    have hz : (2 : ZMod (2 ^ k)) ^ e k = 0 := by
      obtain ⟨t, ht⟩ : ∃ t, e k = k + t := ⟨e k - k, by omega⟩
      rw [ht, pow_add]
      have h2k : (2 : ZMod (2 ^ k)) ^ k = 0 := by
        have hc : ((2 ^ k : ℕ) : ZMod (2 ^ k)) = 0 := ZMod.natCast_self (2 ^ k)
        push_cast at hc
        exact hc
      rw [h2k, zero_mul]
    rw [hz, add_zero]
  have step3 : ∀ c : ℕ, ((c * (4 * 3 ^ (k + 1)) : ℕ) : ZMod (2 ^ k))
      = 3 * ((c * (4 * 3 ^ k) : ℕ) : ZMod (2 ^ k)) := by
    intro c
    push_cast
    rw [pow_succ]
    ring
  have cancel3 : ∀ x y : ZMod (2 ^ k), (3 : ZMod (2 ^ k)) * x = 3 * y → x = y :=
    fun x y hxy => (three_isUnit k).mul_left_cancel hxy
  constructor
  · have hφ := congrArg φ ha
    simp only [map_add, map_natCast] at hφ
    rw [key e1 h1, key e0 h0, step3 2] at hφ
    apply cancel3
    rw [hφ]
    ring
  · have hφ := congrArg φ hb
    simp only [map_add, map_natCast] at hφ
    rw [key e2 h2, key e0 h0, step3 3] at hφ
    apply cancel3
    rw [hφ]
    ring

/-- `AttainLe` passes from `k+1` down to `k` (restriction + cost monotonicity). -/
theorem attainLe_succ_down {k : ℕ} {C : ℚ} (h : AttainLe (k + 1) C) :
    AttainLe k C := by
  obtain ⟨e0, e1, e2, h0, h1, h2, h2le, hT, hcost⟩ := h
  refine ⟨e0, e1, e2, h0, h1, h2, h2le,
    triple_restrict (h0 k) (h1 k) (h2 k) hT, ?_⟩
  have hex := excessOf_mono h0 (Nat.le_succ k)
  have hdf := deficitOf_mono h2le (Nat.le_succ k)
  linarith

/-- `AttainLe` at `36` descends to every `k ≤ 36`. -/
theorem attainLe_down36 {C : ℚ} (h36 : AttainLe 36 C) :
    ∀ k ≤ 36, AttainLe k C := by
  have key : ∀ d ≤ 36, AttainLe (36 - d) C := by
    intro d
    induction d with
    | zero => intro _; simpa using h36
    | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have heq : 36 - d = (36 - (d + 1)) + 1 := by omega
        rw [heq] at h1
        exact attainLe_succ_down h1
  intro k hk
  have h := key (36 - k) (by omega)
  have heq : 36 - (36 - k) = k := by omega
  rwa [heq] at h

/-- Common-denominator integer numerator of `excessOf e k`: `3^{k-1} · excessOf e k`. -/
def exNum (e : ℕ → ℕ) (k : ℕ) : ℤ :=
  ((List.range k).map fun r => (2 ^ e r - 2 ^ r : ℤ) * 3 ^ (k - 1 - r)).sum

/-- Common-denominator integer numerator of `deficitOf e k`: `3^{k-1} · deficitOf e k`. -/
def dfNum (e : ℕ → ℕ) (k : ℕ) : ℤ :=
  ((List.range k).map fun r => (2 ^ emaxOf r - 2 ^ e r : ℤ) * 3 ^ (k - 1 - r)).sum

/-- Helper: factoring a constant out of a list sum over `ℤ`. -/
theorem listSum_map_mul_left_int {α : Type*} (l : List α) (f : α → ℤ) (c : ℤ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

theorem exNum_succ (e : ℕ → ℕ) (k : ℕ) :
    exNum e (k + 1) = 3 * exNum e k + (2 ^ e k - 2 ^ k : ℤ) := by
  unfold exNum
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hmap : (List.range k).map (fun r => (2 ^ e r - 2 ^ r : ℤ) * 3 ^ (k + 1 - 1 - r))
      = (List.range k).map (fun r => 3 * ((2 ^ e r - 2 ^ r : ℤ) * 3 ^ (k - 1 - r))) := by
    apply List.map_congr_left
    intro r hr
    rw [List.mem_range] at hr
    have h1 : k + 1 - 1 - r = (k - 1 - r) + 1 := by omega
    rw [h1, pow_succ]
    ring
  rw [hmap, listSum_map_mul_left_int]
  have hlast : (2 ^ e k - 2 ^ k : ℤ) * 3 ^ (k + 1 - 1 - k) = (2 ^ e k - 2 ^ k : ℤ) := by simp
  rw [hlast]

theorem dfNum_succ (e : ℕ → ℕ) (k : ℕ) :
    dfNum e (k + 1) = 3 * dfNum e k + (2 ^ emaxOf k - 2 ^ e k : ℤ) := by
  unfold dfNum
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hmap : (List.range k).map (fun r => (2 ^ emaxOf r - 2 ^ e r : ℤ) * 3 ^ (k + 1 - 1 - r))
      = (List.range k).map (fun r => 3 * ((2 ^ emaxOf r - 2 ^ e r : ℤ) * 3 ^ (k - 1 - r))) := by
    apply List.map_congr_left
    intro r hr
    rw [List.mem_range] at hr
    have h1 : k + 1 - 1 - r = (k - 1 - r) + 1 := by omega
    rw [h1, pow_succ]
    ring
  rw [hmap, listSum_map_mul_left_int]
  have hlast : (2 ^ emaxOf k - 2 ^ e k : ℤ) * 3 ^ (k + 1 - 1 - k)
      = (2 ^ emaxOf k - 2 ^ e k : ℤ) := by simp
  rw [hlast]

/-- `excessOf e (k+1) = exNum e (k+1) / 3^k`. -/
theorem excessOf_eq_div (e : ℕ → ℕ) :
    ∀ k, excessOf e (k + 1) = (exNum e (k + 1) : ℚ) / 3 ^ k := by
  intro k
  induction k with
  | zero => norm_num [excessOf, exNum]
  | succ k ih =>
      rw [excessOf_succ, ih, exNum_succ e (k + 1)]
      push_cast
      rw [pow_succ]
      have h3 : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have h3' : (3 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring

/-- `deficitOf e (k+1) = dfNum e (k+1) / 3^k`. -/
theorem deficitOf_eq_div (e : ℕ → ℕ) :
    ∀ k, deficitOf e (k + 1) = (dfNum e (k + 1) : ℚ) / 3 ^ k := by
  intro k
  induction k with
  | zero => norm_num [deficitOf, dfNum]
  | succ k ih =>
      rw [deficitOf_succ, ih, dfNum_succ e (k + 1)]
      push_cast
      rw [pow_succ]
      have h3 : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have h3' : (3 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp

/-- Cost from integer numerators: if `exNum + dfNum = N` and `N/3^{k-1} = C`,
then `excessOf + deficitOf = C`. -/
theorem cost_eq_of_num {e : ℕ → ℕ} {k : ℕ} {N : ℤ} {C : ℚ}
    (hk : 1 ≤ k) (hnum : exNum e k + dfNum word2 k = N)
    (hC : (N : ℚ) / 3 ^ (k - 1) = C) :
    excessOf e k + deficitOf word2 k = C := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [excessOf_eq_div, deficitOf_eq_div, ← add_div, ← Int.cast_add, hnum]
  simpa using hC

/-- The words of n-9d004c5871 form a pattern triple at `k = 30` (kernel `decide`). -/
theorem triple30 : Triple 30 (word0 30) (word1 30) word2 := by unfold Triple; decide

/-- The words of n-9d004c5871 form a pattern triple at `k = 31` (kernel `decide`). -/
theorem triple31 : Triple 31 (word0 31) (word1 31) word2 := by unfold Triple; decide

/-- The words of n-9d004c5871 form a pattern triple at `k = 32` (kernel `decide`). -/
theorem triple32 : Triple 32 (word0 32) (word1 32) word2 := by unfold Triple; decide

/-- The words of n-9d004c5871 form a pattern triple at `k = 33` (kernel `decide`). -/
theorem triple33 : Triple 33 (word0 33) (word1 33) word2 := by unfold Triple; decide

/-- The words of n-9d004c5871 form a pattern triple at `k = 34` (kernel `decide`). -/
theorem triple34 : Triple 34 (word0 34) (word1 34) word2 := by unfold Triple; decide

/-- The words of n-9d004c5871 form a pattern triple at `k = 35` (kernel `decide`). -/
theorem triple35 : Triple 35 (word0 35) (word1 35) word2 := by unfold Triple; decide

/-- The words of n-9d004c5871 form a pattern triple at `k = 36` (kernel `decide`). -/
theorem triple36 : Triple 36 (word0 36) (word1 36) word2 := by unfold Triple; decide

/-- Exact cost at `k = 30`: the fraction `Bk 30` of n-9d004c5871. -/
theorem cost30 : excessOf (word0 30) 30 + deficitOf word2 30 = B30frac :=
  cost_eq_of_num (e := word0 30) (k := 30) (N := 245979286322744)
    (by norm_num) (by decide) (by norm_num [B30frac])

/-- Exact cost at `k = 31`: `3.586781681791…`. -/
theorem cost31 : excessOf (word0 31) 31 + deficitOf word2 31
    = 738486541040296 / 205891132094649 :=
  cost_eq_of_num (e := word0 31) (k := 31) (N := 738486541040296)
    (by norm_num) (by decide) (by norm_num)

/-- Exact cost at `k = 32`: `3.588558290838…`. -/
theorem cost32 : excessOf (word0 32) 32 + deficitOf word2 32
    = 2216556987265016 / 617673396283947 :=
  cost_eq_of_num (e := word0 32) (k := 32) (N := 2216556987265016)
    (by norm_num) (by decide) (by norm_num)

/-- Exact cost at `k = 33`: `3.589742696870…`. -/
theorem cost33 : excessOf (word0 33) 33 + deficitOf word2 33
    = 6651865690083304 / 1853020188851841 :=
  cost_eq_of_num (e := word0 33) (k := 33) (N := 6651865690083304)
    (by norm_num) (by decide) (by norm_num)

/-- Exact cost at `k = 34`: `3.590532300891…`. -/
theorem cost34 : excessOf (word0 34) 34 + deficitOf word2 34
    = 19959986526826424 / 5559060566555523 :=
  cost_eq_of_num (e := word0 34) (k := 34) (N := 19959986526826424)
    (by norm_num) (by decide) (by norm_num)

/-- Exact cost at `k = 35`: `3.650832706599…`. -/
theorem cost35 : excessOf (word0 35) 35 + deficitOf word2 35
    = 20295200134344632 / 5559060566555523 :=
  cost_eq_of_num (e := word0 35) (k := 35) (N := 60885600403033896)
    (by norm_num) (by decide) (by norm_num)

/-- Exact cost at `k = 36`: `C36 = 3.6515352636012186…`. -/
theorem cost36 : excessOf (word0 36) 36 + deficitOf word2 36 = C36 :=
  cost_eq_of_num (e := word0 36) (k := 36) (N := 182691951221452152)
    (by norm_num) (by decide) (by norm_num [C36])

/-- `C36 < Δ(59)`. -/
theorem c36_lt_delta59 : C36 < delta59 := by norm_num [C36, delta59]

/-- `Bk 30`'s exact fraction is below `Δ(59)`. -/
theorem b30frac_lt_delta59 : B30frac < delta59 := by norm_num [B30frac, delta59]

/-- The middle-class residue `89 mod 256` of the DP candidates is not attained
(n-9d004c5871 §2c); kernel `decide` on the enumerated attained list. -/
theorem attained89_not_mem : 89 ∉ attained256 := by decide

/-- `AttainLe 36 C36`, from the explicit words at `k = 36`. -/
theorem attain36 : AttainLe 36 C36 :=
  ⟨word0 36, word1 36, word2, word0_ge 36, word1_ge 36, word2_ge, word2_le_emax,
    triple36, le_of_eq cost36⟩

/-- Every `k ≤ 36` attains cost `≤ C36 < Δ(59)`. -/
theorem attainLe_all_le36 : ∀ k ≤ 36, AttainLe k C36 :=
  attainLe_down36 attain36

/-- `Bk 30 = B30frac`, conditional on the DP lower certificate `hlower`:
the exact statement of n-9d004c5871 §2 (466 candidates; the 465 others have
middle classes `≡ 89 mod 256`, unattainable by `attained89_not_mem` and the
enumeration of prefixes `r < 8`). The DP enumeration itself (52,953,704 states)
is not formalized; `hlower` is exactly its output. The upper bound is the
proved word cost `cost30`. -/
theorem b30_eq_of_dpCert {B : ℕ → ℚ}
    (hB : ∀ k e0 e1 e2, (∀ r, r ≤ e0 r) → (∀ r, r ≤ e1 r) → (∀ r, r ≤ e2 r) →
      (∀ r, e2 r ≤ emaxOf r) → Triple k e0 e1 e2 →
      B k ≤ excessOf e0 k + deficitOf e2 k)
    (hlower : B30frac ≤ B 30) : B 30 = B30frac := by
  apply le_antisymm _ hlower
  have h := hB 30 _ _ _ (word0_ge 30) (word1_ge 30) word2_ge word2_le_emax triple30
  rwa [cost30] at h

/-- The prefix bound at any `k ≤ 36` cannot exclude a triple at `s = 59`:
for abstract `Bk` (nondecreasing, at most every triple's cost),
`Bk k < Δ(59)` for all `k ≤ 36`. -/
theorem prefix36_cannot_exclude {B : ℕ → ℚ}
    (hB : ∀ k e0 e1 e2, (∀ r, r ≤ e0 r) → (∀ r, r ≤ e1 r) → (∀ r, r ≤ e2 r) →
      (∀ r, e2 r ≤ emaxOf r) → Triple k e0 e1 e2 →
      B k ≤ excessOf e0 k + deficitOf e2 k)
    (hmono : ∀ k, B k ≤ B (k + 1)) :
    ∀ k ≤ 36, B k < delta59 := by
  have h36 : B 36 ≤ C36 := by
    have h := hB 36 _ _ _ (word0_ge 36) (word1_ge 36) word2_ge word2_le_emax triple36
    rwa [cost36] at h
  intro k hk
  have hmono' : ∀ {j : ℕ}, k ≤ j → B k ≤ B j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_refl _
    | succ m _ ih => exact le_trans ih (hmono m)
  exact lt_of_le_of_lt (le_trans (hmono' hk) h36) c36_lt_delta59

end CollatzConjecture.BkCertificate
