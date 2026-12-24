import Mathlib

/-!
# Normalized gate gain / short-clock reduction (abstract core)

Part `lean-cf2ca5bf1e42`, from note `n-a14a479b96`.  Abstract
rational-word core of the uniform gate-gain lemma for the v2=9 Book
route to `Q(B)`, toward `noDivergentOrbit`/`noNontrivialCycle`:

* Initial intercept bound `β₀ ≤ 1/9` in both orientations
  (forward `β₀ = -1 - 9K/3^u`, backward `β₀ = (1 - K/3^u)/9`, `K ≥ 0`).
* Word bound: evolving `β` by `β ↦ β/2` on even letters and
  `β ↦ (3β+1)/2` on odd letters preserves
  `β ≤ (10/9)(3/2)^o - 1`, where `o` counts odd letters seen.
* Gain arithmetic: `(40/81) * (1/2)^k < (1/2)^(k+1)`, and the
  normalized final intercept divided by `3^(o+2)` is at most
  `(10/81) * (1/2)^o`.
* Normalized `D`-invariant: `e ↦ e/2 + δ` with `δ ∈ [-3/2, 1/6]`
  preserves `e ∈ [-3, 1/3]` (the `D_i / 3^(v_i+w_i)` range).
* Even-run halving: a nonzero integer divisible by `2^r` has
  `2^r ≤ |D|`; and the short-clock sum bound
  `j ≤ O + (O+1) * L` from at most `O+1` even runs of length `≤ L`.

NOT proved here (explicit remaining): identification of a legal
Interior gate's endpoint gain with the `β`-word evolution, the
`D_i = 0` self-loop classification (unit mod 3), the exact outgoing
gate enumeration, and any residual price transfer.  Collatz is not
proved.
-/

namespace GateGainCore

/-- One parity-letter step on the signed affine intercept. -/
def betaStep (odd : Bool) (β : ℚ) : ℚ :=
  if odd then (3 * β + 1) / 2 else β / 2

/-- Evolve the intercept along a parity word. -/
def runBeta : List Bool → ℚ → ℚ
  | [], β => β
  | b :: bs, β => runBeta bs (betaStep b β)

/-- Number of odd letters in a parity word. -/
def oddCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + oddCount bs

/-- Forward orientation initial intercept bound. -/
theorem beta0_forward {K : ℚ} {u : ℕ} (hK : 0 ≤ K) :
    -1 - 9 * K / 3 ^ u ≤ 1 / 9 := by
  have h : (0 : ℚ) < 3 ^ u := by positivity
  have h2 : 0 ≤ 9 * K / 3 ^ u := by positivity
  linarith

/-- Backward orientation initial intercept bound. -/
theorem beta0_backward {K : ℚ} {u : ℕ} (hK : 0 ≤ K) :
    (1 - K / 3 ^ u) / 9 ≤ 1 / 9 := by
  have h : (0 : ℚ) < 3 ^ u := by positivity
  have h2 : 0 ≤ K / 3 ^ u := by positivity
  linarith

/-- The intercept bound is preserved along any parity word. -/
theorem beta_bound : ∀ (bs : List Bool) (β : ℚ) (o : ℕ),
    β ≤ (10 / 9) * (3 / 2) ^ o - 1 →
    runBeta bs β ≤ (10 / 9) * (3 / 2) ^ (o + oddCount bs) - 1 := by
  intro bs
  induction bs with
  | nil =>
      intro β o hβ
      simpa [runBeta, oddCount] using hβ
  | cons b bs ih =>
      intro β o hβ
      have hB : (0 : ℚ) ≤ (10 / 9) * (3 / 2) ^ o - 1 := by
        have h1 : (1 : ℚ) ≤ (3 / 2) ^ o :=
          one_le_pow₀ (by norm_num)
        linarith
      cases b with
      | false =>
          have hstep : betaStep false β ≤ (10 / 9) * (3 / 2) ^ o - 1 := by
            simp only [betaStep, Bool.false_eq_true, ite_false]
            linarith
          have := ih (betaStep false β) o hstep
          simpa [runBeta, oddCount] using this
      | true =>
          have hstep : betaStep true β ≤
              (10 / 9) * (3 / 2) ^ (o + 1) - 1 := by
            simp only [betaStep, ite_true]
            rw [pow_succ]
            linarith
          have := ih (betaStep true β) (o + 1) hstep
          have hcount : o + oddCount (true :: bs) =
              o + 1 + oddCount bs := by
            simp [oddCount]; ring
          rw [hcount]
          simpa [runBeta] using this

/-- Corollary from the initial bound `β₀ ≤ 1/9`. -/
theorem beta_bound_init (bs : List Bool) {β : ℚ} (hβ : β ≤ 1 / 9) :
    runBeta bs β ≤ (10 / 9) * (3 / 2) ^ oddCount bs - 1 := by
  have h := beta_bound bs β 0 (by norm_num; linarith)
  simpa using h

/-- Gain constant arithmetic: `(40/81) * (1/2)^k < (1/2)^(k+1)`. -/
theorem gain_const_lt (k : ℕ) :
    (40 / 81 : ℚ) * (1 / 2) ^ k < (1 / 2) ^ (k + 1) := by
  rw [pow_succ]
  have h : (0 : ℚ) < (1 / 2) ^ k := by positivity
  linarith

/-- Normalized final intercept bound after dividing by `3^(o+2)`. -/
theorem beta_gain_bound {β : ℚ} {o : ℕ}
    (hβ : β ≤ (10 / 9) * (3 / 2) ^ o - 1) :
    β / 3 ^ (o + 2) ≤ (10 / 81) * (1 / 2) ^ o := by
  have h3 : (0 : ℚ) < 3 ^ (o + 2) := by positivity
  rw [div_le_iff₀ h3]
  have hpow : (3 : ℚ) ^ (o + 2) = 9 * 3 ^ o := by
    rw [pow_add]; norm_num; ring
  rw [hpow]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ o := by positivity
  have h3o : (0 : ℚ) < (3 : ℚ) ^ o := by positivity
  have key : (10 / 81 : ℚ) * (1 / 2) ^ o * (9 * 3 ^ o) =
      (10 / 9) * (3 / 2) ^ o := by
    rw [div_pow, div_pow]
    field_simp
    ring
  rw [key]
  linarith

/-- One normalized `D` step. -/
def eStep (δ e : ℚ) : ℚ := e / 2 + δ

/-- Evolve the normalized `D` value along a list of increments. -/
def runE : List ℚ → ℚ → ℚ
  | [], e => e
  | δ :: δs, e => runE δs (eStep δ e)

/-- The range `[-3, 1/3]` is preserved by normalized `D` steps
with increments in `[-3/2, 1/6]`. -/
theorem e_invariant : ∀ (δs : List ℚ) (e : ℚ),
    (∀ δ ∈ δs, -3 / 2 ≤ δ ∧ δ ≤ 1 / 6) →
    -3 ≤ e → e ≤ 1 / 3 →
    -3 ≤ runE δs e ∧ runE δs e ≤ 1 / 3 := by
  intro δs
  induction δs with
  | nil =>
      intro e _ h1 h2
      exact ⟨by simpa [runE] using h1, by simpa [runE] using h2⟩
  | cons δ δs ih =>
      intro e hδ h1 h2
      have hδ0 := hδ δ (by simp)
      have hδs : ∀ δ' ∈ δs, -3 / 2 ≤ δ' ∧ δ' ≤ 1 / 6 :=
        fun δ' hδ' => hδ δ' (List.mem_cons_of_mem δ hδ')
      have hstep1 : -3 ≤ eStep δ e := by
        simp only [eStep]; linarith [hδ0.1]
      have hstep2 : eStep δ e ≤ 1 / 3 := by
        simp only [eStep]; linarith [hδ0.2]
      have := ih (eStep δ e) hδs hstep1 hstep2
      simpa [runE] using this

/-- A nonzero integer divisible by `2^r` has `2^r ≤ |D|`:
simultaneous even runs cannot halve a nonzero `D` forever. -/
theorem even_run_le {D : ℤ} {r : ℕ} (hD : D ≠ 0) (hdvd : (2 : ℤ) ^ r ∣ D) :
    2 ^ r ≤ D.natAbs := by
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    exact hD hc
  have h1 : D.natAbs = 2 ^ r * c.natAbs := by
    rw [hc]
    simp [Int.natAbs_mul, Int.natAbs_pow]
  rw [h1]
  have h2 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
  calc 2 ^ r = 2 ^ r * 1 := by ring
    _ ≤ 2 ^ r * c.natAbs := by
        apply Nat.mul_le_mul_left
        exact h2

/-- Sum of even-run lengths, each at most `L`, over at most `O+1`
runs is at most `(O+1) * L`. -/
theorem run_sum_le : ∀ (runs : List ℕ) (L : ℕ),
    (∀ r ∈ runs, r ≤ L) → runs.sum ≤ runs.length * L := by
  intro runs
  induction runs with
  | nil => intro L _; simp
  | cons r runs ih =>
      intro L h
      have hr : r ≤ L := h r (by simp)
      have hrest : runs.sum ≤ runs.length * L :=
        ih L (fun r' hr' => h r' (List.mem_cons_of_mem r hr'))
      simp only [List.sum_cons, List.length_cons]
      calc r + runs.sum ≤ L + runs.length * L := by omega
        _ = (runs.length + 1) * L := by ring

/-- Short-clock bound: total clocks `j = oddClocks + runSum` with
`oddClocks ≤ O`, at most `O+1` even runs each of length `≤ L`,
gives `j ≤ O + (O+1) * L`. -/
theorem short_clock_bound {j oddClocks O L : ℕ} {runs : List ℕ}
    (hj : j = oddClocks + runs.sum) (hodd : oddClocks ≤ O)
    (hlen : runs.length ≤ O + 1) (hruns : ∀ r ∈ runs, r ≤ L) :
    j ≤ O + (O + 1) * L := by
  have hsum : runs.sum ≤ runs.length * L := run_sum_le runs L hruns
  have hlen' : runs.length * L ≤ (O + 1) * L :=
    Nat.mul_le_mul_right L hlen
  omega

end GateGainCore
