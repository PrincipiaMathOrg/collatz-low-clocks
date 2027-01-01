import Mathlib

/-!
# Reducible-cycle K-table: cycle minimum `x ≤ 27155` when `S ≤ 3873`

Finite-table step of the reducible-cycle route (n-fbf1aa9fdc): with
`δ = 1 - 3^K/2^S`, line (8), `δ ≤ K/(3x)` (ReturnIncidenceHeights.delta_le)
and the product bound `2^S < (22/7)^K` (each odd step of a cycle with
minimum `x ≥ 7` contributes a factor `3 + 1/x_i ≤ 22/7`) as explicit
hypotheses, the minimum satisfies `x ≤ 27155`.

Chain: landed `ReducibleS3873` (`S ≤ 3873` under Matveev) → this table →
assembly `no_reducible_cycle` → `cycleRoot_eq_one_of_integral_long_word`
(reducible family) → `noNontrivialCycle`.  Matveev, the irreducible
family and both open steps remain open; Collatz is not proved.

Note on the route arithmetic: `2^S < (22/7)^K` gives `S < 5K/3`, so the
exponent `K/3` in the part text is not derivable as written; instead
`2^19 < 3^12` gives `19K < 12S`, and the scaled nat condition
`D0^2 < (2K)^3 * 2^(2s - ⌊19K/120⌋)` (with `s = Nat.size (3^K)`,
`D0 = 2^s - 3^K`) holds for exactly 194 values of `1 ≤ K ≤ 2443`, each
with `⌊K * 2^s / (3 * D0)⌋ ≤ 27155` (maximum at `K = 253`, `s = 401`),
exact-verified independently before drafting.
-/

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 5000

namespace ReducibleKTable

/-- Reflective table checker state `(k, 3^k, s, 2^s)` with `s = Nat.size (3^k)`,
updated incrementally so kernel evaluation shares the powers. -/
def step (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (k, p, s, q) := st
  if 3 * p < q then (k + 1, 3 * p, s, q)
  else if 3 * p < 2 * q then (k + 1, 3 * p, s + 1, 2 * q)
  else (k + 1, 3 * p, s + 2, 4 * q)

/-- At state `(k, 3^k, s, 2^s)`: either the scaled condition fails
(cross-multiplied form) or the floor bound holds. -/
def check (st : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (k, p, s, q) := st
  decide ((q - p) ^ 2 * 2 ^ (19 * k / 120) ≥ (2 * k) ^ 3 * q ^ 2
    ∨ k * q / (3 * (q - p)) ≤ 27155)

def run : ℕ → ℕ × ℕ × ℕ × ℕ → Bool
  | 0, _ => true
  | n + 1, st => check st && run n (step st)

theorem run_all : run 2443 (1, 3, 2, 4) = true := by decide +kernel

/-- Invariant: `p = 3^k`, `q = 2^s`, `p < q ≤ 2p` (so `s = Nat.size (3^k)`). -/
def Inv : ℕ × ℕ × ℕ × ℕ → Prop
  | (k, p, s, q) => p = 3 ^ k ∧ q = 2 ^ s ∧ p < q ∧ q ≤ 2 * p ∧ 1 ≤ k

theorem step_inv {st : ℕ × ℕ × ℕ × ℕ} (h : Inv st) : Inv (step st) := by
  obtain ⟨k, p, s, q⟩ := st
  obtain ⟨hp, hq, hlt, hle, hk⟩ := h
  simp only [step, Inv]
  split_ifs with h1 h2
  · refine ⟨by rw [hp]; ring, hq, h1, by omega, by omega⟩
  · refine ⟨by rw [hp]; ring, by rw [hq]; ring, h2, by omega, by omega⟩
  · refine ⟨by rw [hp]; ring, by rw [hq]; ring, by omega, by omega, by omega⟩

theorem size_eq {st : ℕ × ℕ × ℕ × ℕ} (h : Inv st) :
    Nat.size (3 ^ st.1) = st.2.2.1 := by
  obtain ⟨k, p, s, q⟩ := st
  show Nat.size (3 ^ k) = s
  obtain ⟨hp, hq, hlt, hle, hk⟩ := h
  have h1 : Nat.size (3 ^ k) ≤ s := by
    rw [Nat.size_le]; omega
  have h2 : s ≤ Nat.size (3 ^ k) := by
    by_contra hc
    push_neg at hc
    have h3 : 3 ^ k < 2 ^ (s - 1) := by
      have := Nat.size_le.mp (Nat.le_sub_one_of_lt hc)
      exact this
    have hs : 1 ≤ s := by
      by_contra hc2
      push_neg at hc2
      interval_cases s
      simp at hq
      omega
    have h4 : (2 : ℕ) ^ s = 2 * 2 ^ (s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
    omega
  omega

theorem check_sound {st : ℕ × ℕ × ℕ × ℕ} (h : Inv st) (hc : check st = true) :
    (2 ^ Nat.size (3 ^ st.1) - 3 ^ st.1) ^ 2
      < (2 * st.1) ^ 3 * 2 ^ (2 * Nat.size (3 ^ st.1) - 19 * st.1 / 120) →
    st.1 * 2 ^ Nat.size (3 ^ st.1)
      / (3 * (2 ^ Nat.size (3 ^ st.1) - 3 ^ st.1)) ≤ 27155 := by
  obtain ⟨k, p, s, q⟩ := st
  obtain ⟨hp, hq, hlt, hle, hk⟩ := h
  have hsize : Nat.size (3 ^ k) = s := size_eq (st := (k, p, s, q)) ⟨hp, hq, hlt, hle, hk⟩
  simp only [check, decide_eq_true_eq] at hc
  intro hcond
  dsimp only at hcond ⊢
  rw [hsize, ← hp, ← hq] at hcond ⊢
  rcases hc with hc | hc
  · exfalso
    have hfloor : 19 * k / 120 ≤ 2 * s := by
      have hs : k < s := by
        by_contra hc2
        push_neg at hc2
        have h1 : (2 : ℕ) ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hc2
        have h2 : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
        omega
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hcond
      (pow_pos (by norm_num : (0:ℕ) < 2) (19 * k / 120))
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hfloor] at hmul
    have hq2 : (2 : ℕ) ^ (2 * s) = q ^ 2 := by rw [hq, ← pow_mul]; ring_nf
    rw [hq2] at hmul
    have : (q - p) ^ 2 * 2 ^ (19 * k / 120) < (2 * k) ^ 3 * q ^ 2 := by
      convert hmul using 1 <;> ring
    omega
  · exact hc

theorem run_sound : ∀ (n : ℕ) (st : ℕ × ℕ × ℕ × ℕ), Inv st → run n st = true →
    ∀ K, st.1 ≤ K → K < st.1 + n →
    (2 ^ Nat.size (3 ^ K) - 3 ^ K) ^ 2
      < (2 * K) ^ 3 * 2 ^ (2 * Nat.size (3 ^ K) - 19 * K / 120) →
    K * 2 ^ Nat.size (3 ^ K) / (3 * (2 ^ Nat.size (3 ^ K) - 3 ^ K)) ≤ 27155 := by
  intro n
  induction n with
  | zero => intro st _ _ K h1 h2; omega
  | succ n ih =>
    intro st hinv hrun K h1 h2
    simp only [run, Bool.and_eq_true] at hrun
    by_cases hK : K = st.1
    · subst hK
      exact check_sound hinv hrun.1
    · have hstep1 : (step st).1 = st.1 + 1 := by
        obtain ⟨k, p, s, q⟩ := st
        simp only [step]
        split_ifs <;> rfl
      exact ih (step st) (step_inv hinv) hrun.2 K (by omega) (by omega)

/-- The finite table over `1 ≤ K ≤ 2443`, via the reflective checker. -/
theorem table : ∀ K < 2444, 1 ≤ K →
    (2 ^ Nat.size (3 ^ K) - 3 ^ K) ^ 2
      < (2 * K) ^ 3 * 2 ^ (2 * Nat.size (3 ^ K) - 19 * K / 120) →
    K * 2 ^ Nat.size (3 ^ K) / (3 * (2 ^ Nat.size (3 ^ K) - 3 ^ K)) ≤ 27155 := by
  intro K hK2 hK1
  exact run_sound 2443 (1, 3, 2, 4) ⟨rfl, rfl, by norm_num, by norm_num, le_rfl⟩
    run_all K hK1 (by omega)

/-- Cycle minimum bound from line (8), `delta_le` and the product bound,
all as explicit hypotheses. -/
theorem min_le_27155 {x S K : ℕ} (hx : 7 ≤ x) (hS : 0 < S) (hS2 : S ≤ 3873)
    (hpow : 3 ^ K < 2 ^ S)
    (hprod : (2 : ℝ) ^ S < (22 / 7) ^ K)
    (h8 : (S : ℝ) / 10
      < 3 * Real.logb 2 S + 2 * Real.logb 2 (1 / (1 - (3 : ℝ) ^ K / 2 ^ S)))
    (hdelta : 1 - (3 : ℝ) ^ K / 2 ^ S ≤ K / (3 * x)) :
    x ≤ 27155 := by
  set δ : ℝ := 1 - (3 : ℝ) ^ K / 2 ^ S with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    have h : (3 : ℝ) ^ K < 2 ^ S := by exact_mod_cast hpow
    have h2 : (0 : ℝ) < 2 ^ S := by positivity
    rw [sub_pos, div_lt_one h2]; exact h
  have hK1 : 1 ≤ K := by
    by_contra h
    push_neg at h
    interval_cases K
    simp at hdelta
    linarith
  have hK2 : K ≤ 2443 := by
    by_contra h
    push_neg at h
    have h1 : 3 ^ 2444 ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) h
    have h2 : (2 : ℕ) ^ S ≤ 2 ^ 3873 := Nat.pow_le_pow_right (by norm_num) hS2
    have h3 : (2 : ℕ) ^ 3873 < 3 ^ 2444 := by decide +kernel
    omega
  -- S < 2K from the product bound
  have hS2K : S < 2 * K := by
    by_contra h
    push_neg at h
    have h1 : (2 : ℝ) ^ (2 * K) ≤ 2 ^ S :=
      pow_le_pow_right₀ (by norm_num) h
    have h2 : (22 / 7 : ℝ) ^ K ≤ 4 ^ K :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) K
    have h3 : (4 : ℝ) ^ K = 2 ^ (2 * K) := by
      rw [pow_mul]; norm_num
    linarith
  -- 19K < 12S from 2^19 < 3^12
  have h19 : 19 * K < 12 * S := by
    have h1 : (2 : ℕ) ^ (19 * K) < 3 ^ (12 * K) := by
      rw [pow_mul, pow_mul]
      exact pow_lt_pow_left₀ (by decide) (by norm_num) (by omega)
    have h2 : (3 : ℕ) ^ (12 * K) < 2 ^ (12 * S) := by
      rw [mul_comm 12 K, mul_comm 12 S, pow_mul, pow_mul]
      exact pow_lt_pow_left₀ hpow (by norm_num) (by norm_num)
    have h3 : (2 : ℕ) ^ (19 * K) < 2 ^ (12 * S) := lt_trans h1 h2
    by_contra h
    push_neg at h
    have h4 : (2 : ℕ) ^ (12 * S) ≤ 2 ^ (19 * K) :=
      Nat.pow_le_pow_right (by norm_num) h
    omega
  set s : ℕ := Nat.size (3 ^ K) with hsdef
  set D0 : ℕ := 2 ^ s - 3 ^ K with hD0def
  have h3s : 3 ^ K < 2 ^ s := Nat.size_le.mp le_rfl
  have hsS : s ≤ S := by
    rw [hsdef, Nat.size_le]
    exact hpow
  have hD0 : 0 < D0 := by omega
  have hsK : K < s := by
    by_contra h
    push_neg at h
    have h1 : (2 : ℕ) ^ s ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) h
    have h2 : (2 : ℕ) ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by norm_num) K
    omega
  -- δ ≥ D0 / 2^s
  have hδge : (D0 : ℝ) / 2 ^ s ≤ δ := by
    have h1 : (3 : ℝ) ^ K / 2 ^ S ≤ 3 ^ K / 2 ^ s := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) hsS
    have h2 : (D0 : ℝ) = 2 ^ s - 3 ^ K := by
      rw [hD0def, Nat.cast_sub (le_of_lt h3s)]; push_cast; ring
    rw [hδdef, h2]
    have h3 : (0 : ℝ) < 2 ^ s := by positivity
    rw [sub_div, div_self (ne_of_gt h3)]
    linarith
  -- exponentiated line (8): 2^(S/10) < S^3 / δ^2
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have h8exp : (2 : ℝ) ^ ((S : ℝ) / 10) < S ^ 3 / δ ^ 2 := by
    have h1 : (2 : ℝ) ^ ((S : ℝ) / 10)
        < 2 ^ (3 * Real.logb 2 S + 2 * Real.logb 2 (1 / δ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h8
    have h2 : (2 : ℝ) ^ (3 * Real.logb 2 S + 2 * Real.logb 2 (1 / δ))
        = S ^ 3 / δ ^ 2 := by
      have e1 : (2 : ℝ) ^ Real.logb 2 S = S :=
        Real.rpow_logb (by norm_num) (by norm_num) hSpos
      have e2 : (2 : ℝ) ^ Real.logb 2 (1 / δ) = 1 / δ :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      rw [Real.rpow_add (by norm_num),
        show (3 : ℝ) * Real.logb 2 S = Real.logb 2 S * 3 by ring,
        show (2 : ℝ) * Real.logb 2 (1 / δ) = Real.logb 2 (1 / δ) * 2 by ring,
        Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num),
        e1, e2, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, div_pow, one_pow, mul_one_div]
    rwa [h2] at h1
  -- hence D0^2 < (2K)^3 * 2^(2s - ⌊19K/120⌋) over ℝ, then cast to ℕ
  have hcondR : (D0 : ℝ) ^ 2
      < (2 * K) ^ 3 * 2 ^ (2 * s - 19 * K / 120 : ℕ) := by
    have hSlt : (S : ℝ) < 2 * K := by exact_mod_cast hS2K
    have h1 : (2 : ℝ) ^ ((S : ℝ) / 10) < (2 * K) ^ 3 * (2 ^ s / D0) ^ 2 := by
      refine lt_of_lt_of_le h8exp ?_
      have hD0R : (0 : ℝ) < D0 := by exact_mod_cast hD0
      have e1 : S ^ 3 / δ ^ 2 ≤ (2 * K) ^ 3 / ((D0 : ℝ) / 2 ^ s) ^ 2 := by
        apply div_le_div₀ (by positivity) _ (by positivity) _
        · exact pow_le_pow_left₀ hSpos.le hSlt.le 3
        · exact pow_le_pow_left₀ (by positivity) hδge 2
      refine le_trans e1 (le_of_eq ?_)
      field_simp
    have hD0R : (0 : ℝ) < D0 := by exact_mod_cast hD0
    have h3 : (D0 : ℝ) ^ 2
        < (2 * K) ^ 3 * 2 ^ (2 * (s : ℝ) - S / 10) := by
      rw [Real.rpow_sub (by norm_num)]
      have e2 : ((2 * K : ℝ) ^ 3 * (2 ^ s / D0) ^ 2)
          = (2 * K) ^ 3 * (2 : ℝ) ^ (2 * s) / D0 ^ 2 := by
        field_simp
        ring
      rw [e2] at h1
      rw [lt_div_iff₀ (by positivity)] at h1
      calc (D0 : ℝ) ^ 2
          = (2 ^ ((S : ℝ) / 10) * D0 ^ 2) / 2 ^ ((S : ℝ) / 10) := by
            field_simp
        _ < ((2 * K) ^ 3 * (2 : ℝ) ^ (2 * s)) / 2 ^ ((S : ℝ) / 10) :=
            div_lt_div_of_pos_right h1 (by positivity)
        _ = (2 * K) ^ 3 * ((2 : ℝ) ^ (2 * s) / 2 ^ ((S : ℝ) / 10)) := by ring
        _ = (2 * K) ^ 3 * (2 ^ ((2 : ℝ) * s) / 2 ^ ((S : ℝ) / 10)) := by
            rw [← Real.rpow_natCast (2 : ℝ) (2 * s)]
            congr 2
            push_cast
            ring
    refine lt_of_lt_of_le h3 ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hexp : 2 * (s : ℝ) - S / 10 ≤ (2 * s - 19 * K / 120 : ℕ) := by
      have h19R : (19 : ℝ) * K < 12 * S := by exact_mod_cast h19
      have hfloor : ((19 * K / 120 : ℕ) : ℝ) ≤ 19 * K / 120 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 120)]
        have h := Nat.div_mul_le_self (19 * K) 120
        have h' : ((19 * K / 120 * 120 : ℕ) : ℝ) ≤ 19 * K := by exact_mod_cast h
        push_cast at h'
        linarith
      have hsub : ((2 * s - 19 * K / 120 : ℕ) : ℝ)
          = 2 * s - (19 * K / 120 : ℕ) := by
        rw [Nat.cast_sub (by omega : 19 * K / 120 ≤ 2 * s)]
        push_cast; ring
      rw [hsub]
      push_cast
      linarith
    calc (2 : ℝ) ^ (2 * (s : ℝ) - S / 10)
        ≤ 2 ^ ((2 * s - 19 * K / 120 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 ^ (2 * s - 19 * K / 120 : ℕ) := by rw [Real.rpow_natCast]
  have hcond : D0 ^ 2 < (2 * K) ^ 3 * 2 ^ (2 * s - 19 * K / 120) := by
    exact_mod_cast hcondR
  have htab := table K (by omega) hK1 hcond
  -- x ≤ K / (3δ) ≤ K * 2^s / (3 * D0) < 27156
  have hxR : (x : ℝ) ≤ K * 2 ^ s / (3 * D0) := by
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hD0R : (0 : ℝ) < D0 := by exact_mod_cast hD0
    have h1 : 3 * x * δ ≤ K := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * x)] at hdelta
      linarith [hdelta]
    have h2 : (x : ℝ) ≤ K / (3 * δ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * δ)]
      linarith [h1]
    refine le_trans h2 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (3 : ℝ) * D0 ≤ 3 * (δ * 2 ^ s) := by
      have := mul_le_mul_of_nonneg_right hδge (by positivity : (0 : ℝ) ≤ 2 ^ s)
      rw [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ s ≠ 0)] at this
      linarith
    nlinarith [h3, hδpos, hxpos]
  have hlt : (x : ℝ) < 27156 := by
    refine lt_of_le_of_lt hxR ?_
    have hD0R : (0 : ℝ) < D0 := by exact_mod_cast hD0
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * D0)]
    have htab' : K * 2 ^ s / (3 * D0) ≤ 27155 := htab
    have htabR : ((K * 2 ^ s / (3 * D0) : ℕ) : ℝ) ≤ 27155 := by exact_mod_cast htab'
    have hdiv : (K : ℝ) * 2 ^ s < (((K * 2 ^ s / (3 * D0) : ℕ) : ℝ) + 1) * (3 * D0) := by
      have hmod : K * 2 ^ s % (3 * D0) < 3 * D0 :=
        Nat.mod_lt _ (by omega)
      have hdecomp := Nat.div_add_mod (K * 2 ^ s) (3 * D0)
      have h : K * 2 ^ s < (K * 2 ^ s / (3 * D0) + 1) * (3 * D0) := by
        nlinarith [hmod, hdecomp]
      exact_mod_cast h
    have hle : ((K * 2 ^ s / (3 * D0) : ℕ) : ℝ) + 1 ≤ 27156 := by
      have h := add_le_add_right htabR (1 : ℝ)
      norm_num at h ⊢
      linarith [h]
    have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 3 * D0)
    nlinarith [hdiv, this]
  have : x < 27156 := by exact_mod_cast hlt
  omega

end ReducibleKTable
