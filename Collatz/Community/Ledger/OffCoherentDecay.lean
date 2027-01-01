import Mathlib

/-!
# Off the coherent set: integer rigidity, short white runs, Böhm–Sontacchi, and the core of G*

Formalises the critic-confirmed parts of apply-G (critic-342): Theorem G at rational frequencies
`θ = t/Q` whose denominator has a prime factor `≥ 5`.

* **Part 1.** `White Q x` (`∃ r ≡ x mod Q, 54|r| < Q`; `white_iff_bmod`: the centred numerator
  `Int.bmod x Q` satisfies `54|r| < Q`).  **`lemmaR`**: if the consecutive sites with numerators
  `3^d·a` and `4·a` (`d ≤ 2` = ones of the later block) are white with small representatives
  `r, r'`, then `r = 3^d·u`, `r' = 4·u`; `lemmaR_scaling`: `3^d·r' = 4·r`.
* **Part 2.** `site t ι j i = t·2^ι·4^i·3^{j i}`, `IsPath j`; `run_scaling`
  (`3^{j i₀}·r_T = 4^T·3^{j(i₀+T)}·r₀`); **`lemmaW`**: `p ≥ 5` prime, `p ∣ Q`, `p ∤ t`, and
  `T+1` consecutive white sites ⇒ `54·4^T < Q`; `lemmaW_log` (`≤ ⌊log₄(Q/54)⌋+1` sites),
  `exists_black_in_window` (every window of `L = runL Q = ⌊log₄(Q/54)⌋+2` sites has a black
  one), and **`lemmaW_word`** for the blocks `{2i+ι, 2i+1+ι}` of every word.
* **Part 3.** `cw` (`c_w`), `Td d` (`x/2`, `(3x+d)/2`), `pw` (parity word); `iterate_identity`
  (`2^m T_d^m x = 3^k x + d·c_w`, `d` odd), `cw_append`, `cw_rotate`, `cycle_orbit`;
  **`boehmSontacchi`**: for `q > 0`, `d ≠ 0`, `q·d = 2^n − 3^k`, `k > 0`, an explicit
  `PerPts d n k ≃ GoodWords q n k` (`x ↦` parity word, `w ↦ c_w/q`); `card_perPts_eq`.
* **Part 4.** `blackCount_ge` (`≥ ⌊N/L⌋` black sites), `abs_cos_le_of_black`
  (`|cos(πx/Q)| ≤ cos(π/54)` at black sites), `Ex`/`tilt_eq_one`/`ex_gamma_le` (backward
  martingale `E[γ^β(1−a)^{−B}] = 1`), and **`theoremGstar_core`**: under Bernoulli(`p`) blocks,
  `E_p[Π_{mixed}|cos π x_i|] ≤ (1 − 2p(1−p)(1 − cos(π/54)))^{⌊N/L⌋}`.
  `theoremGstar_of_pairing` takes Tao's pairing inequality and the type tilt as hypotheses.
-/

namespace CollatzConjecture.Ledger.OffCoherentDecay

/-! ## Part 1. Lemma R -/

/-- A residue `x` mod `Q` is *white* (at level `1/54`) if it has a representative `r` with
`54·|r| < Q`.  Such a representative is unique (`white_rep_unique`); it is the centred numerator. -/
def White (Q x : ℤ) : Prop := ∃ r : ℤ, r ≡ x [ZMOD Q] ∧ 54 * |r| < Q

/-- Two small representatives of one class mod `Q` coincide. -/
lemma eq_of_modEq_of_small {Q r s : ℤ} (h : r ≡ s [ZMOD Q]) (hlt : |r - s| < Q) : r = s := by
  have hd : Q ∣ r - s := (Int.ModEq.dvd h.symm)
  by_contra hne
  have hne' : r - s ≠ 0 := sub_ne_zero.mpr hne
  have := Int.le_of_dvd (abs_pos.mpr hne') ((dvd_abs _ _).mpr hd)
  linarith

lemma white_rep_unique {Q x r s : ℤ} (hr : r ≡ x [ZMOD Q]) (hs : s ≡ x [ZMOD Q])
    (hr' : 54 * |r| < Q) (hs' : 54 * |s| < Q) : r = s := by
  apply eq_of_modEq_of_small (hr.trans hs.symm)
  have := abs_sub r s
  have := abs_nonneg r
  have := abs_nonneg s
  linarith

/-- **Lemma R (integer rigidity).**  Let `a` be the numerator of the site with the smaller
exponent of `3` (`z = t·2^ι·4^i·3^{j_{i+1}}`), so that the two consecutive sites have numerators
`3^d·a` (block `i`, `d` = number of ones of block `i+1`) and `4·a` (block `i+1`).  If both are
white, with small representatives `r, r'`, then `r = 3^d·u` and `r' = 4·u` for one integer `u`;
in particular `3^d ∣ r` and `r' = 4r/3^d`. -/
theorem lemmaR {Q a r r' : ℤ} {d : ℕ} (hd : d ≤ 2)
    (hr : r ≡ 3 ^ d * a [ZMOD Q]) (hr' : r' ≡ 4 * a [ZMOD Q])
    (hs : 54 * |r| < Q) (hs' : 54 * |r'| < Q) :
    ∃ u : ℤ, r = 3 ^ d * u ∧ r' = 4 * u := by
  have h0 := abs_nonneg r
  have h0' := abs_nonneg r'
  interval_cases d
  · -- d = 0: u = r
    refine ⟨r, by ring, ?_⟩
    have hm : r' ≡ 4 * r [ZMOD Q] := hr'.trans (Int.ModEq.mul_left 4 (by simpa using hr.symm))
    apply eq_of_modEq_of_small hm
    have := abs_sub r' (4 * r)
    have h4 : |4 * r| = 4 * |r| := by rw [abs_mul]; norm_num
    linarith
  · -- d = 1: u = r' - r
    simp only [pow_one] at hr ⊢
    have hu : r' - r ≡ a [ZMOD Q] := by
      have := Int.ModEq.sub hr' hr
      simpa [show 4 * a - 3 * a = a by ring] using this
    have hb : |r' - r| ≤ |r'| + |r| := abs_sub r' r
    refine ⟨r' - r, ?_, ?_⟩
    · apply eq_of_modEq_of_small (hr.trans (Int.ModEq.mul_left 3 hu).symm)
      have := abs_sub r (3 * (r' - r))
      have h3 : |3 * (r' - r)| = 3 * |r' - r| := by rw [abs_mul]; norm_num
      linarith
    · apply eq_of_modEq_of_small (hr'.trans (Int.ModEq.mul_left 4 hu).symm)
      have := abs_sub r' (4 * (r' - r))
      have h4 : |4 * (r' - r)| = 4 * |r' - r| := by rw [abs_mul]; norm_num
      linarith
  · -- d = 2: u = r - 2 r'
    have hu : r - 2 * r' ≡ a [ZMOD Q] := by
      have := Int.ModEq.sub hr (Int.ModEq.mul_left 2 hr')
      rwa [show (3:ℤ) ^ 2 * a - 2 * (4 * a) = a by ring] at this
    have hb : |r - 2 * r'| ≤ |r| + 2 * |r'| := by
      have := abs_sub r (2 * r')
      have h2 : |2 * r'| = 2 * |r'| := by rw [abs_mul]; norm_num
      linarith
    refine ⟨r - 2 * r', ?_, ?_⟩
    · apply eq_of_modEq_of_small (hr.trans (Int.ModEq.mul_left _ hu).symm)
      have := abs_sub r (3 ^ 2 * (r - 2 * r'))
      have h3 : |(3:ℤ) ^ 2 * (r - 2 * r')| = 9 * |r - 2 * r'| := by rw [abs_mul]; norm_num
      linarith
    · apply eq_of_modEq_of_small (hr'.trans (Int.ModEq.mul_left 4 hu).symm)
      have := abs_sub r' (4 * (r - 2 * r'))
      have h4 : |4 * (r - 2 * r')| = 4 * |r - 2 * r'| := by rw [abs_mul]; norm_num
      linarith

/-- Lemma R in the form `3^d·r' = 4·r`. -/
theorem lemmaR_scaling {Q a r r' : ℤ} {d : ℕ} (hd : d ≤ 2)
    (hr : r ≡ 3 ^ d * a [ZMOD Q]) (hr' : r' ≡ 4 * a [ZMOD Q])
    (hs : 54 * |r| < Q) (hs' : 54 * |r'| < Q) : 3 ^ d * r' = 4 * r := by
  obtain ⟨u, rfl, rfl⟩ := lemmaR hd hr hr' hs hs'
  ring

/-- `White Q x` is the critic-342 condition `54·|r| < Q` on the centred numerator
`r = Int.bmod x Q` (balanced residue, `-(Q/2) ≤ r < (Q+1)/2`). -/
theorem white_iff_bmod {m : ℕ} (hm : 0 < m) (x : ℤ) :
    White m x ↔ 54 * |Int.bmod x m| < m := by
  constructor
  · rintro ⟨r, hr, hs⟩
    have hb : Int.bmod x m ≡ x [ZMOD m] := Int.bmod_emod
    have h1 := Int.le_bmod (x := x) hm
    have h2 := Int.bmod_lt (x := x) hm
    have hq : ((m : ℤ) + 1) / 2 * 2 ≤ m + 1 := Int.ediv_mul_le _ (by norm_num)
    have hq' : (m : ℤ) / 2 * 2 ≤ m := Int.ediv_mul_le _ (by norm_num)
    have heq : r = Int.bmod x m := by
      apply eq_of_modEq_of_small (hr.trans hb.symm)
      have := abs_nonneg r
      have := neg_abs_le r
      have := le_abs_self r
      rw [abs_lt]; constructor <;> omega
    rw [← heq]; exact hs
  · intro h
    exact ⟨_, Int.bmod_emod, h⟩

/-! ## Part 2. Lemma W: white runs are short -/

/-- The site numerators along a lattice path: block `i` carries `t·2^ι·4^i·3^{j i}`. -/
def site (t : ℤ) (ι : ℕ) (j : ℕ → ℕ) (i : ℕ) : ℤ := t * 2 ^ ι * 4 ^ i * 3 ^ j i

/-- A lattice path: `j i` (ones after block `i`) drops by `0, 1` or `2` from block to block. -/
def IsPath (j : ℕ → ℕ) : Prop := ∀ i, j (i + 1) ≤ j i ∧ j i ≤ j (i + 1) + 2

/-- Along a white run the small representatives scale exactly:
`3^{j i₀}·r_T = 4^T·3^{j(i₀+T)}·r₀` (iterated Lemma R). -/
theorem run_scaling {Q t : ℤ} {ι : ℕ} {j : ℕ → ℕ} (hj : IsPath j) (i₀ : ℕ) :
    ∀ (T : ℕ) (r₀ rT : ℤ), (∀ s ≤ T, White Q (site t ι j (i₀ + s))) →
      r₀ ≡ site t ι j i₀ [ZMOD Q] → 54 * |r₀| < Q →
      rT ≡ site t ι j (i₀ + T) [ZMOD Q] → 54 * |rT| < Q →
      3 ^ j i₀ * rT = 4 ^ T * 3 ^ j (i₀ + T) * r₀ := by
  intro T
  induction T with
  | zero =>
    intro r₀ rT _ h0 h0s hT hTs
    have := white_rep_unique h0 (by simpa using hT) h0s hTs
    subst this; simp
  | succ T ih =>
    intro r₀ rT hw h0 h0s hT hTs
    obtain ⟨rm, hm, hms⟩ := hw T (Nat.le_succ T)
    have IH := ih r₀ rm (fun s hs => hw s (Nat.le_succ_of_le hs)) h0 h0s hm hms
    obtain ⟨hj1, hj2⟩ := hj (i₀ + T)
    set d := j (i₀ + T) - j (i₀ + T + 1) with hd
    have hd2 : d ≤ 2 := by omega
    have hjd : j (i₀ + T) = d + j (i₀ + T + 1) := by omega
    set a := t * 2 ^ ι * 4 ^ (i₀ + T) * 3 ^ j (i₀ + T + 1) with ha
    have e1 : site t ι j (i₀ + T) = 3 ^ d * a := by
      simp only [site, ha, hjd, pow_add]; ring
    have e2 : site t ι j (i₀ + (T + 1)) = 4 * a := by
      simp only [site, ha, ← add_assoc, pow_succ]; ring
    rw [e1] at hm
    rw [e2] at hT
    have hR := lemmaR_scaling hd2 hm hT hms hTs
    have key : (3 : ℤ) ^ d * (3 ^ j i₀ * rT) =
        3 ^ d * (4 ^ (T + 1) * 3 ^ j (i₀ + (T + 1)) * r₀) := by
      calc (3 : ℤ) ^ d * (3 ^ j i₀ * rT) = 3 ^ j i₀ * (3 ^ d * rT) := by ring
        _ = 3 ^ j i₀ * (4 * rm) := by rw [hR]
        _ = 4 * (3 ^ j i₀ * rm) := by ring
        _ = 4 * (4 ^ T * 3 ^ j (i₀ + T) * r₀) := by rw [IH]
        _ = 3 ^ d * (4 ^ (T + 1) * 3 ^ j (i₀ + (T + 1)) * r₀) := by
          rw [hjd, ← add_assoc, pow_add, pow_succ]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) key

/-- No site numerator vanishes mod `Q` when a prime `p ∤ 6t` divides `Q`. -/
lemma site_not_dvd {Q t : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpQ : (p : ℤ) ∣ Q)
    (hpt : ¬ (p : ℤ) ∣ t) (ι : ℕ) (j : ℕ → ℕ) (i : ℕ) {r : ℤ}
    (hr : r ≡ site t ι j i [ZMOD Q]) : r ≠ 0 := by
  rintro rfl
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ site t ι j i := by
    have := (Int.ModEq.dvd hr)
    simp at this
    exact hpQ.trans this
  simp only [site] at hdvd
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h; have := Int.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ (p : ℤ) ∣ 3 := by
    intro h; have := Int.le_of_dvd (by norm_num) h; omega
  have h4 : ¬ (p : ℤ) ∣ 4 := by
    intro h
    have : (p : ℤ) ∣ 2 * 2 := by simpa using h
    rcases hpZ.dvd_or_dvd this with h' | h' <;> exact h2 h'
  rcases hpZ.dvd_or_dvd hdvd with h | h
  · rcases hpZ.dvd_or_dvd h with h | h
    · rcases hpZ.dvd_or_dvd h with h | h
      · exact hpt h
      · exact h2 (hpZ.dvd_of_dvd_pow h)
    · exact h4 (hpZ.dvd_of_dvd_pow h)
  · exact h3 (hpZ.dvd_of_dvd_pow h)

/-- **Lemma W.**  Let a prime `p ≥ 5` divide `Q` and not divide `t` (e.g. `gcd(t,Q) = 1` and `Q`
not of the form `2^s3^r`).  If the `T+1` consecutive sites `i₀, …, i₀+T` of a lattice path are all
white, then `54·4^T < Q`.  (For `T = 0`: a single white site forces `Q > 54`.) -/
theorem lemmaW {Q t : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpQ : (p : ℤ) ∣ Q)
    (hpt : ¬ (p : ℤ) ∣ t) {ι : ℕ} {j : ℕ → ℕ} (hj : IsPath j) (i₀ T : ℕ)
    (hw : ∀ s ≤ T, White Q (site t ι j (i₀ + s))) : 54 * 4 ^ T < Q := by
  obtain ⟨r₀, h0, h0s⟩ := hw 0 (Nat.zero_le _)
  simp only [add_zero] at h0
  obtain ⟨rT, hT, hTs⟩ := hw T le_rfl
  have hsc := run_scaling hj i₀ T r₀ rT hw h0 h0s hT hTs
  have hne : rT ≠ 0 := site_not_dvd hp hp5 hpQ hpt ι j (i₀ + T) hT
  have hdvd : (4 : ℤ) ^ T ∣ rT := by
    have h1 : (4 : ℤ) ^ T ∣ 3 ^ j i₀ * rT := ⟨3 ^ j (i₀ + T) * r₀, by rw [hsc]; ring⟩
    have hc : IsCoprime ((4 : ℤ) ^ T) (3 ^ j i₀) := by
      apply IsCoprime.pow
      exact ⟨1, -1, by norm_num⟩
    exact hc.dvd_of_dvd_mul_left h1
  have hle : (4 : ℤ) ^ T ≤ |rT| := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
  linarith

/-- Lemma W in run-length form: a white run has at most `⌊log₄(Q/54)⌋ + 1` sites. -/
theorem lemmaW_log {Q : ℕ} {t : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpQ : p ∣ Q)
    (hpt : ¬ (p : ℤ) ∣ t) {ι : ℕ} {j : ℕ → ℕ} (hj : IsPath j) (i₀ T : ℕ)
    (hw : ∀ s ≤ T, White Q (site t ι j (i₀ + s))) : T + 1 ≤ Nat.log 4 (Q / 54) + 1 := by
  have h := lemmaW hp hp5 (Int.natCast_dvd_natCast.mpr hpQ) hpt hj i₀ T hw
  have h' : 54 * 4 ^ T < Q := by exact_mod_cast h
  have : 4 ^ T ≤ Q / 54 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have := Nat.le_log_of_pow_le (by norm_num) this
  omega

/-- The window length `L = ⌊log₄(Q/54)⌋ + 2` of Theorem G*. -/
def runL (Q : ℕ) : ℕ := Nat.log 4 (Q / 54) + 2

/-- Every window of `L` consecutive sites contains a black (non-white) site. -/
theorem exists_black_in_window {Q : ℕ} {t : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpQ : p ∣ Q) (hpt : ¬ (p : ℤ) ∣ t) {ι : ℕ} {j : ℕ → ℕ} (hj : IsPath j) (i₀ : ℕ) :
    ∃ s < runL Q, ¬ White Q (site t ι j (i₀ + s)) := by
  by_contra h
  push Not at h
  have := lemmaW_log hp hp5 hpQ hpt hj i₀ (runL Q - 1)
    (fun s hs => h s (by unfold runL at *; omega))
  unfold runL at this; omega

/-! ### Words -/

/-- Number of ones of `w` in positions `[m, n)`. -/
def onesFrom (w : ℕ → Bool) (n m : ℕ) : ℕ := ∑ x ∈ Finset.Ico m n, if w x then 1 else 0

lemma onesFrom_succ (w : ℕ → Bool) (n m : ℕ) :
    onesFrom w n (m + 1) ≤ onesFrom w n m ∧ onesFrom w n m ≤ onesFrom w n (m + 1) + 1 := by
  unfold onesFrom
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_sum_Ico_succ_bot h]
    split_ifs <;> omega
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]; simp

/-- For a word `w` of length `n` (letters `w 0, …, w (n-1)`), blocks `{2i+ι, 2i+1+ι}` with
`ι = n mod 2`, the number of ones after block `i`. -/
def jWord (w : ℕ → Bool) (n i : ℕ) : ℕ := onesFrom w n (2 * i + 2 + n % 2)

theorem jWord_isPath (w : ℕ → Bool) (n : ℕ) : IsPath (jWord w n) := by
  intro i
  have h1 := onesFrom_succ w n (2 * i + 2 + n % 2)
  have h2 := onesFrom_succ w n (2 * i + 2 + n % 2 + 1)
  simp only [jWord, show 2 * (i + 1) + 2 + n % 2 = 2 * i + 2 + n % 2 + 1 + 1 by ring]
  omega

/-- **Lemma W for every word.**  For `θ = t/Q` with a prime `p ≥ 5`, `p ∣ Q`, `p ∤ t`, every run
of consecutive white sites `x_i = θ·2^ι·4^i·3^{j_i}` along any word has at most
`⌊log₄(Q/54)⌋ + 1` sites. -/
theorem lemmaW_word {Q : ℕ} {t : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpQ : p ∣ Q)
    (hpt : ¬ (p : ℤ) ∣ t) (w : ℕ → Bool) (n i₀ T : ℕ)
    (hw : ∀ s ≤ T, White Q (site t (n % 2) (jWord w n) (i₀ + s))) :
    T + 1 ≤ Nat.log 4 (Q / 54) + 1 :=
  lemmaW_log hp hp5 hpQ hpt (jWord_isPath w n) i₀ T hw

/-! ## Part 3. Application D: the Böhm–Sontacchi bijection for `3x + d` -/

/-- `c_w = Σ_{ones i} 3^{(ones after i)}·2^i`, by the recursion `c_{bw} = [b]·3^{k(w)} + 2·c_w`. -/
def cw : List Bool → ℤ
  | [] => 0
  | b :: w => (if b then 3 ^ w.count true else 0) + 2 * cw w

/-- The map `T_d(x) = x/2` (`x` even), `(3x+d)/2` (`x` odd). -/
def Td (d x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-- The parity word of the first `m` iterates of `T_d` from `x`. -/
def pw (d : ℤ) : ℤ → ℕ → List Bool
  | _, 0 => []
  | x, m + 1 => decide (x % 2 = 1) :: pw d (Td d x) m

lemma pw_length (d x : ℤ) (m : ℕ) : (pw d x m).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [pw, ih]

lemma two_mul_Td {d : ℤ} (hd2 : d % 2 = 1) (x : ℤ) :
    2 * Td d x = 3 ^ (if x % 2 = 1 then 1 else 0) * x + d * (if x % 2 = 1 then 1 else 0) := by
  unfold Td
  have h := Int.emod_two_eq_zero_or_one x
  split_ifs <;> simp only [pow_zero, pow_one, one_mul, mul_one, mul_zero, add_zero] <;> omega

/-- **The orbit identity** `2^m·T_d^m(x) = 3^{k}·x + d·c_w`, `w` the parity word of length `m`,
`k` its number of ones. -/
theorem iterate_identity {d : ℤ} (hd2 : d % 2 = 1) (m : ℕ) (x : ℤ) :
    2 ^ m * (Td d)^[m] x = 3 ^ (pw d x m).count true * x + d * cw (pw d x m) := by
  induction m generalizing x with
  | zero => simp [pw, cw]
  | succ m ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    have h2 := two_mul_Td hd2 x
    have := ih (Td d x)
    simp only [pw, cw, List.count_cons]
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · simp only [h, zero_ne_one, ↓reduceIte, decide_false, pow_zero, one_mul, mul_zero,
        add_zero, Bool.false_eq_true, beq_iff_eq, zero_add] at h2 ⊢
      calc 2 ^ m * 2 * (Td d)^[m] (Td d x) = 2 * (2 ^ m * (Td d)^[m] (Td d x)) := by ring
        _ = _ := by rw [this, mul_add, ← mul_assoc, mul_comm 2 (3 ^ _), mul_assoc, h2]; ring
    · simp only [h, ↓reduceIte, decide_true, pow_one, mul_one, beq_iff_eq] at h2 ⊢
      calc 2 ^ m * 2 * (Td d)^[m] (Td d x) = 2 * (2 ^ m * (Td d)^[m] (Td d x)) := by ring
        _ = _ := by
          rw [this, mul_add, ← mul_assoc, mul_comm 2 (3 ^ _), mul_assoc, h2]
          simp only [pow_succ]; ring

/-- `c` is multiplicative on concatenation: `c_{uv} = 3^{k(v)}c_u + 2^{|u|}c_v`. -/
lemma cw_append (u v : List Bool) :
    cw (u ++ v) = 3 ^ v.count true * cw u + 2 ^ u.length * cw v := by
  induction u with
  | nil => simp [cw]
  | cons b u ih =>
    simp only [List.cons_append, cw, List.count_append, ih, List.length_cons, pow_succ, pow_add]
    split_ifs <;> ring

lemma cw_nonneg (w : List Bool) : 0 ≤ cw w := by
  induction w with
  | nil => simp [cw]
  | cons b w ih => simp only [cw]; split_ifs <;> positivity

lemma cw_pos {w : List Bool} (h : 0 < w.count true) : 0 < cw w := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    simp only [cw]
    cases b
    · simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq, ↓reduceIte, add_zero] at h
      have := ih h; simp; linarith
    · have := cw_nonneg w; simp; positivity

lemma cw_cons_emod (b : Bool) (w : List Bool) :
    cw (b :: w) % 2 = if b then 1 else 0 := by
  simp only [cw]
  cases b
  · simp
  · simp only [↓reduceIte]
    have : (3 : ℤ) ^ w.count true % 2 = 1 := Int.odd_iff.mp (Odd.pow (by decide))
    omega

/-- Rotation: `2·c_{w'b} = 3^{[b]}·c_{bw'} + (2^n − 3^k)·[b]`, `n = |bw'|`, `k` = its ones. -/
lemma cw_rotate (b : Bool) (w : List Bool) :
    2 * cw (w ++ [b]) = 3 ^ (if b then 1 else 0) * cw (b :: w)
      + (2 ^ (w.length + 1) - 3 ^ (b :: w).count true) * (if b then 1 else 0) := by
  rw [cw_append]
  cases b
  · simp [cw]
  · simp [cw, pow_succ]; ring

/-- One step of the cycle: with `q·d = 2^n − 3^k`, `q` odd, `q ∣ c_{bw'}` and `x = c_{bw'}/q`:
the parity of `x` is `b`, `q ∣ c_{w'b}` and `T_d(x) = c_{w'b}/q`. -/
lemma cycle_step {q d : ℤ} {n k : ℕ} (hq : q % 2 = 1) (hD : q * d = 2 ^ n - 3 ^ k)
    (b : Bool) (w : List Bool) (hl : (b :: w).length = n) (hc : (b :: w).count true = k)
    (hdvd : q ∣ cw (b :: w)) :
    (decide (cw (b :: w) / q % 2 = 1) = b) ∧ q ∣ cw (w ++ [b]) ∧
      Td d (cw (b :: w) / q) = cw (w ++ [b]) / q := by
  obtain ⟨x, hx⟩ := hdvd
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hxq : cw (b :: w) / q = x := by rw [hx]; exact Int.mul_ediv_cancel_left x hq0
  rw [hxq]
  have hrot := cw_rotate b w
  simp only [List.length_cons] at hl
  rw [hl, hc, ← hD, hx] at hrot
  have hpar := cw_cons_emod b w
  rw [hx] at hpar
  have hxpar : x % 2 = if b then 1 else 0 := by
    have : q * x % 2 = (q % 2) * (x % 2) % 2 := Int.mul_emod _ _ _
    rw [hq, one_mul, Int.emod_emod_of_dvd _ (dvd_refl _)] at this
    rw [← this, hpar]
  -- q ∣ 2 c', and q is odd
  have hdv2 : q ∣ 2 * cw (w ++ [b]) :=
    ⟨3 ^ (if b then 1 else 0) * x + d * (if b then 1 else 0), by rw [hrot]; ring⟩
  have hcop : IsCoprime q 2 := ⟨1, -(q / 2), by omega⟩
  have hdv : q ∣ cw (w ++ [b]) := hcop.dvd_of_dvd_mul_left hdv2
  obtain ⟨y, hy⟩ := hdv
  have hyq : cw (w ++ [b]) / q = y := by rw [hy]; exact Int.mul_ediv_cancel_left y hq0
  refine ⟨?_, ⟨y, hy⟩, ?_⟩
  · cases b <;> simp_all
  · rw [hyq]
    rw [hy] at hrot
    have h2y : 2 * y = 3 ^ (if b then 1 else 0) * x + d * (if b then 1 else 0) := by
      apply mul_left_cancel₀ hq0
      linear_combination hrot
    unfold Td
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxpar h2y
      simp only [hxpar, ↓reduceIte]; omega
    · simp only [↓reduceIte] at hxpar h2y
      simp only [hxpar, one_ne_zero, ↓reduceIte]; omega

/-- The orbit of `x = c_w/q` follows the cyclic word `w`. -/
theorem cycle_orbit {q d : ℤ} {n k : ℕ} (hq : q % 2 = 1) (hD : q * d = 2 ^ n - 3 ^ k) :
    ∀ (m : ℕ) (w : List Bool), w.length = n → w.count true = k → q ∣ cw w →
      (Td d)^[m] (cw w / q) = cw (w.rotate m) / q ∧ (m ≤ n → pw d (cw w / q) m = w.take m) := by
  intro m
  induction m with
  | zero => intro w _ _ _; simp [pw]
  | succ m ih =>
    intro w hl hc hdvd
    rcases w with _ | ⟨b, w⟩
    · -- n = 0 forces k = 0 and q·d = 0; the empty word is fixed
      simp only [List.length_nil] at hl
      subst hl
      simp only [List.count_nil] at hc
      subst hc
      simp at hD
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq
      have hd0 : d = 0 := by rcases hD with h | h; exact absurd h hq0; exact h
      subst hd0
      constructor
      · simp only [cw, List.rotate_nil, EuclideanDomain.zero_div]
        apply Function.iterate_fixed
        simp [Td]
      · intro h; omega
    · obtain ⟨hb, hdv', hT⟩ := cycle_step hq hD b w hl hc hdvd
      have hl' : (w ++ [b]).length = n := by simp at hl ⊢; omega
      have hc' : (w ++ [b]).count true = k := by
        rw [← hc]; simp [List.count_cons, List.count_append]
      obtain ⟨ih1, ih2⟩ := ih (w ++ [b]) hl' hc' hdv'
      constructor
      · rw [Function.iterate_succ_apply, hT, ih1, List.rotate_cons_succ]
      · intro hm
        simp only [pw]
        rw [hT, ih2 (by omega), hb, List.take_succ_cons]
        congr 1
        apply List.take_append_of_le_length
        simp at hl; omega

/-- Periodic points of `T_d` of type `(n,k)` (positive, period dividing `n`, `k` odd terms). -/
def PerPts (d : ℤ) (n k : ℕ) : Type :=
  {x : ℤ // 0 < x ∧ (Td d)^[n] x = x ∧ (pw d x n).count true = k}

/-- Words of type `(n,k)` passing the integrality test `q ∣ c_w`. -/
def GoodWords (q : ℤ) (n k : ℕ) : Type :=
  {w : List Bool // w.length = n ∧ w.count true = k ∧ q ∣ cw w}

/-- For a periodic point of type `(n,k)` with word `w`: `q·x = c_w` when `q·d = 2^n − 3^k`. -/
lemma q_mul_eq_cw {q d x : ℤ} {n k : ℕ} (hd : d ≠ 0) (hd2 : d % 2 = 1)
    (hD : q * d = 2 ^ n - 3 ^ k)
    (hper : (Td d)^[n] x = x) (hk : (pw d x n).count true = k) : q * x = cw (pw d x n) := by
  have h := iterate_identity hd2 n x
  rw [hper, hk] at h
  apply mul_left_cancel₀ hd
  linear_combination h + x * hD

lemma q_odd {q d : ℤ} {n k : ℕ} (hD : q * d = 2 ^ n - 3 ^ k) (hn : 1 ≤ n) : q % 2 = 1 := by
  have h2 : (2 : ℤ) ^ n % 2 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]; simp
  have h3 : (3 : ℤ) ^ k % 2 = 1 := Int.odd_iff.mp (Odd.pow (by decide))
  have : q * d % 2 = 1 := by rw [hD]; omega
  rcases Int.emod_two_eq_zero_or_one q with h | h
  · rw [Int.mul_emod, h] at this; simp at this
  · exact h

lemma d_odd {q d : ℤ} {n k : ℕ} (hD : q * d = 2 ^ n - 3 ^ k) (hn : 1 ≤ n) : d % 2 = 1 :=
  q_odd (d := q) (by rw [mul_comm]; exact hD) hn

lemma d_odd_of_perPts {q d x : ℤ} {n k : ℕ} (hD : q * d = 2 ^ n - 3 ^ k) (hk : 0 < k)
    (hc : (pw d x n).count true = k) : d % 2 = 1 := by
  apply d_odd hD
  have := List.count_le_length (a := true) (l := pw d x n)
  rw [pw_length] at this; omega

/-- The inverse direction: `x = c_w/q` is a positive periodic point with parity word `w`. -/
theorem goodWord_periodic {q d : ℤ} {n k : ℕ} (hq : 0 < q) (hD : q * d = 2 ^ n - 3 ^ k)
    (hk : 0 < k) {w : List Bool} (hl : w.length = n) (hc : w.count true = k) (hdv : q ∣ cw w) :
    0 < cw w / q ∧ (Td d)^[n] (cw w / q) = cw w / q ∧ pw d (cw w / q) n = w := by
  have hn : 1 ≤ n := by
    have := List.count_le_length (a := true) (l := w); omega
  have horb := cycle_orbit (q_odd hD hn) hD n w hl hc hdv
  refine ⟨Int.ediv_pos_of_pos_of_dvd (cw_pos (by rw [hc]; exact hk)) hq.le hdv, ?_, ?_⟩
  · rw [horb.1, ← hl, List.rotate_length]
  · rw [horb.2 le_rfl, ← hl, List.take_length]

/-- **Application D (Böhm–Sontacchi; exact bijection).**  Let `q > 0`, `d ≠ 0` with
`q·d = 2^n − 3^k` and `0 < k`.  Then `x ↦` (parity word of length `n`) is a bijection from the
positive periodic points of `T_d(x) = x/2, (3x+d)/2` with period dividing `n` and exactly `k`
odd terms among `x, …, T_d^{n−1}x`, onto the words `w` of length `n` with `k` ones and `q ∣ c_w`;
the inverse is `w ↦ c_w/q`. -/
def boehmSontacchi {q d : ℤ} {n k : ℕ} (hq : 0 < q) (hd : d ≠ 0) (hD : q * d = 2 ^ n - 3 ^ k)
    (hk : 0 < k) : PerPts d n k ≃ GoodWords q n k where
  toFun x := ⟨pw d x.1 n, pw_length _ _ _, x.2.2.2,
    ⟨x.1, (q_mul_eq_cw hd (d_odd_of_perPts hD hk x.2.2.2) hD x.2.2.1 x.2.2.2).symm⟩⟩
  invFun w :=
    have h := goodWord_periodic hq hD hk w.2.1 w.2.2.1 w.2.2.2
    ⟨cw w.1 / q, h.1, h.2.1, by rw [h.2.2, w.2.2.1]⟩
  left_inv x := by
    apply Subtype.ext
    change cw (pw d x.1 n) / q = x.1
    rw [← q_mul_eq_cw hd (d_odd_of_perPts hD hk x.2.2.2) hD x.2.2.1 x.2.2.2]
    exact Int.mul_ediv_cancel_left _ hq.ne'
  right_inv w := by
    apply Subtype.ext
    exact (goodWord_periodic hq hD hk w.2.1 w.2.2.1 w.2.2.2).2.2

/-- The counting identity of Application D: `#{periodic points of type (n,k)} = #{w ∈ V_{n,k} :
q ∣ c_w}`. -/
theorem card_perPts_eq {q d : ℤ} {n k : ℕ} (hq : 0 < q) (hd : d ≠ 0)
    (hD : q * d = 2 ^ n - 3 ^ k) (hk : 0 < k) :
    Nat.card (PerPts d n k) = Nat.card (GoodWords q n k) :=
  Nat.card_congr (boehmSontacchi hq hd hD hk)

/-! ## Part 4. The deterministic core of Theorem G*

(4a) `exists_black_in_window` (Part 2).  (4b) `blackCount_ge`: at least `⌊N/L⌋` black sites among
the first `N` blocks of any lattice path.  (4c) `abs_cos_le_of_black`: at a black site
`|cos(π·x/Q)| ≤ cos(π/54)`.  (4d) `tilt_eq_one`, `ex_gamma_le`: the backward martingale
`E[γ^β(1−a)^{−B}] = 1` for any product measure on block letters, any colouring of a block by the
blocks after it.  (4e) `theoremGstar_core`: for the Bernoulli(p) product measure on pairs,
`E_p[Π_{mixed i}|cos π x_i|] ≤ (1 − 2p(1−p)(1 − cos(π/54)))^{⌊N/L⌋}`. -/

/-- Indicator of a black site. -/
noncomputable def blackInd (Q : ℕ) (t : ℤ) (ι : ℕ) (j : ℕ → ℕ) (i : ℕ) : ℕ :=
  haveI := Classical.dec (White Q (site t ι j i))
  if White Q (site t ι j i) then 0 else 1

/-- (4b) Among the first `N` sites of a lattice path, at least `⌊N/L⌋` are black. -/
theorem blackCount_ge {Q : ℕ} {t : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpQ : p ∣ Q) (hpt : ¬ (p : ℤ) ∣ t) {ι : ℕ} {j : ℕ → ℕ} (hj : IsPath j) (N : ℕ) :
    N / runL Q ≤ ∑ i ∈ Finset.range N, blackInd Q t ι j i := by
  classical
  set f : ℕ → ℕ := fun i => blackInd Q t ι j i with hf
  have hL : 0 < runL Q := by unfold runL; omega
  have key : ∀ M, M ≤ ∑ i ∈ Finset.range (M * runL Q), f i := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add]
      obtain ⟨s, hs, hb⟩ := exists_black_in_window hp hp5 hpQ hpt (ι := ι) hj (M * runL Q)
      have : 1 ≤ ∑ x ∈ Finset.range (runL Q), f (M * runL Q + x) := by
        have h1 : f (M * runL Q + s) = 1 := by simp [hf, blackInd, hb]
        calc 1 = f (M * runL Q + s) := h1.symm
          _ ≤ _ := Finset.single_le_sum (f := fun x => f (M * runL Q + x))
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
      omega
  calc N / runL Q ≤ ∑ i ∈ Finset.range (N / runL Q * runL Q), f i := key _
    _ ≤ ∑ i ∈ Finset.range N, f i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.div_mul_le_self N _))

/-- (4c) At a black site the cosine factor is at most `cos(π/54)`. -/
theorem abs_cos_le_of_black {Q : ℕ} (hQ : 0 < Q) {x : ℤ} (hx : ¬ White Q x) :
    |Real.cos (Real.pi * x / Q)| ≤ Real.cos (Real.pi / 54) := by
  rw [white_iff_bmod hQ] at hx
  push Not at hx
  set r := Int.bmod x Q with hr
  have h1 := Int.le_bmod (x := x) hQ
  have h2 := Int.bmod_lt (x := x) hQ
  rw [← hr] at h1 h2
  have hdvd : (Q : ℤ) ∣ x - r := by
    have : r ≡ x [ZMOD Q] := Int.bmod_emod
    exact (Int.ModEq.dvd this)
  obtain ⟨m, hm⟩ := hdvd
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hxr : Real.pi * x / Q = Real.pi * r / Q + m * Real.pi := by
    have : (x : ℝ) = r + Q * m := by
      have : x = r + Q * m := by linarith
      exact_mod_cast this
    rw [this]; field_simp
  have hm1 : |((-1 : ℝ)) ^ m| = 1 := by simp
  rw [hxr, Real.cos_add_int_mul_pi, abs_mul, hm1, one_mul]
  have habs : |(r : ℝ)| * 2 ≤ Q := by
    have : |r| * 2 ≤ Q := by
      have hq : ((Q : ℤ) + 1) / 2 * 2 ≤ Q + 1 := Int.ediv_mul_le _ (by norm_num)
      have hq' : (Q : ℤ) / 2 * 2 ≤ Q := Int.ediv_mul_le _ (by norm_num)
      rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    exact_mod_cast (by rw [← Int.cast_abs]; exact_mod_cast this : |(r : ℝ)| * 2 ≤ (Q : ℝ))
  have hbig : (Q : ℝ) ≤ 54 * |(r : ℝ)| := by
    have : (Q : ℤ) ≤ 54 * |r| := hx
    rw [← Int.cast_abs]; exact_mod_cast this
  have hy : Real.cos (Real.pi * r / Q) = Real.cos (Real.pi * |(r : ℝ)| / Q) := by
    rw [← Real.cos_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hQr]
  rw [hy]
  have hpi := Real.pi_pos
  have hlo : Real.pi / 54 ≤ Real.pi * |(r : ℝ)| / Q := by
    rw [le_div_iff₀ hQr]; nlinarith
  have hhi : Real.pi * |(r : ℝ)| / Q ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hQr]; nlinarith
  have hnn : 0 ≤ Real.cos (Real.pi * |(r : ℝ)| / Q) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le _ hhi
    have : 0 ≤ Real.pi * |(r : ℝ)| / Q := by positivity
    linarith
  rw [abs_of_nonneg hnn]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hlo

/-! ### (4d) The backward martingale for an abstract product measure -/

section Tilt

variable {α : Type*} [Fintype α]

/-- Expectation of `f` over lists of length `N` under the product measure with letter weights
`μ`.  The first letter is summed innermost, so that it is integrated given the later letters. -/
def Ex (μ : α → ℝ) : ℕ → (List α → ℝ) → ℝ
  | 0, f => f []
  | N + 1, f => Ex μ N (fun l => ∑ b, μ b * f (b :: l))

lemma Ex_congr (μ : α → ℝ) (N : ℕ) {f g : List α → ℝ}
    (h : ∀ l : List α, l.length = N → f l = g l) : Ex μ N f = Ex μ N g := by
  induction N generalizing f g with
  | zero => exact h [] rfl
  | succ N ih =>
    simp only [Ex]
    exact ih (fun l hl => Finset.sum_congr rfl (fun b _ => by rw [h (b :: l) (by simp [hl])]))

lemma Ex_mono {μ : α → ℝ} (hμ : ∀ b, 0 ≤ μ b) (N : ℕ) {f g : List α → ℝ}
    (h : ∀ l : List α, l.length = N → f l ≤ g l) : Ex μ N f ≤ Ex μ N g := by
  induction N generalizing f g with
  | zero => exact h [] rfl
  | succ N ih =>
    simp only [Ex]
    exact ih (fun l hl => Finset.sum_le_sum (fun b _ =>
      mul_le_mul_of_nonneg_left (h (b :: l) (by simp [hl])) (hμ b)))

lemma Ex_const_mul (μ : α → ℝ) (N : ℕ) (c : ℝ) (f : List α → ℝ) :
    Ex μ N (fun l => c * f l) = c * Ex μ N f := by
  induction N generalizing f with
  | zero => rfl
  | succ N ih =>
    simp only [Ex]
    rw [← ih]
    congr 1; funext l
    rw [Finset.mul_sum]; congr 1; funext b; ring

/-- `B l`: black sites among the blocks of `l` (block `b` of `b :: l` is black iff `black l`). -/
def nB (black : List α → Bool) : List α → ℕ
  | [] => 0
  | _ :: l => nB black l + if black l then 1 else 0

/-- `β l`: mixed blocks at black sites. -/
def nBeta (black : List α → Bool) (mixed : α → Bool) : List α → ℕ
  | [] => 0
  | b :: l => nBeta black mixed l + if black l && mixed b then 1 else 0

/-- **The backward martingale.**  With `s = μ(mixed)` and `a = s(1−γ) < 1`,
`E[γ^β·(1−a)^{−B}] = 1` for every colouring `black` of a block by the later blocks. -/
theorem tilt_eq_one {μ : α → ℝ} (hsum : ∑ b, μ b = 1) (black : List α → Bool)
    (mixed : α → Bool) (γ : ℝ) (ha : (∑ b, if mixed b then μ b else 0) * (1 - γ) < 1) (N : ℕ) :
    Ex μ N (fun l => γ ^ nBeta black mixed l /
      (1 - (∑ b, if mixed b then μ b else 0) * (1 - γ)) ^ nB black l) = 1 := by
  set s := ∑ b, if mixed b then μ b else 0 with hs
  have hpos : 0 < 1 - s * (1 - γ) := by linarith
  induction N with
  | zero => simp [Ex, nB, nBeta]
  | succ N ih =>
    simp only [Ex]
    refine (Ex_congr μ N ?_).trans ih
    intro l _
    simp only [nB, nBeta, pow_add]
    by_cases hb : black l
    · simp only [hb, Bool.true_and, ↓reduceIte, pow_one]
      have : ∑ b, μ b * (γ ^ nBeta black mixed l * γ ^ (if mixed b = true then 1 else 0) /
          ((1 - s * (1 - γ)) ^ nB black l * (1 - s * (1 - γ))))
          = (γ ^ nBeta black mixed l / (1 - s * (1 - γ)) ^ nB black l) *
            ((∑ b, μ b * γ ^ (if mixed b = true then 1 else 0)) / (1 - s * (1 - γ))) := by
        rw [Finset.sum_div, Finset.mul_sum]
        congr 1; funext b
        field_simp
      rw [this]
      have hsplit : ∑ b, μ b * γ ^ (if mixed b = true then 1 else 0) = 1 - s * (1 - γ) := by
        have hb' : ∀ b, μ b * γ ^ (if mixed b = true then 1 else 0)
            = μ b - (if mixed b then μ b else 0) * (1 - γ) := by
          intro b; split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun b _ => hb' b), Finset.sum_sub_distrib, ← Finset.sum_mul,
          hsum]
      rw [hsplit, div_self hpos.ne', mul_one]
    · simp only [hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]
      rw [← Finset.sum_mul, hsum, one_mul]

/-- If every list of length `N` has at least `M` black sites, `E[γ^β] ≤ (1−a)^M`. -/
theorem ex_gamma_le {μ : α → ℝ} (hμ : ∀ b, 0 ≤ μ b) (hsum : ∑ b, μ b = 1)
    (black : List α → Bool) (mixed : α → Bool) {γ : ℝ} (hγ : 0 ≤ γ)
    (ha : (∑ b, if mixed b then μ b else 0) * (1 - γ) < 1)
    (ha0 : 0 ≤ (∑ b, if mixed b then μ b else 0) * (1 - γ)) (N M : ℕ)
    (hB : ∀ l : List α, l.length = N → M ≤ nB black l) :
    Ex μ N (fun l => γ ^ nBeta black mixed l) ≤
      (1 - (∑ b, if mixed b then μ b else 0) * (1 - γ)) ^ M := by
  set a := (∑ b, if mixed b then μ b else 0) * (1 - γ) with haa
  have hpos : 0 < 1 - a := by linarith
  have h1 := tilt_eq_one hsum black mixed γ ha N
  rw [← haa] at h1
  calc Ex μ N (fun l => γ ^ nBeta black mixed l)
      ≤ Ex μ N (fun l => (1 - a) ^ M * (γ ^ nBeta black mixed l / (1 - a) ^ nB black l)) := by
        apply Ex_mono hμ
        intro l hl
        have hp : 0 < (1 - a) ^ nB black l := pow_pos hpos _
        rw [mul_div_assoc', le_div_iff₀ hp]
        have : (1 - a) ^ nB black l ≤ (1 - a) ^ M :=
          pow_le_pow_of_le_one hpos.le (by linarith) (hB l hl)
        exact mul_le_mul_of_nonneg_left this (pow_nonneg hγ _) |>.trans_eq (by ring)
    _ = (1 - a) ^ M := by rw [Ex_const_mul, h1, mul_one]

end Tilt

/-! ### (4e) Bernoulli blocks and the Collatz colouring -/

/-- Bernoulli(`p`) weight of a block `(x, y)` (two independent letters). -/
def μp (p : ℝ) (b : Bool × Bool) : ℝ := (if b.1 then p else 1 - p) * (if b.2 then p else 1 - p)

/-- A block is mixed if it is `01` or `10`. -/
def mixedB (b : Bool × Bool) : Bool := b.1 != b.2

lemma μp_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool × Bool) : 0 ≤ μp p b := by
  unfold μp; split_ifs <;> nlinarith

lemma μp_sum (p : ℝ) : ∑ b, μp p b = 1 := by
  simp [μp, Fintype.sum_prod_type]; ring

lemma μp_mixed (p : ℝ) : (∑ b, if mixedB b then μp p b else 0) = 2 * p * (1 - p) := by
  simp [μp, mixedB, Fintype.sum_prod_type]; ring

/-- Number of ones in a list of blocks. -/
def onesL : List (Bool × Bool) → ℕ
  | [] => 0
  | b :: l => (if b.1 then 1 else 0) + (if b.2 then 1 else 0) + onesL l

/-- The site numerator of the block in front of the suffix `l` (a word of `N` blocks): block
index `i = N − 1 − |l|`, `j_i = ones of l`. -/
def siteL (t : ℤ) (ι N : ℕ) (l : List (Bool × Bool)) : ℤ :=
  t * 2 ^ ι * 4 ^ (N - 1 - l.length) * 3 ^ onesL l

/-- The Collatz colouring: the block in front of `l` is black iff its site is not white. -/
def blackC (Q : ℕ) (t : ℤ) (ι N : ℕ) (l : List (Bool × Bool)) : Bool :=
  decide ¬ (54 * |Int.bmod (siteL t ι N l) Q| < (Q : ℤ))

/-- The pairing product `Π_{mixed i}|cos(π x_i)|`, `x_i = t·2^ι·4^i·3^{j_i}/Q`. -/
noncomputable def pc (Q : ℕ) (t : ℤ) (ι N : ℕ) : List (Bool × Bool) → ℝ
  | [] => 1
  | b :: l => pc Q t ι N l *
      (if mixedB b then |Real.cos (Real.pi * (siteL t ι N l : ℝ) / Q)| else 1)

lemma nB_eq_sum {α : Type*} (black : List α → Bool) (l : List α) :
    nB black l = ∑ i ∈ Finset.range l.length, if black (l.drop (i + 1)) then 1 else 0 := by
  induction l with
  | nil => simp [nB]
  | cons b l ih =>
    rw [nB, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    simp only [List.drop_succ_cons, zero_add, List.drop_zero]
    ring

lemma onesL_drop (l : List (Bool × Bool)) (m : ℕ) :
    onesL (l.drop (m + 1)) ≤ onesL (l.drop m) ∧ onesL (l.drop m) ≤ onesL (l.drop (m + 1)) + 2 := by
  induction l generalizing m with
  | nil => simp
  | cons b l ih =>
    cases m with
    | zero => simp only [List.drop_zero, List.drop_succ_cons, onesL]; split_ifs <;> omega
    | succ m => simpa using ih m

/-- The lattice path of a list of blocks: `j i` = ones after block `i`. -/
def jL (l : List (Bool × Bool)) (i : ℕ) : ℕ := onesL (l.drop (i + 1))

lemma jL_isPath (l : List (Bool × Bool)) : IsPath (jL l) := fun i => by
  have := onesL_drop l (i + 1); unfold jL; omega

lemma nB_blackC (Q : ℕ) (hQ : 0 < Q) (t : ℤ) (ι : ℕ) (l : List (Bool × Bool)) :
    nB (blackC Q t ι l.length) l = ∑ i ∈ Finset.range l.length, blackInd Q t ι (jL l) i := by
  rw [nB_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hs : siteL t ι l.length (l.drop (i + 1)) = site t ι (jL l) i := by
    simp only [siteL, site, jL, List.length_drop]
    congr 3; omega
  simp only [blackC, blackInd, hs]
  have hw := white_iff_bmod hQ (site t ι (jL l) i)
  by_cases h : White (Q : ℤ) (site t ι (jL l) i)
  · simp [h, hw.mp h]
  · have : ¬ 54 * |Int.bmod (site t ι (jL l) i) Q| < (Q : ℤ) := fun h' => h (hw.mpr h')
    simp [h, this]

lemma pc_nonneg (Q : ℕ) (t : ℤ) (ι N : ℕ) (l : List (Bool × Bool)) : 0 ≤ pc Q t ι N l := by
  induction l with
  | nil => simp [pc]
  | cons b l ih => simp only [pc]; split_ifs <;> positivity

lemma pc_le (Q : ℕ) (hQ : 0 < Q) (t : ℤ) (ι N : ℕ) (l : List (Bool × Bool)) :
    pc Q t ι N l ≤ Real.cos (Real.pi / 54) ^ nBeta (blackC Q t ι N) mixedB l := by
  have hγ : 0 ≤ Real.cos (Real.pi / 54) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;>
      linarith [Real.pi_pos]
  induction l with
  | nil => simp [pc, nBeta]
  | cons b l ih =>
    simp only [pc, nBeta, pow_add]
    apply mul_le_mul ih _ (by split_ifs <;> positivity) (pow_nonneg hγ _)
    by_cases hm : mixedB b
    · by_cases hb : blackC Q t ι N l
      · simp only [hm, hb, Bool.and_self, ↓reduceIte, pow_one]
        apply abs_cos_le_of_black hQ
        rw [white_iff_bmod hQ]
        simpa [blackC] using hb
      · simp only [hm, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pow_zero]
        exact Real.abs_cos_le_one _
    · simp [hm]

/-- **Theorem G\* (i), deterministic core, Bernoulli form.**  Let `θ = t/Q` with a prime
`p₀ ≥ 5`, `p₀ ∣ Q`, `p₀ ∤ t`, and `0 ≤ p ≤ 1`.  Under the Bernoulli(`p`) product measure on `N`
blocks (`Ex (μp p) N`), the pairing product satisfies
`E_p[Π_{mixed i}|cos π x_i|] ≤ (1 − 2p(1−p)(1 − cos(π/54)))^{⌊N/L⌋}`,
`L = ⌊log₄(Q/54)⌋ + 2`. -/
theorem theoremGstar_core {Q : ℕ} {t : ℤ} {p₀ : ℕ} (hp : p₀.Prime) (hp5 : 5 ≤ p₀)
    (hpQ : p₀ ∣ Q) (hpt : ¬ (p₀ : ℤ) ∣ t) (hQ : 0 < Q) (ι N : ℕ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) :
    Ex (μp p) N (pc Q t ι N) ≤
      (1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54))) ^ (N / runL Q) := by
  set γ := Real.cos (Real.pi / 54) with hγd
  have hγ0 : 0 ≤ γ := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [Real.pi_pos]
  have hγ1 : γ ≤ 1 := Real.cos_le_one _
  have hpp : 0 ≤ p * (1 - p) := by nlinarith
  have hpp' : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have ha : (∑ b, if mixedB b then μp p b else 0) * (1 - γ) < 1 := by
    rw [μp_mixed]; nlinarith
  have ha0 : 0 ≤ (∑ b, if mixedB b then μp p b else 0) * (1 - γ) := by
    rw [μp_mixed]; nlinarith
  have hB : ∀ l : List (Bool × Bool), l.length = N → N / runL Q ≤ nB (blackC Q t ι N) l := by
    intro l hl
    subst hl
    rw [nB_blackC Q hQ]
    exact blackCount_ge hp hp5 hpQ hpt (jL_isPath l) l.length
  calc Ex (μp p) N (pc Q t ι N)
      ≤ Ex (μp p) N (fun l => γ ^ nBeta (blackC Q t ι N) mixedB l) :=
        Ex_mono (μp_nonneg h0 h1) N (fun l _ => pc_le Q hQ t ι N l)
    _ ≤ _ := ex_gamma_le (μp_nonneg h0 h1) (μp_sum p) _ _ hγ0 ha ha0 N _ hB
    _ = _ := by rw [μp_mixed]

/-- Theorem G\* (i) and (ii), conditional on the two steps not formalised here: the pairing
inequality `hPair` (Tao's pairing, `|E_p[g·e(θc_w)]| ≤ E_p[Π_{mixed}|cos π x_i|]`) and, for the
type form, the tilt `|Φ_{n,k}(θ)| ≤ (n+1)·C(n,k)·|E_{k/n}[…]|` (`P_{k/n}(V_{n,k}) ≥ 1/(n+1)`).
Here `Z` is the quantity being bounded and `K ≥ 0` the tilt factor (`K = 1` for (i)). -/
theorem theoremGstar_of_pairing {Q : ℕ} {t : ℤ} {p₀ : ℕ} (hp : p₀.Prime) (hp5 : 5 ≤ p₀)
    (hpQ : p₀ ∣ Q) (hpt : ¬ (p₀ : ℤ) ∣ t) (hQ : 0 < Q) (ι N : ℕ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {Z K : ℝ} (hK : 0 ≤ K) (hPair : Z ≤ K * Ex (μp p) N (pc Q t ι N)) :
    Z ≤ K * (1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54))) ^ (N / runL Q) :=
  hPair.trans (mul_le_mul_of_nonneg_left (theoremGstar_core hp hp5 hpQ hpt hQ ι N h0 h1) hK)

end CollatzConjecture.Ledger.OffCoherentDecay
