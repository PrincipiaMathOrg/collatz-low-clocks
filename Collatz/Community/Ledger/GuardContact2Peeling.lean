import Mathlib.Tactic.Ring

/-!
Guard contact-2 forced prefix peeling (lean-c9517201afac),
specified by tcejvan19 in n-1e29952e48 / n-3911b09a52.

Finite congruence form of `S = sum_i 2^i (2/3)^(o_i) = -25/27`
in `Z_2`, modulo `2^81`: with `inv3 = (2^83+1)/3` (so
`3 * inv3 = 2^83 + 1`, i.e. `inv3` is `1/3` modulo `2^81`),
the hypothesis is

  `2^81 ∣ psum o e + 25 * inv3^3`,

where `psum o e = sum_{i<e} 2^(i + o i) * inv3^(o i)` and `o`
is nondecreasing.  Peeling distinct term valuations
`a_i = i + o_i` (strictly increasing) against the residual
valuations `0, 2, 3, 5, 8, 10, 12, ..., 80` forces

  `o_0..o_40 = 0, 1, 1, 2, 4, 5, 6, ..., 40`.

Consequences `e >= 42` and `P >= 74` are derived under the
explicit contact-offset hypothesis `o 40 + 2 <= e` and the
integer form of `rho = 2^(e+1) (2/3)^P < 1`, namely
`2^(e+1+P) < 3^P`.

Scope: this is the peeling interface only.  The bulk shell sum,
counting interfaces, and every link from the guard congruence
to `StepOnS` / `noDivergentOrbit` remain explicit gaps in the
source note; neither callback is discharged and Collatz is
not proved.
-/

namespace GuardContact2Peeling

theorem dvd_add_int {d a b : Int} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by rw [hx, hy]; ring⟩

theorem dvd_sub_int {d a b : Int} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a - b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by rw [hx, hy]; ring⟩

/-- Inverse of `3` modulo `2^81`: `3 * inv3 = 2^83 + 1`. -/
def inv3 : Nat := (2 ^ 83 + 1) / 3

theorem three_mul_inv3 : 3 * inv3 = 2 ^ 83 + 1 := by decide

theorem inv3_odd_nat : inv3 % 2 = 1 := by decide

theorem odd_inv3_int : Odd (inv3 : Int) := by
  refine ⟨((inv3 - 1) / 2 : Nat), ?_⟩
  have h := inv3_odd_nat
  have hpos : 0 < inv3 := by decide
  have : inv3 = 2 * ((inv3 - 1) / 2) + 1 := by omega
  exact_mod_cast this

theorem odd_pow_inv3 (n : Nat) : Odd ((inv3 : Int) ^ n) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := odd_inv3_int
      refine ⟨2 * a * b + a + b, ?_⟩
      rw [pow_succ, ha, hb]
      ring

/-- The forced prefix values. -/
def oStar (i : Nat) : Nat := if i = 2 ∨ i = 3 then i - 1 else i

/-- Residual 2-adic valuations at each peeling step. -/
def rStar (k : Nat) : Nat :=
  if k = 0 then 0 else if k = 1 then 2 else if k = 2 then 3
  else if k = 3 then 5 else 2 * k

/-- Odd unit part of the residual at each peeling step. -/
def uStar (k : Nat) : Int :=
  if k = 0 then -25 * (inv3 : Int) ^ 3
  else if k = 1 then -13 * (inv3 : Int) ^ 3
  else if k = 2 then -11 * (inv3 : Int) ^ 3
  else if k = 3 then -5 * (inv3 : Int) ^ 3
  else -((inv3 : Int) ^ (k - 1))

theorem oStar_of_ge_five {i : Nat} (hi : 5 <= i) : oStar i = i := by
  simp [oStar, show ¬ (i = 2 ∨ i = 3) by omega]

theorem rStar_eq (k : Nat) : rStar k = k + oStar k := by
  unfold rStar oStar
  by_cases h0 : k = 0
  · simp [h0]
  by_cases h1 : k = 1
  · simp [h0, h1]
  by_cases h2 : k = 2
  · simp [h0, h1, h2]
  by_cases h3 : k = 3
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
    omega

theorem rStar_le {k : Nat} (hk : k <= 40) : rStar k <= 80 := by
  unfold rStar
  split_ifs <;> omega

theorem odd_uStar (k : Nat) : Odd (uStar k) := by
  obtain ⟨a, ha⟩ := odd_pow_inv3 3
  unfold uStar
  split_ifs with h0 h1 h2 h3
  · exact ⟨-25 * a - 13, by rw [ha]; ring⟩
  · exact ⟨-13 * a - 7, by rw [ha]; ring⟩
  · exact ⟨-11 * a - 6, by rw [ha]; ring⟩
  · exact ⟨-5 * a - 3, by rw [ha]; ring⟩
  · obtain ⟨b, hb⟩ := odd_pow_inv3 (k - 1)
    exact ⟨-b - 1, by rw [hb]; ring⟩

/-- One term `2^(i + o i) * inv3^(o i)`, the finite-congruence
form of `2^i (2/3)^(o i)`. -/
def term (o : Nat → Nat) (i : Nat) : Int :=
  (2 : Int) ^ (i + o i) * (inv3 : Int) ^ (o i)

/-- Partial sum over `i < n`. -/
def psum (o : Nat → Nat) : Nat → Int
  | 0 => 0
  | n + 1 => psum o n + term o n

/-- Claimed residual `2^(rStar k) * uStar k`. -/
def claim (k : Nat) : Int := (2 : Int) ^ (rStar k) * uStar k

/-- Residual `-25/27 - sum_{i<k} term oStar i` in congruence form. -/
def resid (k : Nat) : Int :=
  -(25 * (inv3 : Int) ^ 3) - psum oStar k

theorem pow2_dvd_pow2 {m n : Nat} (h : m <= n) :
    (2 : Int) ^ m ∣ (2 : Int) ^ n := by
  refine ⟨(2 : Int) ^ (n - m), ?_⟩
  rw [← pow_add]
  congr 1
  omega

theorem dvd_of_pow2_le {m : Nat} (hm : m <= 81) {x : Int}
    (h : (2 : Int) ^ 81 ∣ x) : (2 : Int) ^ m ∣ x :=
  dvd_trans (pow2_dvd_pow2 hm) h

/-- The peeling step difference is a multiple of `3 * inv3 - 1`. -/
theorem claim_step_dvd (k : Nat) :
    (2 : Int) ^ 81 ∣ (claim k - term oStar k - claim (k + 1)) := by
  have h3 : (3 : Int) * inv3 - 1 = (2 : Int) ^ 81 * 4 := by
    have h := three_mul_inv3
    have h' : (3 : Int) * inv3 = (2 : Int) ^ 83 + 1 := by
      exact_mod_cast h
    rw [h']
    ring
  have key : ∀ q : Int, claim k - term oStar k - claim (k + 1)
      = ((3 : Int) * inv3 - 1) * q →
      (2 : Int) ^ 81 ∣ (claim k - term oStar k - claim (k + 1)) := by
    intro q hq
    rw [hq, h3]
    exact ⟨4 * q, by ring⟩
  by_cases h0 : k = 0
  · subst h0
    apply key (9 * (inv3 : Int) ^ 2 + 3 * inv3 + 1)
    simp [claim, term, oStar, rStar, uStar]
    ring
  by_cases h1 : k = 1
  · subst h1
    apply key (12 * (inv3 : Int) ^ 2 + 4 * inv3)
    simp [claim, term, oStar, rStar, uStar]
    ring
  by_cases h2 : k = 2
  · subst h2
    apply key (24 * (inv3 : Int) ^ 2 + 8 * inv3)
    simp [claim, term, oStar, rStar, uStar]
    ring
  by_cases h3' : k = 3
  · subst h3'
    apply key (32 * (inv3 : Int) ^ 2)
    simp [claim, term, oStar, rStar, uStar]
    ring
  · -- k >= 4: claim k = -2^(2k) inv3^(k-1), term = 2^(2k) inv3^k,
    -- claim (k+1) = -2^(2k+2) inv3^k.
    have hk4 : 4 <= k := by omega
    apply key ((2 : Int) ^ (2 * k) * (inv3 : Int) ^ (k - 1))
    have ho : oStar k = k := by
      unfold oStar
      rw [if_neg (by omega)]
    have ho1 : oStar (k + 1) = k + 1 := by
      unfold oStar
      rw [if_neg (by omega)]
    have hr : rStar k = 2 * k := by
      unfold rStar
      rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3']
    have hr1 : rStar (k + 1) = 2 * (k + 1) := by
      unfold rStar
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    have hu : uStar k = -((inv3 : Int) ^ (k - 1)) := by
      unfold uStar
      rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3']
    have hu1 : uStar (k + 1) = -((inv3 : Int) ^ k) := by
      unfold uStar
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      simp
    have hpow : (inv3 : Int) ^ k = (inv3 : Int) ^ (k - 1) * inv3 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
    simp only [claim, term, ho, hr, hr1, hu, hu1]
    rw [hpow, show k + k = 2 * k by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring

/-- Residual formula: `resid k ≡ 2^(rStar k) * uStar k (mod 2^81)`. -/
theorem resid_congr : ∀ k : Nat, k <= 40 →
    (2 : Int) ^ 81 ∣ (resid k - claim k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [resid, claim, psum, rStar, uStar]
  | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hstep := claim_step_dvd k
      have heq : resid (k + 1) - claim (k + 1)
          = (resid k - claim k)
            + (claim k - term oStar k - claim (k + 1)) := by
        simp [resid, psum]
        ring
      rw [heq]
      exact dvd_add_int ih' hstep

theorem not_dvd_two_pow_succ_mul_odd {r : Nat} {u : Int}
    (hu : Odd u) : ¬ (2 : Int) ^ (r + 1) ∣ (2 : Int) ^ r * u := by
  rintro ⟨c, hc⟩
  have hc' : (2 : Int) ^ r * u = (2 : Int) ^ r * (2 * c) := by
    rw [hc, pow_succ]
    ring
  have hu2 : u = 2 * c :=
    mul_left_cancel₀ (pow_ne_zero r (by norm_num : (2 : Int) ≠ 0)) hc'
  obtain ⟨m, hm⟩ := hu
  omega

theorem psum_ext {o : Nat → Nat} :
    ∀ k : Nat, (∀ i : Nat, i < k → o i = oStar i) →
      psum o k = psum oStar k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro h
      simp only [psum]
      rw [ih (fun i hi => h i (by omega))]
      congr 1
      unfold term
      rw [h k (by omega)]

/-- Term valuations are strictly increasing for nondecreasing `o`. -/
theorem valuation_strict {o : Nat → Nat}
    (hmono : ∀ i j : Nat, i <= j → o i <= o j)
    {i j : Nat} (hij : i < j) : i + o i < j + o j := by
  have := hmono i j (by omega)
  omega

theorem tail_dvd {o : Nat → Nat}
    (hmono : ∀ i j : Nat, i <= j → o i <= o j) (k : Nat) :
    ∀ e : Nat, k <= e →
      (2 : Int) ^ (k + o k) ∣ (psum o e - psum o k) := by
  intro e
  induction e with
  | zero =>
      intro hk
      have : k = 0 := by omega
      subst this
      simp
  | succ e ih =>
      intro hk
      by_cases hke : k = e + 1
      · subst hke
        simp
      · have hke' : k <= e := by omega
        have h1 := ih hke'
        have h2 : (2 : Int) ^ (k + o k) ∣ term o e := by
          unfold term
          apply dvd_trans (pow2_dvd_pow2 (show k + o k <= e + o e by
            have := hmono k e hke'
            omega))
          exact dvd_mul_right _ _
        have heq : psum o (e + 1) - psum o k
            = (psum o e - psum o k) + term o e := by
          simp [psum]
          ring
        rw [heq]
        exact dvd_add_int h1 h2

theorem tail_sub_term_dvd {o : Nat → Nat}
    (hmono : ∀ i j : Nat, i <= j → o i <= o j) (k : Nat) :
    ∀ e : Nat, k < e →
      (2 : Int) ^ (k + o k + 1) ∣ (psum o e - psum o k - term o k) := by
  intro e
  induction e with
  | zero => intro hk; omega
  | succ e ih =>
      intro hk
      by_cases hke : k = e
      · subst hke
        simp [psum]
      · have hke' : k < e := by omega
        have h1 := ih hke'
        have h2 : (2 : Int) ^ (k + o k + 1) ∣ term o e := by
          unfold term
          apply dvd_trans (pow2_dvd_pow2 (show k + o k + 1 <= e + o e by
            have := hmono k e (by omega)
            omega))
          exact dvd_mul_right _ _
        have heq : psum o (e + 1) - psum o k - term o k
            = (psum o e - psum o k - term o k) + term o e := by
          simp [psum]
          ring
        rw [heq]
        exact dvd_add_int h1 h2

/-- One peeling step: the congruence and the forced prefix below
`k` force `o k = oStar k`. -/
theorem peel_step {o : Nat → Nat} {e k : Nat}
    (hmono : ∀ i j : Nat, i <= j → o i <= o j)
    (he : k < e) (hk : k <= 40)
    (hcong : (2 : Int) ^ 81 ∣ (psum o e + 25 * (inv3 : Int) ^ 3))
    (hpre : ∀ i : Nat, i < k → o i = oStar i) :
    o k = oStar k := by
  -- Tail T and residual R agree modulo 2^81.
  have hpre' : psum o k = psum oStar k := psum_ext k hpre
  have htail_resid : (2 : Int) ^ 81 ∣
      ((psum o e - psum o k) - claim k) := by
    have h1 : (2 : Int) ^ 81 ∣
        ((psum o e - psum o k) - resid k) := by
      have heq : (psum o e - psum o k) - resid k
          = psum o e + 25 * (inv3 : Int) ^ 3 := by
        simp only [resid, hpre']
        ring
      rw [heq]
      exact hcong
    have h2 := resid_congr k hk
    have heq : (psum o e - psum o k) - claim k
        = ((psum o e - psum o k) - resid k) + (resid k - claim k) := by
      ring
    rw [heq]
    exact dvd_add_int h1 h2
  -- Hence the valuation a = k + o k equals rStar k.
  have hr_le : rStar k <= 80 := rStar_le hk
  have ha_eq : k + o k = rStar k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- a < r: tail is 2^a * odd modulo 2^(a+1), claim is 0 there.
      have hm : k + o k + 1 <= 81 := by omega
      have h1 := dvd_of_pow2_le hm htail_resid
      have h2 := tail_sub_term_dvd hmono k e he
      have h3 : (2 : Int) ^ (k + o k + 1) ∣ claim k := by
        unfold claim
        apply dvd_trans (pow2_dvd_pow2 (show k + o k + 1 <= rStar k by omega))
        exact dvd_mul_right _ _
      have h4 : (2 : Int) ^ (k + o k + 1) ∣ term o k := by
        have heq : term o k
            = ((psum o e - psum o k) - claim k)
              - (psum o e - psum o k - term o k) + claim k := by ring
        rw [heq]
        exact dvd_add_int (dvd_sub_int h1 h2) h3
      unfold term at h4
      exact not_dvd_two_pow_succ_mul_odd (odd_pow_inv3 (o k)) h4
    · -- a > r: tail is 0 modulo 2^(r+1), claim is 2^r * odd there.
      have hm : rStar k + 1 <= 81 := by omega
      have h1 := dvd_of_pow2_le hm htail_resid
      have h2 : (2 : Int) ^ (rStar k + 1) ∣ (psum o e - psum o k) :=
        dvd_trans (pow2_dvd_pow2 (show rStar k + 1 <= k + o k by omega))
          (tail_dvd hmono k e (by omega))
      have h3 : (2 : Int) ^ (rStar k + 1) ∣ claim k := by
        have heq : claim k
            = (psum o e - psum o k)
              - ((psum o e - psum o k) - claim k) := by ring
        rw [heq]
        exact dvd_sub_int h2 h1
      unfold claim at h3
      exact not_dvd_two_pow_succ_mul_odd (odd_uStar k) h3
  have := rStar_eq k
  omega

/-- Forced prefix: `o i = oStar i` for all `i <= 40`. -/
theorem forced_prefix {o : Nat → Nat} {e : Nat}
    (hmono : ∀ i j : Nat, i <= j → o i <= o j)
    (he : 40 < e)
    (hcong : (2 : Int) ^ 81 ∣ (psum o e + 25 * (inv3 : Int) ^ 3)) :
    ∀ i : Nat, i <= 40 → o i = oStar i := by
  have aux : ∀ k : Nat, k <= 41 → ∀ i : Nat, i < k → o i = oStar i := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
        intro hk i hi
        by_cases hik : i < k
        · exact ih (by omega) i hik
        · have hik' : i = k := by omega
          subst hik'
          exact peel_step hmono (by omega) (by omega) hcong
            (ih (by omega))
  intro i hi
  exact aux 41 (by omega) i (by omega)

/-- Explicit prefix values. -/
theorem forced_prefix_values {o : Nat → Nat} {e : Nat}
    (hmono : ∀ i j : Nat, i <= j → o i <= o j)
    (he : 40 < e)
    (hcong : (2 : Int) ^ 81 ∣ (psum o e + 25 * (inv3 : Int) ^ 3)) :
    o 0 = 0 ∧ o 1 = 1 ∧ o 2 = 1 ∧ o 3 = 2 ∧ o 4 = 4
      ∧ (∀ i : Nat, 5 <= i → i <= 40 → o i = i) := by
  have h := forced_prefix hmono he hcong
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h 0 (by omega); simpa [oStar] using this
  · have := h 1 (by omega); simpa [oStar] using this
  · have := h 2 (by omega); simpa [oStar] using this
  · have := h 3 (by omega); simpa [oStar] using this
  · have := h 4 (by omega); simpa [oStar] using this
  · intro i hi1 hi2
    rw [h i hi2, oStar_of_ge_five hi1]

/-- Rho threshold: `2^(43+P) < 3^P` forces `P >= 74`. -/
theorem rho_threshold {e P : Nat} (he : 42 <= e)
    (hrho : 2 ^ (e + 1 + P) < 3 ^ P) : 74 <= P := by
  by_contra hP
  push_neg at hP
  have h1 : 3 ^ P * 2 ^ (73 - P) <= 3 ^ 73 := by
    calc 3 ^ P * 2 ^ (73 - P) <= 3 ^ P * 3 ^ (73 - P) := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by omega) _
      _ = 3 ^ 73 := by
          rw [← pow_add]
          congr 1
          omega
  have h2 : 3 ^ 73 < 2 ^ 116 := by decide
  have h3 : 3 ^ P * 2 ^ (73 - P) < 2 ^ (43 + P) * 2 ^ (73 - P) := by
    calc 3 ^ P * 2 ^ (73 - P) <= 3 ^ 73 := h1
      _ < 2 ^ 116 := h2
      _ = 2 ^ (43 + P) * 2 ^ (73 - P) := by
          rw [← pow_add]
          congr 1
          omega
  have h4 : 3 ^ P < 2 ^ (43 + P) :=
    Nat.lt_of_mul_lt_mul_right h3
  have h5 : 2 ^ (43 + P) <= 2 ^ (e + 1 + P) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Consequences under the explicit contact-offset and rho
hypotheses: `e >= 42` and `P >= 74`. -/
theorem consequences {o : Nat → Nat} {e P : Nat}
    (hmono : ∀ i j : Nat, i <= j → o i <= o j)
    (he : 40 < e)
    (hcong : (2 : Int) ^ 81 ∣ (psum o e + 25 * (inv3 : Int) ^ 3))
    (hcontact : o 40 + 2 <= e)
    (hrho : 2 ^ (e + 1 + P) < 3 ^ P) :
    42 <= e ∧ 74 <= P := by
  have ho40 : o 40 = 40 := by
    have h := forced_prefix hmono he hcong 40 (by omega)
    rw [oStar_of_ge_five (by omega)] at h
    exact h
  have he42 : 42 <= e := by omega
  exact ⟨he42, rho_threshold he42 hrho⟩

#print axioms forced_prefix
#print axioms forced_prefix_values
#print axioms consequences

end GuardContact2Peeling
