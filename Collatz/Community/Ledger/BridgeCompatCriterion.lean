/-! m>=17 bridge compat criterion + density arithmetic
(lean-fabc9772bb23), after think-fa5ff53a8bbe / n-efe9e6bbdd,
building on tcejvan19's sparse gates.

Plain significance: verification/formalization of the exact
compatibility criterion, not a new mechanism. For exact H=6 gate
(o <= 9 odds) and bridge (m >= 17, o' odds, O = o+o' >= 11), the
Diophantine compat equation ta + 3^o' t = Z0 + S l0 with
S = 2^(n+4) 3^(10-o) has an integer solution with l0 % 3 != 0
iff ta = Z0 (mod 3^(10-o)) and ta != Z0 (mod 3^(11-o)).
The t mod 81 bridge congruence is automatic in the application
(cg = 1, n-efe9e6bbdd); here it enters as an explicit predicate
hypothesis `auto81`, since catalogue definitions are ledger-heavy
(hybrid policy). Density per pair is 3^(6-O), period 3^(O-6);
exact per-m density sums m=17..33 enter as an explicit enumeration
hypothesis in scaled-integer form. No callback discharged: the
rigorous compat fiber bound and pointwise helper existence remain
open, and density << 2/3 would only show this shape cannot close
Sparse Remaining materially. -/

namespace BridgeCompatCriterion

/-- 2^k mod 3 is 1 or 2. -/
theorem pow2_mod3 (k : Nat) : (2 : Int) ^ k % 3 = 1 ∨ (2 : Int) ^ k % 3 = 2 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [Int.pow_succ]
    rcases ih with h | h <;> rw [Int.mul_emod, h] <;> decide

/-- If 3 ∣ c * l and c % 3 ∈ {1,2} then 3 ∣ l. -/
theorem three_dvd_of_mul {c l : Int} (hc : c % 3 = 1 ∨ c % 3 = 2)
    (h : (3 : Int) ∣ c * l) : (3 : Int) ∣ l := by
  obtain ⟨k, hk⟩ := h
  have hmod : (c * l) % 3 = 0 := by rw [hk]; omega
  rw [Int.mul_emod] at hmod
  have hl : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  rcases hc with hc | hc <;> rcases hl with hl | hl | hl <;>
    rw [hc, hl] at hmod
  · exact Int.dvd_of_emod_eq_zero hl
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)
  · exact Int.dvd_of_emod_eq_zero hl
  · exact absurd hmod (by decide)
  · exact absurd hmod (by decide)

/-- Solve c * l ≡ D (mod 3^k) when c % 3 ∈ {1,2}, by induction on k. -/
theorem solve_pow3 (c : Int) (hc : c % 3 = 1 ∨ c % 3 = 2) (k : Nat) (D : Int) :
    ∃ l : Int, (3 : Int) ^ k ∣ c * l - D := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨l, e, he⟩ := ih
    -- choose s ∈ {0,1,2} with 3 ∣ e + c * s
    have hs : ∃ s : Int, (3 : Int) ∣ e + c * s := by
      have he3 : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
      rcases hc with hc | hc <;> rcases he3 with h3 | h3 | h3
      · exact ⟨0, Int.dvd_of_emod_eq_zero (by omega)⟩
      · exact ⟨2, Int.dvd_of_emod_eq_zero (by
          rw [Int.add_emod, Int.mul_emod, hc, h3]; decide)⟩
      · exact ⟨1, Int.dvd_of_emod_eq_zero (by
          rw [Int.add_emod, Int.mul_emod, hc, h3]; decide)⟩
      · exact ⟨0, Int.dvd_of_emod_eq_zero (by omega)⟩
      · exact ⟨1, Int.dvd_of_emod_eq_zero (by
          rw [Int.add_emod, Int.mul_emod, hc, h3]; decide)⟩
      · exact ⟨2, Int.dvd_of_emod_eq_zero (by
          rw [Int.add_emod, Int.mul_emod, hc, h3]; decide)⟩
    obtain ⟨s, f, hf⟩ := hs
    refine ⟨l + (3 : Int) ^ k * s, f, ?_⟩
    have h1 : c * (l + (3 : Int) ^ k * s) - D
        = (3 : Int) ^ k * (e + c * s) := by
      have : c * (l + (3 : Int) ^ k * s) - D
          = (c * l - D) + (3 : Int) ^ k * (c * s) := by
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm c ((3 : Int) ^ k), Int.mul_assoc]; omega
      rw [this, he, Int.mul_add]
    rw [h1, hf, Int.pow_succ, ← Int.mul_assoc]

/-- The m>=17 compat criterion (Diophantine core).
`P` is the bridge t mod 81 congruence, automatic in the application
via `auto81`. -/
theorem compat_iff {n o op : Nat} (ho : o ≤ 9) (hO : 11 ≤ o + op)
    (ta Z0 : Int) (P : Int → Prop)
    (auto81 : ∀ t l0 : Int,
      ta + (3 : Int) ^ op * t
        = Z0 + ((2 : Int) ^ (n + 4) * (3 : Int) ^ (10 - o)) * l0 → P t) :
    (∃ t l0 : Int,
      ta + (3 : Int) ^ op * t
        = Z0 + ((2 : Int) ^ (n + 4) * (3 : Int) ^ (10 - o)) * l0
      ∧ l0 % 3 ≠ 0 ∧ P t)
    ↔ (ta - Z0) % (3 : Int) ^ (10 - o) = 0
      ∧ (ta - Z0) % (3 : Int) ^ (11 - o) ≠ 0 := by
  obtain ⟨d, hd : 10 - o = d⟩ : ∃ d : Nat, 10 - o = d := ⟨10 - o, rfl⟩
  rw [hd] at auto81 ⊢
  have hd1 : 1 ≤ d := by omega
  have hop : d + 1 ≤ op := by omega
  have h11 : 11 - o = d + 1 := by omega
  rw [h11]
  constructor
  · rintro ⟨t, l0, heq, hl0, -⟩
    have hD : ta - Z0
        = ((2 : Int) ^ (n + 4) * (3 : Int) ^ d) * l0 - (3 : Int) ^ op * t := by
      omega
    constructor
    · -- both terms divisible by 3^d
      have h1 : (3 : Int) ^ d ∣ ((2 : Int) ^ (n + 4) * (3 : Int) ^ d) * l0 :=
        ⟨(2 : Int) ^ (n + 4) * l0, by rw [Int.mul_comm ((2 : Int) ^ (n + 4)) ((3 : Int) ^ d), Int.mul_assoc]⟩
      have h2 : (3 : Int) ^ d ∣ (3 : Int) ^ op * t := by
        refine ⟨(3 : Int) ^ (op - d) * t, ?_⟩
        rw [← Int.mul_assoc, ← Int.pow_add]
        congr 2
        omega
      have h3 : (3 : Int) ^ d ∣ ta - Z0 := by
        rw [hD]; exact Int.dvd_sub h1 h2
      exact Int.emod_eq_zero_of_dvd h3
    · intro hmod
      have hDvd : (3 : Int) ^ (d + 1) ∣ ta - Z0 :=
        Int.dvd_of_emod_eq_zero hmod
      have h2 : (3 : Int) ^ (d + 1) ∣ (3 : Int) ^ op * t := by
        refine ⟨(3 : Int) ^ (op - (d + 1)) * t, ?_⟩
        rw [← Int.mul_assoc, ← Int.pow_add]
        congr 2
        omega
      have h1 : (3 : Int) ^ (d + 1)
          ∣ ((2 : Int) ^ (n + 4) * (3 : Int) ^ d) * l0 := by
        have := Int.dvd_add hDvd h2
        rw [hD] at this
        have he : ((2 : Int) ^ (n + 4) * (3 : Int) ^ d) * l0
            - (3 : Int) ^ op * t + (3 : Int) ^ op * t
            = ((2 : Int) ^ (n + 4) * (3 : Int) ^ d) * l0 := by omega
        rwa [he] at this
      -- cancel 3^d: 3 ∣ 2^(n+4) * l0, hence 3 ∣ l0, contradiction
      obtain ⟨k, hk⟩ := h1
      have hk2 : (3 : Int) ^ d * ((2 : Int) ^ (n + 4) * l0)
          = (3 : Int) ^ d * (3 * k) := by
        rw [Int.pow_succ (3 : Int) d] at hk
        have e1 : ((2 : Int) ^ (n + 4) * (3 : Int) ^ d) * l0
            = (3 : Int) ^ d * ((2 : Int) ^ (n + 4) * l0) := by
          rw [Int.mul_comm ((2 : Int) ^ (n + 4)) ((3 : Int) ^ d), Int.mul_assoc]
        rw [e1] at hk
        rw [hk, Int.mul_assoc]
      have hpos : (0 : Int) < (3 : Int) ^ d := by
        exact Int.pow_pos (by decide)
      have h3dvd : (3 : Int) ∣ (2 : Int) ^ (n + 4) * l0 :=
        ⟨k, Int.eq_of_mul_eq_mul_left (by omega : (3 : Int) ^ d ≠ 0) hk2⟩
      have hl3 : (3 : Int) ∣ l0 :=
        three_dvd_of_mul (pow2_mod3 (n + 4)) h3dvd
      exact hl0 (Int.emod_eq_zero_of_dvd hl3)
  · rintro ⟨hmod1, hmod2⟩
    obtain ⟨D', hD'⟩ := Int.dvd_of_emod_eq_zero hmod1
    -- D' not divisible by 3
    have hD'3 : ¬ (3 : Int) ∣ D' := by
      intro h3
      obtain ⟨k, hk⟩ := h3
      apply hmod2
      apply Int.emod_eq_zero_of_dvd
      refine ⟨k, ?_⟩
      rw [hD', hk, Int.pow_succ, Int.mul_assoc]
    obtain ⟨l0, t, ht⟩ := solve_pow3 ((2 : Int) ^ (n + 4))
      (pow2_mod3 (n + 4)) (op - d) D'
    -- ht : 2^(n+4) * l0 - D' = 3^(op-d) * t
    have heq : ta + (3 : Int) ^ op * t
        = Z0 + ((2 : Int) ^ (n + 4) * (3 : Int) ^ d) * l0 := by
      have hpow : (3 : Int) ^ op = (3 : Int) ^ d * (3 : Int) ^ (op - d) := by
        rw [← Int.pow_add]; congr 1; omega
      have e1 : ((2 : Int) ^ (n + 4) * (3 : Int) ^ d) * l0
          = (3 : Int) ^ d * ((2 : Int) ^ (n + 4) * l0) := by
        rw [Int.mul_comm ((2 : Int) ^ (n + 4)) ((3 : Int) ^ d), Int.mul_assoc]
      rw [hpow, e1]
      have ht2 : (2 : Int) ^ (n + 4) * l0 = D' + (3 : Int) ^ (op - d) * t := by
        omega
      rw [ht2, Int.mul_add]
      have e2 : (3 : Int) ^ d * ((3 : Int) ^ (op - d) * t)
          = ((3 : Int) ^ d * (3 : Int) ^ (op - d)) * t := by
        rw [Int.mul_assoc]
      rw [e2]
      omega
    refine ⟨t, l0, heq, ?_, auto81 t l0 heq⟩
    intro hl0
    -- if 3 ∣ l0 then 3^(d+1) ∣ ta - Z0, contradiction
    have hl3 : (3 : Int) ∣ l0 := Int.dvd_of_emod_eq_zero hl0
    obtain ⟨k, hk⟩ := hl3
    apply hmod2
    apply Int.emod_eq_zero_of_dvd
    refine ⟨(2 : Int) ^ (n + 4) * k
      - (3 : Int) ^ (op - (d + 1)) * t, ?_⟩
    have hpow : (3 : Int) ^ op
        = (3 : Int) ^ (d + 1) * (3 : Int) ^ (op - (d + 1)) := by
      rw [← Int.pow_add]; congr 1; omega
    have hD : ta - Z0
        = ((2 : Int) ^ (n + 4) * (3 : Int) ^ d) * l0 - (3 : Int) ^ op * t := by
      omega
    rw [hD, hk, hpow, Int.pow_succ (3 : Int) d, Int.mul_sub]
    congr 1 <;> ac_rfl

/-- Period 3^(O-6) is at least 243 for O >= 11, so density
3^(6-O) = 1 / 3^(O-6) <= 1/243 in cross-multiplied form. -/
theorem period_ge {O : Nat} (hO : 11 ≤ O) : 243 ≤ 3 ^ (O - 6) := by
  have h : 3 ^ 5 ≤ 3 ^ (O - 6) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h5 : 3 ^ 5 = 243 := by decide
  omega

/-- Exact per-m density sums m=17..33 (scaled by 10^12, from
density.c enumeration in n-efe9e6bbdd) as explicit enumeration
hypothesis, plus geometric tail at decay rate 0.03/m: total
density sum < 2/3 in cross-multiplied scaled form. This is an
estimate input, not a proved tail bound: the rigorous compat
fiber bound is the missing lemma. -/
theorem census_of_enumeration
    (sum17_33 tail34 : Nat)
    (hsum : sum17_33 = 298162744)
    (htail : tail34 ≤ 847769071) :
    3 * (sum17_33 + tail34) < 2 * 10 ^ 12 := by
  omega

/-- Scaled sums: m=17..24 and m=25..33 separately. -/
theorem sums_split : 94539473 + 203623271 = 298162744 := by decide

end BridgeCompatCriterion

#print axioms BridgeCompatCriterion.compat_iff
#print axioms BridgeCompatCriterion.census_of_enumeration
