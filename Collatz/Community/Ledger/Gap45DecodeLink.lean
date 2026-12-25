import Mathlib
import Collatz.Community.Ledger.WordValuePair

/-! Gap45 decode link (delegate lean-db539d02cb0e stage 4).
The even positions d j (j = 0..44) of the gap-45 word give
O_{j+1} = d j - j, the number of odd positions before the
(j+1)-st even.  With this O, the O_m sum
S = sum_{m=1}^{45} 2^(m-1) (2/3)^(O_m) equals termwise the
left sum in WordValuePair.pair_identity, O is monotone, and
a pair with word-value difference 1 satisfies
S = 8 + 9 * (gap-43 complement sum) + 1 / 3^(l-45).
Identification of 9 * (gap-43 sum) with ((K+1) * 2^l) /
3^(l-45) for the paper K, and of the D-scan read with the
decode parity (B_t formula), are NOT proved here.  Nothing
here proves S-cover Below, persistence, or Collatz. -/

namespace CollatzConjecture.Gap45DecodeLink

open Collatz.Community.Ledger.WordValueDecode
open Collatz.Community.Ledger.WordValuePair

/-- S = sum_{m=1}^{45} 2^(m-1) (2/3)^(O_m), indexed m+1.
Same definition as Gap45OmEquation.omSum. -/
def omSum (O : ℕ → ℕ) : ℚ :=
  ∑ m ∈ Finset.range 45, (2 : ℚ) ^ m * (2 / 3) ^ (O (m + 1))

/-- O_m from even positions d: odds before m-th even. -/
def omOf (d : ℕ → ℕ) (m : ℕ) : ℕ := d (m - 1) - (m - 1)

theorem le_of_strictMono {d : ℕ → ℕ} (hd : StrictMono d)
    (j : ℕ) : j ≤ d j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
      have h := hd (Nat.lt_succ_self j)
      have heq : d (j + 1) = d j.succ := rfl
      omega

theorem omOf_succ (d : ℕ → ℕ) (j : ℕ) :
    omOf d (j + 1) = d j - j := by
  unfold omOf
  simp

/-- Termwise identity: 2^j (2/3)^(d j - j)
= 3^(j - d j) 2^(d j) when j ≤ d j. -/
theorem term_identity {d : ℕ → ℕ} (hd : StrictMono d) (j : ℕ) :
    (2 : ℚ) ^ j * (2 / 3) ^ (omOf d (j + 1))
      = (3 : ℚ) ^ ((j : ℤ) - (d j : ℤ)) * 2 ^ (d j) := by
  rw [omOf_succ]
  obtain ⟨e, he⟩ : ∃ e, d j = j + e :=
    ⟨d j - j, by have := le_of_strictMono hd j; omega⟩
  have hsub : d j - j = e := by omega
  rw [hsub, he]
  have hexp : ((j : ℤ) - ((j + e : ℕ) : ℤ)) = -(e : ℤ) := by
    push_cast
    ring
  rw [hexp, zpow_neg, zpow_natCast, div_pow, pow_add]
  field_simp

/-- The O_m sum is the pair-identity left sum. -/
theorem omSum_omOf_eq {d : ℕ → ℕ} (hd : StrictMono d) :
    omSum (omOf d)
      = ∑ j ∈ Finset.range 45,
          (3 : ℚ) ^ ((j : ℤ) - (d j : ℤ)) * 2 ^ (d j) := by
  unfold omSum
  apply Finset.sum_congr rfl
  intro j _
  exact term_identity hd j

/-- O from strictly monotone even positions is monotone. -/
theorem monotone_omOf {d : ℕ → ℕ} (hd : StrictMono d) :
    Monotone (omOf d) := by
  apply monotone_nat_of_le_succ
  intro m
  rcases eq_or_lt_of_le (Nat.zero_le m) with hm | hm
  · subst hm
    simp [omOf]
  · have hstep : d (m - 1) < d m := hd (by omega)
    have hle := le_of_strictMono hd m
    have hle' := le_of_strictMono hd (m - 1)
    unfold omOf
    have e1 : m + 1 - 1 = m := by omega
    rw [e1]
    omega

/-- Decode link: a gap45/gap43 pair (partition hypotheses as
in pair_identity) with word-value difference 1 satisfies
the exact O_m equation in complement-sum form, and in
particular S > 8.  The K-identification and B_t scan
identification remain unproved. -/
theorem omSum_eq_of_pair (l : ℕ) (hl : 45 ≤ l)
    (p q c d : ℕ → ℕ)
    (hp : StrictMono p) (hq : StrictMono q)
    (hc : StrictMono c) (hd : StrictMono d)
    (hplt : ∀ j : ℕ, j < l - 43 → p j < l)
    (hqlt : ∀ j : ℕ, j < l - 45 → q j < l)
    (hclt : ∀ j : ℕ, j < 43 → c j < l)
    (hdlt : ∀ j : ℕ, j < 45 → d j < l)
    (hpdisj : ∀ i : ℕ, i < l - 43 → ∀ j : ℕ, j < 43 → p i ≠ c j)
    (hqdisj : ∀ i : ℕ, i < l - 45 → ∀ j : ℕ, j < 45 → q i ≠ d j)
    (hpcover : ∀ t : ℕ, t < l →
      (∃ i : ℕ, i < l - 43 ∧ p i = t) ∨
      (∃ j : ℕ, j < 43 ∧ c j = t))
    (hqcover : ∀ t : ℕ, t < l →
      (∃ i : ℕ, i < l - 45 ∧ q i = t) ∨
      (∃ j : ℕ, j < 45 ∧ d j = t))
    (hdiff : (wordValue (l - 45) q : ℚ)
      - (wordValue (l - 43) p : ℚ) = 1) :
    omSum (omOf d)
      = 8 + 9 * (∑ i ∈ Finset.range 43,
            (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i))
        + 1 / (3 : ℚ) ^ (l - 45) ∧ 8 < omSum (omOf d) := by
  have hpair := pair_identity l hl p q c d hp hq hc hd
    hplt hqlt hclt hdlt hpdisj hqdisj hpcover hqcover
  rw [hdiff] at hpair
  have hpow : (0 : ℚ) < (3 : ℚ) ^ (l - 45) :=
    pow_pos (by norm_num) _
  have hsum_pos : 0 < ∑ i ∈ Finset.range 43,
      (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i) := by
    apply Finset.sum_pos
    · intro i _
      positivity
    · exact ⟨0, by simp⟩
  constructor
  · rw [omSum_omOf_eq hd]
    have h3 : (3 : ℚ) ^ (l - 45) ≠ 0 := ne_of_gt hpow
    field_simp
    linarith [hpair]
  · rw [omSum_omOf_eq hd]
    have h3 : (3 : ℚ) ^ (l - 45) ≠ 0 := ne_of_gt hpow
    have heq : (∑ j ∈ Finset.range 45,
          (3 : ℚ) ^ ((j : ℤ) - (d j : ℤ)) * 2 ^ (d j))
        = 8 + 9 * (∑ i ∈ Finset.range 43,
            (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i))
          + 1 / (3 : ℚ) ^ (l - 45) := by
      field_simp
      linarith [hpair]
    rw [heq]
    have : (0 : ℚ) < 1 / (3 : ℚ) ^ (l - 45) := by positivity
    linarith [hsum_pos, this]

end CollatzConjecture.Gap45DecodeLink
