import Mathlib

/-! Gap46 DIO7 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h bin49 DIO7 pricing (slice13).
Seven-term bracket
  B7 = 1 + 2*(2/3)^p + 4*(2/3)^q + 8*(2/3)^r
         + 16*(2/3)^s + 32*(2/3)^u + 64*(2/3)^v,
  0 <= p <= q <= r <= s <= u <= v,  S7 = (2/3)^a * B7.
Factorization, bounds, sharp bounds, interval membership,
prune contrapositive, cert/tol forms, truncation.
Any DIO7 enumeration is a certificate hypothesis only,
NOT Lean-checked here; identifications and x < 2^49 are
NOT established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO7Prune

def dio7B (p q r s u v : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q
    + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s
    + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v

def dio7S (a p q r s u v : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio7B p q r s u v

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio7_factor (a p q r s u v : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p)
        + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r)
        + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u)
        + 64 * (2 / 3 : ℚ) ^ (a + v)
      = dio7S a p q r s u v := by
  unfold dio7S dio7B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio7B_bounds (p q r s u v : ℕ) :
    1 ≤ dio7B p q r s u v ∧ dio7B p q r s u v ≤ 127 := by
  unfold dio7B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v]

theorem dio7B_gt_one (p q r s u v : ℕ) : 1 < dio7B p q r s u v := by
  unfold dio7B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v]

theorem dio7B_sharp (p q r s u v : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hsu : s ≤ u) (huv : u ≤ v) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio7B p q r s u v
      ∧ dio7B p q r s u v ≤ 1 + 126 * (2 / 3 : ℚ) ^ p := by
  unfold dio7B
  have h := fun n => (pow_two_thirds_pos n).le
  have hq := pow_two_thirds_antitone hpq
  have hr := pow_two_thirds_antitone (le_trans hpq hqr)
  have hs := pow_two_thirds_antitone
    (le_trans (le_trans hpq hqr) hrs)
  have hu := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans hpq hqr) hrs) hsu)
  have hv := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv)
  constructor <;> linarith [h q, h r, h s, h u, h v]

theorem dio7S_bounds (a p q r s u v : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio7S a p q r s u v
      ∧ dio7S a p q r s u v ≤ 127 * (2 / 3 : ℚ) ^ a := by
  unfold dio7S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio7B_bounds p q r s u v
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio7B p q r s u v :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio7B p q r s u v
        ≤ (2 / 3 : ℚ) ^ a * 127 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 127 * (2 / 3 : ℚ) ^ a := by ring

theorem dio7_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v : ℕ)
    (hV : V = dio7S a p q r s u v + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio7S a p q r s u v
      ∧ dio7S a p q r s u v ≤ V + eps' := by
  constructor <;> linarith

theorem dio7_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v → ¬ (V - bnd ≤ dio7S a p q r s u v
        ∧ dio7S a p q r s u v ≤ V + eps')) :
    ¬ ∃ a p q r s u v : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ ∃ theta : ℚ, V = dio7S a p q r s u v + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, hpq, hqr, hrs, hsu, huv,
    theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v hpq hqr hrs hsu huv
    (dio7_mem_interval V theta bnd eps' a p q r s u v hV hlo hhi)

theorem dio7_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio7S a p q r s u v
        ∧ dio7S a p q r s u v ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ ∃ theta : ℚ, V = dio7S a p q r s u v + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio7_prune V bnd eps'
  intro a p q r s u v hpq hqr hrs hsu huv hmem
  exact hcert a p q r s u v hpq hqr hrs hsu huv
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio7_trunc_v (v : ℕ) (hv : 60 ≤ v) :
    64 * (2 / 3 : ℚ) ^ v < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ v ≤ (2 / 3 : ℚ) ^ 60 :=
    pow_two_thirds_antitone hv
  have hnum : 64 * (2 / 3 : ℚ) ^ 60 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO7Prune
