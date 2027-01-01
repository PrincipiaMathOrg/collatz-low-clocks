import Mathlib

/-! Gap46 DIO9 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h bin47 DIO9 pricing (think-5c3c18f3d697).
Nine-term bracket
  B9 = 1 + 2*(2/3)^p + 4*(2/3)^q + 8*(2/3)^r
         + 16*(2/3)^s + 32*(2/3)^u + 64*(2/3)^v
         + 128*(2/3)^w + 256*(2/3)^x,
  p <= q <= r <= s <= u <= v <= w <= x,  S9 = (2/3)^a * B9.
Factorization, bounds, sharp bounds, interval membership,
prune contrapositive, cert/tol forms, truncation.
Any DIO9 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x < 2^47 are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO9Prune

def dio9B (p q r s u v w x : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q
    + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s
    + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v
    + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x

def dio9S (a p q r s u v w x : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio9B p q r s u v w x

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio9_factor (a p q r s u v w x : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p)
        + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r)
        + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u)
        + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w)
        + 256 * (2 / 3 : ℚ) ^ (a + x)
      = dio9S a p q r s u v w x := by
  unfold dio9S dio9B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
    pow_add]
  ring

theorem dio9B_bounds (p q r s u v w x : ℕ) :
    1 ≤ dio9B p q r s u v w x ∧ dio9B p q r s u v w x ≤ 511 := by
  unfold dio9B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x]

theorem dio9B_gt_one (p q r s u v w x : ℕ) :
    1 < dio9B p q r s u v w x := by
  unfold dio9B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x]

theorem dio9B_sharp (p q r s u v w x : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio9B p q r s u v w x
      ∧ dio9B p q r s u v w x ≤ 1 + 510 * (2 / 3 : ℚ) ^ p := by
  unfold dio9B
  have h := fun n => (pow_two_thirds_pos n).le
  have hq := pow_two_thirds_antitone hpq
  have hr := pow_two_thirds_antitone (le_trans hpq hqr)
  have hs := pow_two_thirds_antitone (le_trans (le_trans hpq hqr) hrs)
  have hu := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans hpq hqr) hrs) hsu)
  have hv := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv)
  have hw := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs)
      hsu) huv) hvw)
  have hx := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr)
      hrs) hsu) huv) hvw) hwx)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x]

theorem dio9S_bounds (a p q r s u v w x : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio9S a p q r s u v w x
      ∧ dio9S a p q r s u v w x ≤ 511 * (2 / 3 : ℚ) ^ a := by
  unfold dio9S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio9B_bounds p q r s u v w x
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio9B p q r s u v w x :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio9B p q r s u v w x
        ≤ (2 / 3 : ℚ) ^ a * 511 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 511 * (2 / 3 : ℚ) ^ a := by ring

theorem dio9_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x : ℕ)
    (hV : V = dio9S a p q r s u v w x + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio9S a p q r s u v w x
      ∧ dio9S a p q r s u v w x ≤ V + eps' := by
  constructor <;> linarith

theorem dio9_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v → v ≤ w → w ≤ x →
      ¬ (V - bnd ≤ dio9S a p q r s u v w x
        ∧ dio9S a p q r s u v w x ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ ∃ theta : ℚ,
        V = dio9S a p q r s u v w x + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, hpq, hqr, hrs, hsu, huv, hvw,
    hwx, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x hpq hqr hrs hsu huv hvw hwx
    (dio9_mem_interval V theta bnd eps' a p q r s u v w x hV hlo hhi)

theorem dio9_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v → v ≤ w → w ≤ x →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio9S a p q r s u v w x
        ∧ dio9S a p q r s u v w x ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ ∃ theta : ℚ,
        V = dio9S a p q r s u v w x + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio9_prune V bnd eps'
  intro a p q r s u v w x hpq hqr hrs hsu huv hvw hwx hmem
  exact hcert a p q r s u v w x hpq hqr hrs hsu huv hvw hwx
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio9_trunc_x (x : ℕ) (hx : 64 ≤ x) :
    256 * (2 / 3 : ℚ) ^ x < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ x ≤ (2 / 3 : ℚ) ^ 64 :=
    pow_two_thirds_antitone hx
  have hnum : 256 * (2 / 3 : ℚ) ^ 64 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO9Prune
