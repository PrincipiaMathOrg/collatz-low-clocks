import Mathlib

/-! Gap46 DIO10 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h bin46 DIO10 pricing (slice17 after bin47 closes).
Ten-term bracket
  B10 = 1 + 2*(2/3)^p + 4*(2/3)^q + 8*(2/3)^r
         + 16*(2/3)^s + 32*(2/3)^u + 64*(2/3)^v
         + 128*(2/3)^w + 256*(2/3)^x + 512*(2/3)^y,
  p <= q <= r <= s <= u <= v <= w <= x <= y,  S10 = (2/3)^a * B10.
Factorization, bounds, sharp bounds, interval membership,
prune contrapositive, cert/tol forms, truncation.
Any DIO10 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x < 2^46 are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO10Prune

def dio10B (p q r s u v w x y : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q
    + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s
    + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v
    + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x
    + 512 * (2 / 3 : ℚ) ^ y

def dio10S (a p q r s u v w x y : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio10B p q r s u v w x y

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio10_factor (a p q r s u v w x y : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p)
        + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r)
        + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u)
        + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w)
        + 256 * (2 / 3 : ℚ) ^ (a + x)
        + 512 * (2 / 3 : ℚ) ^ (a + y)
      = dio10S a p q r s u v w x y := by
  unfold dio10S dio10B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
    pow_add, pow_add]
  ring

theorem dio10B_bounds (p q r s u v w x y : ℕ) :
    1 ≤ dio10B p q r s u v w x y ∧ dio10B p q r s u v w x y ≤ 1023 := by
  unfold dio10B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y]

theorem dio10B_gt_one (p q r s u v w x y : ℕ) :
    1 < dio10B p q r s u v w x y := by
  unfold dio10B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y]

theorem dio10B_sharp (p q r s u v w x y : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x)
    (hxy : x ≤ y) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio10B p q r s u v w x y
      ∧ dio10B p q r s u v w x y ≤ 1 + 1022 * (2 / 3 : ℚ) ^ p := by
  unfold dio10B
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
  have hy := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans
      (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y]

theorem dio10S_bounds (a p q r s u v w x y : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio10S a p q r s u v w x y
      ∧ dio10S a p q r s u v w x y ≤ 1023 * (2 / 3 : ℚ) ^ a := by
  unfold dio10S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio10B_bounds p q r s u v w x y
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio10B p q r s u v w x y :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio10B p q r s u v w x y
        ≤ (2 / 3 : ℚ) ^ a * 1023 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 1023 * (2 / 3 : ℚ) ^ a := by ring

theorem dio10_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y : ℕ)
    (hV : V = dio10S a p q r s u v w x y + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio10S a p q r s u v w x y
      ∧ dio10S a p q r s u v w x y ≤ V + eps' := by
  constructor <;> linarith

theorem dio10_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y →
      ¬ (V - bnd ≤ dio10S a p q r s u v w x y
        ∧ dio10S a p q r s u v w x y ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ ∃ theta : ℚ,
        V = dio10S a p q r s u v w x y + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, hpq, hqr, hrs, hsu, huv,
    hvw, hwx, hxy, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y hpq hqr hrs hsu huv hvw hwx hxy
    (dio10_mem_interval V theta bnd eps' a p q r s u v w x y hV hlo hhi)

theorem dio10_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio10S a p q r s u v w x y
        ∧ dio10S a p q r s u v w x y ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ ∃ theta : ℚ,
        V = dio10S a p q r s u v w x y + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio10_prune V bnd eps'
  intro a p q r s u v w x y hpq hqr hrs hsu huv hvw hwx hxy hmem
  exact hcert a p q r s u v w x y hpq hqr hrs hsu huv hvw hwx hxy
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio10_trunc_y (y : ℕ) (hy : 65 ≤ y) :
    512 * (2 / 3 : ℚ) ^ y < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ y ≤ (2 / 3 : ℚ) ^ 65 :=
    pow_two_thirds_antitone hy
  have hnum : 512 * (2 / 3 : ℚ) ^ 65 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO10Prune
