import Mathlib

/-! Gap46 DIO8 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h bin48 DIO8 certificate lean-6b19d00ed8c8.
Eight-term bracket
  B8 = 1 + 2*(2/3)^p + 4*(2/3)^q + 8*(2/3)^r
         + 16*(2/3)^s + 32*(2/3)^u + 64*(2/3)^v + 128*(2/3)^w,
  p <= q <= r <= s <= u <= v <= w,  S8 = (2/3)^a * B8.
Factorization, bounds, sharp bounds, interval membership,
prune contrapositive, cert/tol forms, truncation.
Any DIO8 enumeration (273,012,673 nodes, survive/fallback0)
is a certificate hypothesis only, NOT Lean-checked here;
identifications and x < 2^48 are NOT established in Lean;
no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO8Prune

def dio8B (p q r s u v w : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q
    + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s
    + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v
    + 128 * (2 / 3 : ℚ) ^ w

def dio8S (a p q r s u v w : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio8B p q r s u v w

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio8_factor (a p q r s u v w : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p)
        + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r)
        + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u)
        + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w)
      = dio8S a p q r s u v w := by
  unfold dio8S dio8B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio8B_bounds (p q r s u v w : ℕ) :
    1 ≤ dio8B p q r s u v w ∧ dio8B p q r s u v w ≤ 255 := by
  unfold dio8B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w]

theorem dio8B_gt_one (p q r s u v w : ℕ) : 1 < dio8B p q r s u v w := by
  unfold dio8B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w]

theorem dio8B_sharp (p q r s u v w : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio8B p q r s u v w
      ∧ dio8B p q r s u v w ≤ 1 + 254 * (2 / 3 : ℚ) ^ p := by
  unfold dio8B
  have h := fun n => (pow_two_thirds_pos n).le
  have hq := pow_two_thirds_antitone hpq
  have hr := pow_two_thirds_antitone (le_trans hpq hqr)
  have hs := pow_two_thirds_antitone (le_trans (le_trans hpq hqr) hrs)
  have hu := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans hpq hqr) hrs) hsu)
  have hv := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv)
  have hw := pow_two_thirds_antitone
    (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w]

theorem dio8S_bounds (a p q r s u v w : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio8S a p q r s u v w
      ∧ dio8S a p q r s u v w ≤ 255 * (2 / 3 : ℚ) ^ a := by
  unfold dio8S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio8B_bounds p q r s u v w
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio8B p q r s u v w :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio8B p q r s u v w
        ≤ (2 / 3 : ℚ) ^ a * 255 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 255 * (2 / 3 : ℚ) ^ a := by ring

theorem dio8_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w : ℕ)
    (hV : V = dio8S a p q r s u v w + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio8S a p q r s u v w
      ∧ dio8S a p q r s u v w ≤ V + eps' := by
  constructor <;> linarith

theorem dio8_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v → v ≤ w → ¬ (V - bnd ≤ dio8S a p q r s u v w
        ∧ dio8S a p q r s u v w ≤ V + eps')) :
    ¬ ∃ a p q r s u v w : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ v ≤ w ∧ ∃ theta : ℚ, V = dio8S a p q r s u v w + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, hpq, hqr, hrs, hsu, huv, hvw,
    theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w hpq hqr hrs hsu huv hvw
    (dio8_mem_interval V theta bnd eps' a p q r s u v w hV hlo hhi)

theorem dio8_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v → v ≤ w →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio8S a p q r s u v w
        ∧ dio8S a p q r s u v w ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ v ≤ w ∧ ∃ theta : ℚ, V = dio8S a p q r s u v w + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio8_prune V bnd eps'
  intro a p q r s u v w hpq hqr hrs hsu huv hvw hmem
  exact hcert a p q r s u v w hpq hqr hrs hsu huv hvw
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio8_trunc_w (w : ℕ) (hw : 62 ≤ w) :
    128 * (2 / 3 : ℚ) ^ w < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ w ≤ (2 / 3 : ℚ) ^ 62 :=
    pow_two_thirds_antitone hw
  have hnum : 128 * (2 / 3 : ℚ) ^ 62 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO8Prune
