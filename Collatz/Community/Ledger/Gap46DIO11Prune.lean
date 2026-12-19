import Mathlib

/-! Gap46 DIO11 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO11 pricing (after DIO10 sequence).
Eleven-term bracket B11 coeffs 1,2,4,...,1024 over
p <= q <= r <= s <= u <= v <= w <= x <= y <= z,
S11 = (2/3)^a * B11. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 1024*(2/3)^z < 2e-9 for z >= 67 (sharp).
Any DIO11 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO11Prune

def dio11B (p q r s u v w x y z : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z

def dio11S (a p q r s u v w x y z : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio11B p q r s u v w x y z

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio11_factor (a p q r s u v w x y z : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z)
      = dio11S a p q r s u v w x y z := by
  unfold dio11S dio11B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio11B_bounds (p q r s u v w x y z : ℕ) :
    1 ≤ dio11B p q r s u v w x y z ∧ dio11B p q r s u v w x y z ≤ 2047 := by
  unfold dio11B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z]

theorem dio11B_gt_one (p q r s u v w x y z : ℕ) :
    1 < dio11B p q r s u v w x y z := by
  unfold dio11B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z]

theorem dio11B_sharp (p q r s u v w x y z : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio11B p q r s u v w x y z
      ∧ dio11B p q r s u v w x y z ≤ 1 + 2046 * (2 / 3 : ℚ) ^ p := by
  unfold dio11B
  have h := fun n => (pow_two_thirds_pos n).le
  have hq := pow_two_thirds_antitone hpq
  have hr := pow_two_thirds_antitone (le_trans hpq hqr)
  have hs := pow_two_thirds_antitone (le_trans (le_trans hpq hqr) hrs)
  have hu := pow_two_thirds_antitone (le_trans (le_trans (le_trans hpq hqr) hrs) hsu)
  have hv := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv)
  have hw := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw)
  have hx := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx)
  have hy := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy)
  have hz := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z]

theorem dio11S_bounds (a p q r s u v w x y z : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio11S a p q r s u v w x y z
      ∧ dio11S a p q r s u v w x y z ≤ 2047 * (2 / 3 : ℚ) ^ a := by
  unfold dio11S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio11B_bounds p q r s u v w x y z
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio11B p q r s u v w x y z :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio11B p q r s u v w x y z
        ≤ (2 / 3 : ℚ) ^ a * 2047 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 2047 * (2 / 3 : ℚ) ^ a := by ring

theorem dio11_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z : ℕ)
    (hV : V = dio11S a p q r s u v w x y z + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio11S a p q r s u v w x y z
      ∧ dio11S a p q r s u v w x y z ≤ V + eps' := by
  constructor <;> linarith

theorem dio11_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z →
      ¬ (V - bnd ≤ dio11S a p q r s u v w x y z
        ∧ dio11S a p q r s u v w x y z ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ ∃ theta : ℚ,
        V = dio11S a p q r s u v w x y z + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, hpq, hqr, hrs, hsu, huv,
    hvw, hwx, hxy, hyz, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z hpq hqr hrs hsu huv hvw hwx hxy hyz
    (dio11_mem_interval V theta bnd eps' a p q r s u v w x y z hV hlo hhi)

theorem dio11_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio11S a p q r s u v w x y z
        ∧ dio11S a p q r s u v w x y z ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ ∃ theta : ℚ,
        V = dio11S a p q r s u v w x y z + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio11_prune V bnd eps'
  intro a p q r s u v w x y z hpq hqr hrs hsu huv hvw hwx hxy hyz hmem
  exact hcert a p q r s u v w x y z hpq hqr hrs hsu huv hvw hwx hxy hyz
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio11_trunc_z (z : ℕ) (hz : 67 ≤ z) :
    1024 * (2 / 3 : ℚ) ^ z < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ z ≤ (2 / 3 : ℚ) ^ 67 :=
    pow_two_thirds_antitone hz
  have hnum : 1024 * (2 / 3 : ℚ) ^ 67 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO11Prune
