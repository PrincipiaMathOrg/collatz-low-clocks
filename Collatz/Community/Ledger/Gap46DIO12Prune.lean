import Mathlib

/-! Gap46 DIO12 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO12 pricing (after DIO11 sequence).
Twelve-term bracket B12 coeffs 1,2,4,...,2048 over
p <= q <= r <= s <= u <= v <= w <= x <= y <= z <= aa,
S12 = (2/3)^a * B12. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 2048*(2/3)^aa < 2e-9 for aa >= 69 (sharp).
Any DIO12 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO12Prune

def dio12B (p q r s u v w x y z aa : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa

def dio12S (a p q r s u v w x y z aa : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio12B p q r s u v w x y z aa

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio12_factor (a p q r s u v w x y z aa : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa)
      = dio12S a p q r s u v w x y z aa := by
  unfold dio12S dio12B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio12B_bounds (p q r s u v w x y z aa : ℕ) :
    1 ≤ dio12B p q r s u v w x y z aa ∧ dio12B p q r s u v w x y z aa ≤ 4095 := by
  unfold dio12B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa]

theorem dio12B_gt_one (p q r s u v w x y z aa : ℕ) :
    1 < dio12B p q r s u v w x y z aa := by
  unfold dio12B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa]

theorem dio12B_sharp (p q r s u v w x y z aa : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio12B p q r s u v w x y z aa
      ∧ dio12B p q r s u v w x y z aa ≤ 1 + 4094 * (2 / 3 : ℚ) ^ p := by
  unfold dio12B
  have h := fun n => (pow_two_thirds_pos n).le
  have hq := pow_two_thirds_antitone (hpq)
  have hr := pow_two_thirds_antitone (le_trans (hpq) hqr)
  have hs := pow_two_thirds_antitone (le_trans (le_trans (hpq) hqr) hrs)
  have hu := pow_two_thirds_antitone (le_trans (le_trans (le_trans (hpq) hqr) hrs) hsu)
  have hv := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (hpq) hqr) hrs) hsu) huv)
  have hw := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (hpq) hqr) hrs) hsu) huv) hvw)
  have hx := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (hpq) hqr) hrs) hsu) huv) hvw) hwx)
  have hy := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (hpq) hqr) hrs) hsu) huv) hvw) hwx) hxy)
  have hz := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (hpq) hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz)
  have haa := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (hpq) hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa]

theorem dio12S_bounds (a p q r s u v w x y z aa : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio12S a p q r s u v w x y z aa
      ∧ dio12S a p q r s u v w x y z aa ≤ 4095 * (2 / 3 : ℚ) ^ a := by
  unfold dio12S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio12B_bounds p q r s u v w x y z aa
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio12B p q r s u v w x y z aa :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio12B p q r s u v w x y z aa
        ≤ (2 / 3 : ℚ) ^ a * 4095 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 4095 * (2 / 3 : ℚ) ^ a := by ring

theorem dio12_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa : ℕ)
    (hV : V = dio12S a p q r s u v w x y z aa + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio12S a p q r s u v w x y z aa
      ∧ dio12S a p q r s u v w x y z aa ≤ V + eps' := by
  constructor <;> linarith

theorem dio12_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa →
      ¬ (V - bnd ≤ dio12S a p q r s u v w x y z aa
        ∧ dio12S a p q r s u v w x y z aa ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ ∃ theta : ℚ,
        V = dio12S a p q r s u v w x y z aa + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa
    (dio12_mem_interval V theta bnd eps' a p q r s u v w x y z aa hV hlo hhi)

theorem dio12_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio12S a p q r s u v w x y z aa
        ∧ dio12S a p q r s u v w x y z aa ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ ∃ theta : ℚ,
        V = dio12S a p q r s u v w x y z aa + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio12_prune V bnd eps'
  intro a p q r s u v w x y z aa hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa hmem
  exact hcert a p q r s u v w x y z aa hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio12_trunc_aa (aa : ℕ) (haa : 69 ≤ aa) :
    2048 * (2 / 3 : ℚ) ^ aa < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ aa ≤ (2 / 3 : ℚ) ^ 69 :=
    pow_two_thirds_antitone haa
  have hnum : 2048 * (2 / 3 : ℚ) ^ 69 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO12Prune
