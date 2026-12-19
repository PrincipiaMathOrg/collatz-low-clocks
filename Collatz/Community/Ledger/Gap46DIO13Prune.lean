import Mathlib

/-! Gap46 DIO13 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO13 pricing (after DIO11 sequence).
Thirteen-term bracket B13 coeffs 1,2,4,...,4096 over
p <= q <= r <= s <= u <= v <= w <= x <= y <= z <= aa <= ab,
S13 = (2/3)^a * B13. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 4096*(2/3)^ab < 2e-9 for ab >= 70 (sharp).
Any DIO13 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO13Prune

def dio13B (p q r s u v w x y z aa ab : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa + 4096 * (2 / 3 : ℚ) ^ ab

def dio13S (a p q r s u v w x y z aa ab : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio13B p q r s u v w x y z aa ab

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio13_factor (a p q r s u v w x y z aa ab : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa) + 4096 * (2 / 3 : ℚ) ^ (a + ab)
      = dio13S a p q r s u v w x y z aa ab := by
  unfold dio13S dio13B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio13B_bounds (p q r s u v w x y z aa ab : ℕ) :
    1 ≤ dio13B p q r s u v w x y z aa ab ∧ dio13B p q r s u v w x y z aa ab ≤ 8191 := by
  unfold dio13B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa, h1 ab]

theorem dio13B_gt_one (p q r s u v w x y z aa ab : ℕ) :
    1 < dio13B p q r s u v w x y z aa ab := by
  unfold dio13B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab]

theorem dio13B_sharp (p q r s u v w x y z aa ab : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haab : aa ≤ ab) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio13B p q r s u v w x y z aa ab
      ∧ dio13B p q r s u v w x y z aa ab ≤ 1 + 8190 * (2 / 3 : ℚ) ^ p := by
  unfold dio13B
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
  have hab := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (hpq) hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haab)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab]

theorem dio13S_bounds (a p q r s u v w x y z aa ab : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio13S a p q r s u v w x y z aa ab
      ∧ dio13S a p q r s u v w x y z aa ab ≤ 8191 * (2 / 3 : ℚ) ^ a := by
  unfold dio13S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio13B_bounds p q r s u v w x y z aa ab
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio13B p q r s u v w x y z aa ab :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio13B p q r s u v w x y z aa ab
        ≤ (2 / 3 : ℚ) ^ a * 8191 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 8191 * (2 / 3 : ℚ) ^ a := by ring

theorem dio13_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa ab : ℕ)
    (hV : V = dio13S a p q r s u v w x y z aa ab + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio13S a p q r s u v w x y z aa ab
      ∧ dio13S a p q r s u v w x y z aa ab ≤ V + eps' := by
  constructor <;> linarith

theorem dio13_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa ab : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab →
      ¬ (V - bnd ≤ dio13S a p q r s u v w x y z aa ab
        ∧ dio13S a p q r s u v w x y z aa ab ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa ab : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ∃ theta : ℚ,
        V = dio13S a p q r s u v w x y z aa ab + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, ab, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, haab, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa ab hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haab
    (dio13_mem_interval V theta bnd eps' a p q r s u v w x y z aa ab hV hlo hhi)

theorem dio13_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa ab : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio13S a p q r s u v w x y z aa ab
        ∧ dio13S a p q r s u v w x y z aa ab ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa ab : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ∃ theta : ℚ,
        V = dio13S a p q r s u v w x y z aa ab + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio13_prune V bnd eps'
  intro a p q r s u v w x y z aa ab hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haab hmem
  exact hcert a p q r s u v w x y z aa ab hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haab
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio13_trunc_ab (ab : ℕ) (hab : 70 ≤ ab) :
    4096 * (2 / 3 : ℚ) ^ ab < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ ab ≤ (2 / 3 : ℚ) ^ 70 :=
    pow_two_thirds_antitone hab
  have hnum : 4096 * (2 / 3 : ℚ) ^ 70 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO13Prune
