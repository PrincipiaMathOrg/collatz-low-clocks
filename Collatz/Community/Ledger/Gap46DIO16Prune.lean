import Mathlib

/-! Gap46 DIO16 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO16 pricing (after DIO15 sequence).
Sixteen-term bracket B16 coeffs 1,2,4,...,32768 over
p <= q <= r <= s <= u <= v <= w <= x <= y <= z <= aa <= ab <= ac <= ad <= ae,
S16 = (2/3)^a * B16. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 32768*(2/3)^ae < 2e-9 for ae >= 76 (sharp).
Any DIO16 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO16Prune

def dio16B (p q r s u v w x y z aa ab ac ad ae : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa + 4096 * (2 / 3 : ℚ) ^ ab + 8192 * (2 / 3 : ℚ) ^ ac + 16384 * (2 / 3 : ℚ) ^ ad + 32768 * (2 / 3 : ℚ) ^ ae

def dio16S (a p q r s u v w x y z aa ab ac ad ae : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio16B p q r s u v w x y z aa ab ac ad ae

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio16_factor (a p q r s u v w x y z aa ab ac ad ae : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa) + 4096 * (2 / 3 : ℚ) ^ (a + ab) + 8192 * (2 / 3 : ℚ) ^ (a + ac) + 16384 * (2 / 3 : ℚ) ^ (a + ad) + 32768 * (2 / 3 : ℚ) ^ (a + ae)
      = dio16S a p q r s u v w x y z aa ab ac ad ae := by
  unfold dio16S dio16B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio16B_bounds (p q r s u v w x y z aa ab ac ad ae : ℕ) :
    1 ≤ dio16B p q r s u v w x y z aa ab ac ad ae ∧ dio16B p q r s u v w x y z aa ab ac ad ae ≤ 65535 := by
  unfold dio16B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa, h1 ab, h1 ac, h1 ad, h1 ae]

theorem dio16B_gt_one (p q r s u v w x y z aa ab ac ad ae : ℕ) :
    1 < dio16B p q r s u v w x y z aa ab ac ad ae := by
  unfold dio16B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae]

theorem dio16B_sharp (p q r s u v w x y z aa ab ac ad ae : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) (hacad : ac ≤ ad) (hadae : ad ≤ ae) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio16B p q r s u v w x y z aa ab ac ad ae
      ∧ dio16B p q r s u v w x y z aa ab ac ad ae ≤ 1 + 65534 * (2 / 3 : ℚ) ^ p := by
  unfold dio16B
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
  have haa := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa)
  have hab := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab)
  have hac := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac)
  have had := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad)
  have hae := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae]

theorem dio16S_bounds (a p q r s u v w x y z aa ab ac ad ae : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio16S a p q r s u v w x y z aa ab ac ad ae
      ∧ dio16S a p q r s u v w x y z aa ab ac ad ae ≤ 65535 * (2 / 3 : ℚ) ^ a := by
  unfold dio16S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio16B_bounds p q r s u v w x y z aa ab ac ad ae
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio16B p q r s u v w x y z aa ab ac ad ae :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio16B p q r s u v w x y z aa ab ac ad ae
        ≤ (2 / 3 : ℚ) ^ a * 65535 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 65535 * (2 / 3 : ℚ) ^ a := by ring

theorem dio16_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa ab ac ad ae : ℕ)
    (hV : V = dio16S a p q r s u v w x y z aa ab ac ad ae + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio16S a p q r s u v w x y z aa ab ac ad ae
      ∧ dio16S a p q r s u v w x y z aa ab ac ad ae ≤ V + eps' := by
  constructor <;> linarith

theorem dio16_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa ab ac ad ae : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae →
      ¬ (V - bnd ≤ dio16S a p q r s u v w x y z aa ab ac ad ae
        ∧ dio16S a p q r s u v w x y z aa ab ac ad ae ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ∃ theta : ℚ,
        V = dio16S a p q r s u v w x y z aa ab ac ad ae + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, ab, ac, ad, ae, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, haaab, habac, hacad, hadae, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa ab ac ad ae hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae
    (dio16_mem_interval V theta bnd eps' a p q r s u v w x y z aa ab ac ad ae hV hlo hhi)

theorem dio16_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa ab ac ad ae : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio16S a p q r s u v w x y z aa ab ac ad ae
        ∧ dio16S a p q r s u v w x y z aa ab ac ad ae ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ∃ theta : ℚ,
        V = dio16S a p q r s u v w x y z aa ab ac ad ae + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio16_prune V bnd eps'
  intro a p q r s u v w x y z aa ab ac ad ae hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae hmem
  exact hcert a p q r s u v w x y z aa ab ac ad ae hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio16_trunc_ae (ae : ℕ) (hae : 76 ≤ ae) :
    32768 * (2 / 3 : ℚ) ^ ae < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ ae ≤ (2 / 3 : ℚ) ^ 76 :=
    pow_two_thirds_antitone hae
  have hnum : 32768 * (2 / 3 : ℚ) ^ 76 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO16Prune
