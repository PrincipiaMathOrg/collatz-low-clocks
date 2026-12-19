import Mathlib

/-! Gap46 DIO15 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO15 pricing (after DIO13 sequence).
Fifteen-term bracket B15 coeffs 1,2,4,...,16384 over
p <= q <= r <= s <= u <= v <= w <= x <= y <= z <= aa <= ab <= ac <= ad,
S15 = (2/3)^a * B15. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 16384*(2/3)^ad < 2e-9 for ad >= 74 (sharp).
Any DIO15 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO15Prune

def dio15B (p q r s u v w x y z aa ab ac ad : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa + 4096 * (2 / 3 : ℚ) ^ ab + 8192 * (2 / 3 : ℚ) ^ ac + 16384 * (2 / 3 : ℚ) ^ ad

def dio15S (a p q r s u v w x y z aa ab ac ad : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio15B p q r s u v w x y z aa ab ac ad

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio15_factor (a p q r s u v w x y z aa ab ac ad : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa) + 4096 * (2 / 3 : ℚ) ^ (a + ab) + 8192 * (2 / 3 : ℚ) ^ (a + ac) + 16384 * (2 / 3 : ℚ) ^ (a + ad)
      = dio15S a p q r s u v w x y z aa ab ac ad := by
  unfold dio15S dio15B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio15B_bounds (p q r s u v w x y z aa ab ac ad : ℕ) :
    1 ≤ dio15B p q r s u v w x y z aa ab ac ad ∧ dio15B p q r s u v w x y z aa ab ac ad ≤ 32767 := by
  unfold dio15B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa, h1 ab, h1 ac, h1 ad]

theorem dio15B_gt_one (p q r s u v w x y z aa ab ac ad : ℕ) :
    1 < dio15B p q r s u v w x y z aa ab ac ad := by
  unfold dio15B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad]

theorem dio15B_sharp (p q r s u v w x y z aa ab ac ad : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) (hacad : ac ≤ ad) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio15B p q r s u v w x y z aa ab ac ad
      ∧ dio15B p q r s u v w x y z aa ab ac ad ≤ 1 + 32766 * (2 / 3 : ℚ) ^ p := by
  unfold dio15B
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
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad]

theorem dio15S_bounds (a p q r s u v w x y z aa ab ac ad : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio15S a p q r s u v w x y z aa ab ac ad
      ∧ dio15S a p q r s u v w x y z aa ab ac ad ≤ 32767 * (2 / 3 : ℚ) ^ a := by
  unfold dio15S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio15B_bounds p q r s u v w x y z aa ab ac ad
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio15B p q r s u v w x y z aa ab ac ad :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio15B p q r s u v w x y z aa ab ac ad
        ≤ (2 / 3 : ℚ) ^ a * 32767 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 32767 * (2 / 3 : ℚ) ^ a := by ring

theorem dio15_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa ab ac ad : ℕ)
    (hV : V = dio15S a p q r s u v w x y z aa ab ac ad + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio15S a p q r s u v w x y z aa ab ac ad
      ∧ dio15S a p q r s u v w x y z aa ab ac ad ≤ V + eps' := by
  constructor <;> linarith

theorem dio15_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa ab ac ad : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad →
      ¬ (V - bnd ≤ dio15S a p q r s u v w x y z aa ab ac ad
        ∧ dio15S a p q r s u v w x y z aa ab ac ad ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ∃ theta : ℚ,
        V = dio15S a p q r s u v w x y z aa ab ac ad + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, ab, ac, ad, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, haaab, habac, hacad, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa ab ac ad hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad
    (dio15_mem_interval V theta bnd eps' a p q r s u v w x y z aa ab ac ad hV hlo hhi)

theorem dio15_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa ab ac ad : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio15S a p q r s u v w x y z aa ab ac ad
        ∧ dio15S a p q r s u v w x y z aa ab ac ad ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ∃ theta : ℚ,
        V = dio15S a p q r s u v w x y z aa ab ac ad + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio15_prune V bnd eps'
  intro a p q r s u v w x y z aa ab ac ad hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hmem
  exact hcert a p q r s u v w x y z aa ab ac ad hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio15_trunc_ad (ad : ℕ) (had : 74 ≤ ad) :
    16384 * (2 / 3 : ℚ) ^ ad < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ ad ≤ (2 / 3 : ℚ) ^ 74 :=
    pow_two_thirds_antitone had
  have hnum : 16384 * (2 / 3 : ℚ) ^ 74 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO15Prune
