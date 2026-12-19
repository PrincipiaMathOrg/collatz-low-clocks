import Mathlib

/-! Gap46 DIO14 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO14 pricing (after DIO13 sequence).
Fourteen-term bracket B14 coeffs 1,2,4,...,8192 over
p <= q <= r <= s <= u <= v <= w <= x <= y <= z <= aa <= ab <= ac,
S14 = (2/3)^a * B14. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 8192*(2/3)^ac < 2e-9 for ac >= 72 (sharp).
Any DIO14 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO14Prune

def dio14B (p q r s u v w x y z aa ab ac : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa + 4096 * (2 / 3 : ℚ) ^ ab + 8192 * (2 / 3 : ℚ) ^ ac

def dio14S (a p q r s u v w x y z aa ab ac : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio14B p q r s u v w x y z aa ab ac

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio14_factor (a p q r s u v w x y z aa ab ac : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa) + 4096 * (2 / 3 : ℚ) ^ (a + ab) + 8192 * (2 / 3 : ℚ) ^ (a + ac)
      = dio14S a p q r s u v w x y z aa ab ac := by
  unfold dio14S dio14B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio14B_bounds (p q r s u v w x y z aa ab ac : ℕ) :
    1 ≤ dio14B p q r s u v w x y z aa ab ac ∧ dio14B p q r s u v w x y z aa ab ac ≤ 16383 := by
  unfold dio14B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa, h1 ab, h1 ac]

theorem dio14B_gt_one (p q r s u v w x y z aa ab ac : ℕ) :
    1 < dio14B p q r s u v w x y z aa ab ac := by
  unfold dio14B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac]

theorem dio14B_sharp (p q r s u v w x y z aa ab ac : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio14B p q r s u v w x y z aa ab ac
      ∧ dio14B p q r s u v w x y z aa ab ac ≤ 1 + 16382 * (2 / 3 : ℚ) ^ p := by
  unfold dio14B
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
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac]

theorem dio14S_bounds (a p q r s u v w x y z aa ab ac : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio14S a p q r s u v w x y z aa ab ac
      ∧ dio14S a p q r s u v w x y z aa ab ac ≤ 16383 * (2 / 3 : ℚ) ^ a := by
  unfold dio14S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio14B_bounds p q r s u v w x y z aa ab ac
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio14B p q r s u v w x y z aa ab ac :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio14B p q r s u v w x y z aa ab ac
        ≤ (2 / 3 : ℚ) ^ a * 16383 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 16383 * (2 / 3 : ℚ) ^ a := by ring

theorem dio14_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa ab ac : ℕ)
    (hV : V = dio14S a p q r s u v w x y z aa ab ac + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio14S a p q r s u v w x y z aa ab ac
      ∧ dio14S a p q r s u v w x y z aa ab ac ≤ V + eps' := by
  constructor <;> linarith

theorem dio14_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa ab ac : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac →
      ¬ (V - bnd ≤ dio14S a p q r s u v w x y z aa ab ac
        ∧ dio14S a p q r s u v w x y z aa ab ac ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa ab ac : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ∃ theta : ℚ,
        V = dio14S a p q r s u v w x y z aa ab ac + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, ab, ac, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, haaab, habac, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa ab ac hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac
    (dio14_mem_interval V theta bnd eps' a p q r s u v w x y z aa ab ac hV hlo hhi)

theorem dio14_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa ab ac : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio14S a p q r s u v w x y z aa ab ac
        ∧ dio14S a p q r s u v w x y z aa ab ac ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa ab ac : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ∃ theta : ℚ,
        V = dio14S a p q r s u v w x y z aa ab ac + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio14_prune V bnd eps'
  intro a p q r s u v w x y z aa ab ac hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hmem
  exact hcert a p q r s u v w x y z aa ab ac hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio14_trunc_ac (ac : ℕ) (hac : 72 ≤ ac) :
    8192 * (2 / 3 : ℚ) ^ ac < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ ac ≤ (2 / 3 : ℚ) ^ 72 :=
    pow_two_thirds_antitone hac
  have hnum : 8192 * (2 / 3 : ℚ) ^ 72 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO14Prune
