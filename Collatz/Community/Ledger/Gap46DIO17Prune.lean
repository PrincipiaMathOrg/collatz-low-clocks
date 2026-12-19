import Mathlib

/-! Gap46 DIO17 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO17 pricing (after DIO16 sequence).
Seventeen-term bracket B17 coeffs 1,2,4,...,65536 over
p <= q <= r <= s <= u <= v <= w <= x <= y <= z <= aa <= ab <= ac <= ad <= ae <= af,
S17 = (2/3)^a * B17. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 65536*(2/3)^af < 2e-9 for af >= 77 (sharp).
Any DIO17 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO17Prune

def dio17B (p q r s u v w x y z aa ab ac ad ae af : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa + 4096 * (2 / 3 : ℚ) ^ ab + 8192 * (2 / 3 : ℚ) ^ ac + 16384 * (2 / 3 : ℚ) ^ ad + 32768 * (2 / 3 : ℚ) ^ ae + 65536 * (2 / 3 : ℚ) ^ af

def dio17S (a p q r s u v w x y z aa ab ac ad ae af : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio17B p q r s u v w x y z aa ab ac ad ae af

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio17_factor (a p q r s u v w x y z aa ab ac ad ae af : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa) + 4096 * (2 / 3 : ℚ) ^ (a + ab) + 8192 * (2 / 3 : ℚ) ^ (a + ac) + 16384 * (2 / 3 : ℚ) ^ (a + ad) + 32768 * (2 / 3 : ℚ) ^ (a + ae) + 65536 * (2 / 3 : ℚ) ^ (a + af)
      = dio17S a p q r s u v w x y z aa ab ac ad ae af := by
  unfold dio17S dio17B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio17B_bounds (p q r s u v w x y z aa ab ac ad ae af : ℕ) :
    1 ≤ dio17B p q r s u v w x y z aa ab ac ad ae af ∧ dio17B p q r s u v w x y z aa ab ac ad ae af ≤ 131071 := by
  unfold dio17B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa, h1 ab, h1 ac, h1 ad, h1 ae, h1 af]

theorem dio17B_gt_one (p q r s u v w x y z aa ab ac ad ae af : ℕ) :
    1 < dio17B p q r s u v w x y z aa ab ac ad ae af := by
  unfold dio17B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af]

theorem dio17B_sharp (p q r s u v w x y z aa ab ac ad ae af : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) (hacad : ac ≤ ad) (hadae : ad ≤ ae) (haeaf : ae ≤ af) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio17B p q r s u v w x y z aa ab ac ad ae af
      ∧ dio17B p q r s u v w x y z aa ab ac ad ae af ≤ 1 + 131070 * (2 / 3 : ℚ) ^ p := by
  unfold dio17B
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
  have haf := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af]

theorem dio17S_bounds (a p q r s u v w x y z aa ab ac ad ae af : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio17S a p q r s u v w x y z aa ab ac ad ae af
      ∧ dio17S a p q r s u v w x y z aa ab ac ad ae af ≤ 131071 * (2 / 3 : ℚ) ^ a := by
  unfold dio17S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio17B_bounds p q r s u v w x y z aa ab ac ad ae af
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio17B p q r s u v w x y z aa ab ac ad ae af :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio17B p q r s u v w x y z aa ab ac ad ae af
        ≤ (2 / 3 : ℚ) ^ a * 131071 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 131071 * (2 / 3 : ℚ) ^ a := by ring

theorem dio17_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa ab ac ad ae af : ℕ)
    (hV : V = dio17S a p q r s u v w x y z aa ab ac ad ae af + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio17S a p q r s u v w x y z aa ab ac ad ae af
      ∧ dio17S a p q r s u v w x y z aa ab ac ad ae af ≤ V + eps' := by
  constructor <;> linarith

theorem dio17_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa ab ac ad ae af : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af →
      ¬ (V - bnd ≤ dio17S a p q r s u v w x y z aa ab ac ad ae af
        ∧ dio17S a p q r s u v w x y z aa ab ac ad ae af ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ ∃ theta : ℚ,
        V = dio17S a p q r s u v w x y z aa ab ac ad ae af + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, ab, ac, ad, ae, af, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, haaab, habac, hacad, hadae, haeaf, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa ab ac ad ae af hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf
    (dio17_mem_interval V theta bnd eps' a p q r s u v w x y z aa ab ac ad ae af hV hlo hhi)

theorem dio17_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa ab ac ad ae af : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio17S a p q r s u v w x y z aa ab ac ad ae af
        ∧ dio17S a p q r s u v w x y z aa ab ac ad ae af ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ ∃ theta : ℚ,
        V = dio17S a p q r s u v w x y z aa ab ac ad ae af + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio17_prune V bnd eps'
  intro a p q r s u v w x y z aa ab ac ad ae af hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hmem
  exact hcert a p q r s u v w x y z aa ab ac ad ae af hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio17_trunc_af (af : ℕ) (haf : 77 ≤ af) :
    65536 * (2 / 3 : ℚ) ^ af < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ af ≤ (2 / 3 : ℚ) ^ 77 :=
    pow_two_thirds_antitone haf
  have hnum : 65536 * (2 / 3 : ℚ) ^ 77 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO17Prune
