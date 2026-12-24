import Mathlib

/-! Gap46 DIO18 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO18 pricing (after DIO17 sequence).
Eighteen-term bracket B18 coeffs 1,2,4,...,131072 over
p <= q <= r <= s <= u <= v <= w <= x <= y <= z <= aa <= ab <= ac <= ad <= ae <= af <= ag,
S18 = (2/3)^a * B18. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 131072*(2/3)^ag < 2e-9 for ag >= 79 (sharp, fails 78).
Any DIO18 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO18Prune

def dio18B (p q r s u v w x y z aa ab ac ad ae af ag : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa + 4096 * (2 / 3 : ℚ) ^ ab + 8192 * (2 / 3 : ℚ) ^ ac + 16384 * (2 / 3 : ℚ) ^ ad + 32768 * (2 / 3 : ℚ) ^ ae + 65536 * (2 / 3 : ℚ) ^ af + 131072 * (2 / 3 : ℚ) ^ ag

def dio18S (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio18B p q r s u v w x y z aa ab ac ad ae af ag

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio18_factor (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa) + 4096 * (2 / 3 : ℚ) ^ (a + ab) + 8192 * (2 / 3 : ℚ) ^ (a + ac) + 16384 * (2 / 3 : ℚ) ^ (a + ad) + 32768 * (2 / 3 : ℚ) ^ (a + ae) + 65536 * (2 / 3 : ℚ) ^ (a + af) + 131072 * (2 / 3 : ℚ) ^ (a + ag)
      = dio18S a p q r s u v w x y z aa ab ac ad ae af ag := by
  unfold dio18S dio18B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio18B_bounds (p q r s u v w x y z aa ab ac ad ae af ag : ℕ) :
    1 ≤ dio18B p q r s u v w x y z aa ab ac ad ae af ag ∧ dio18B p q r s u v w x y z aa ab ac ad ae af ag ≤ 262143 := by
  unfold dio18B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa, h1 ab, h1 ac, h1 ad, h1 ae, h1 af, h1 ag]

theorem dio18B_gt_one (p q r s u v w x y z aa ab ac ad ae af ag : ℕ) :
    1 < dio18B p q r s u v w x y z aa ab ac ad ae af ag := by
  unfold dio18B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag]

theorem dio18B_sharp (p q r s u v w x y z aa ab ac ad ae af ag : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) (hacad : ac ≤ ad) (hadae : ad ≤ ae) (haeaf : ae ≤ af) (hafag : af ≤ ag) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio18B p q r s u v w x y z aa ab ac ad ae af ag
      ∧ dio18B p q r s u v w x y z aa ab ac ad ae af ag ≤ 1 + 262142 * (2 / 3 : ℚ) ^ p := by
  unfold dio18B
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
  have hag := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag]

theorem dio18S_bounds (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio18S a p q r s u v w x y z aa ab ac ad ae af ag
      ∧ dio18S a p q r s u v w x y z aa ab ac ad ae af ag ≤ 262143 * (2 / 3 : ℚ) ^ a := by
  unfold dio18S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio18B_bounds p q r s u v w x y z aa ab ac ad ae af ag
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio18B p q r s u v w x y z aa ab ac ad ae af ag :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio18B p q r s u v w x y z aa ab ac ad ae af ag
        ≤ (2 / 3 : ℚ) ^ a * 262143 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 262143 * (2 / 3 : ℚ) ^ a := by ring

theorem dio18_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ)
    (hV : V = dio18S a p q r s u v w x y z aa ab ac ad ae af ag + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio18S a p q r s u v w x y z aa ab ac ad ae af ag
      ∧ dio18S a p q r s u v w x y z aa ab ac ad ae af ag ≤ V + eps' := by
  constructor <;> linarith

theorem dio18_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa ab ac ad ae af ag : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af → af ≤ ag →
      ¬ (V - bnd ≤ dio18S a p q r s u v w x y z aa ab ac ad ae af ag
        ∧ dio18S a p q r s u v w x y z aa ab ac ad ae af ag ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af ag : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ af ≤ ag ∧ ∃ theta : ℚ,
        V = dio18S a p q r s u v w x y z aa ab ac ad ae af ag + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, ab, ac, ad, ae, af, ag, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, haaab, habac, hacad, hadae, haeaf, hafag, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa ab ac ad ae af ag hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag
    (dio18_mem_interval V theta bnd eps' a p q r s u v w x y z aa ab ac ad ae af ag hV hlo hhi)

theorem dio18_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa ab ac ad ae af ag : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af → af ≤ ag →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio18S a p q r s u v w x y z aa ab ac ad ae af ag
        ∧ dio18S a p q r s u v w x y z aa ab ac ad ae af ag ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af ag : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ af ≤ ag ∧ ∃ theta : ℚ,
        V = dio18S a p q r s u v w x y z aa ab ac ad ae af ag + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio18_prune V bnd eps'
  intro a p q r s u v w x y z aa ab ac ad ae af ag hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hmem
  exact hcert a p q r s u v w x y z aa ab ac ad ae af ag hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio18_trunc_ag (ag : ℕ) (hag : 79 ≤ ag) :
    131072 * (2 / 3 : ℚ) ^ ag < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ ag ≤ (2 / 3 : ℚ) ^ 79 :=
    pow_two_thirds_antitone hag
  have hnum : 131072 * (2 / 3 : ℚ) ^ 79 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO18Prune
