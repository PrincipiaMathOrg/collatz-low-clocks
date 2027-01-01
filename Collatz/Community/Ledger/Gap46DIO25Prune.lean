import Mathlib

/-! Gap46 DIO25 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO25 pricing (after DIO24 sequence).
Twenty-five-term bracket B25 coeffs 1,2,4,...,16777216 over
p ≤ q ≤ r ≤ s ≤ u ≤ v ≤ w ≤ x ≤ y ≤ z ≤ aa ≤ ab ≤ ac ≤ ad ≤ ae ≤ af ≤ ag ≤ ah ≤ ai ≤ aj ≤ ak ≤ al ≤ am ≤ an,
S25 = (2/3)^a * B25. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 16777216*(2/3)^an < 2e-9 for an >= 91 (sharp, fails 90).
Any DIO25 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO25Prune

def dio25B (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa + 4096 * (2 / 3 : ℚ) ^ ab + 8192 * (2 / 3 : ℚ) ^ ac + 16384 * (2 / 3 : ℚ) ^ ad + 32768 * (2 / 3 : ℚ) ^ ae + 65536 * (2 / 3 : ℚ) ^ af + 131072 * (2 / 3 : ℚ) ^ ag + 262144 * (2 / 3 : ℚ) ^ ah + 524288 * (2 / 3 : ℚ) ^ ai + 1048576 * (2 / 3 : ℚ) ^ aj + 2097152 * (2 / 3 : ℚ) ^ ak + 4194304 * (2 / 3 : ℚ) ^ al + 8388608 * (2 / 3 : ℚ) ^ am + 16777216 * (2 / 3 : ℚ) ^ an

def dio25S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio25_factor (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa) + 4096 * (2 / 3 : ℚ) ^ (a + ab) + 8192 * (2 / 3 : ℚ) ^ (a + ac) + 16384 * (2 / 3 : ℚ) ^ (a + ad) + 32768 * (2 / 3 : ℚ) ^ (a + ae) + 65536 * (2 / 3 : ℚ) ^ (a + af) + 131072 * (2 / 3 : ℚ) ^ (a + ag) + 262144 * (2 / 3 : ℚ) ^ (a + ah) + 524288 * (2 / 3 : ℚ) ^ (a + ai) + 1048576 * (2 / 3 : ℚ) ^ (a + aj) + 2097152 * (2 / 3 : ℚ) ^ (a + ak) + 4194304 * (2 / 3 : ℚ) ^ (a + al) + 8388608 * (2 / 3 : ℚ) ^ (a + am) + 16777216 * (2 / 3 : ℚ) ^ (a + an)
      = dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an := by
  unfold dio25S dio25B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio25B_bounds (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) :
    1 ≤ dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ∧ dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ≤ 33554431 := by
  unfold dio25B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag, h ah, h ai, h aj, h ak, h al, h am, h an,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa, h1 ab, h1 ac, h1 ad, h1 ae, h1 af, h1 ag, h1 ah, h1 ai, h1 aj, h1 ak, h1 al, h1 am, h1 an]

theorem dio25B_gt_one (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) :
    1 < dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an := by
  unfold dio25B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag, h ah, h ai, h aj, h ak, h al, h am, h an]

theorem dio25B_sharp (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) (hacad : ac ≤ ad) (hadae : ad ≤ ae) (haeaf : ae ≤ af) (hafag : af ≤ ag) (hagah : ag ≤ ah) (hahai : ah ≤ ai) (haiaj : ai ≤ aj) (hajak : aj ≤ ak) (hakal : ak ≤ al) (halam : al ≤ am) (haman : am ≤ an) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
      ∧ dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ≤ 1 + 33554430 * (2 / 3 : ℚ) ^ p := by
  unfold dio25B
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
  have hah := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah)
  have hai := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai)
  have haj := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj)
  have hak := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak)
  have hal := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal)
  have ham := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam)
  have han := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag, h ah, h ai, h aj, h ak, h al, h am, h an]

theorem dio25S_bounds (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
      ∧ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ≤ 33554431 * (2 / 3 : ℚ) ^ a := by
  unfold dio25S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio25B_bounds p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
        ≤ (2 / 3 : ℚ) ^ a * 33554431 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 33554431 * (2 / 3 : ℚ) ^ a := by ring

theorem dio25_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ)
    (hV : V = dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
      ∧ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ≤ V + eps' := by
  constructor <;> linarith

theorem dio25_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af → af ≤ ag → ag ≤ ah → ah ≤ ai → ai ≤ aj → aj ≤ ak → ak ≤ al → al ≤ am → am ≤ an →
      ¬ (V - bnd ≤ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
        ∧ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ af ≤ ag ∧ ag ≤ ah ∧ ah ≤ ai ∧ ai ≤ aj ∧ aj ≤ ak ∧ ak ≤ al ∧ al ≤ am ∧ am ≤ an ∧ ∃ theta : ℚ,
        V = dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, haaab, habac, hacad, hadae, haeaf, hafag, hagah, hahai, haiaj, hajak, hakal, halam, haman, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman
    (dio25_mem_interval V theta bnd eps' a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an hV hlo hhi)

theorem dio25_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af → af ≤ ag → ag ≤ ah → ah ≤ ai → ai ≤ aj → aj ≤ ak → ak ≤ al → al ≤ am → am ≤ an →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
        ∧ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ af ≤ ag ∧ ag ≤ ah ∧ ah ≤ ai ∧ ai ≤ aj ∧ aj ≤ ak ∧ ak ≤ al ∧ al ≤ am ∧ am ≤ an ∧ ∃ theta : ℚ,
        V = dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio25_prune V bnd eps'
  intro a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman hmem
  exact hcert a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio25_trunc_an (an : ℕ) (han : 91 ≤ an) :
    16777216 * (2 / 3 : ℚ) ^ an < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ an ≤ (2 / 3 : ℚ) ^ 91 :=
    pow_two_thirds_antitone han
  have hnum : 16777216 * (2 / 3 : ℚ) ^ 91 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO25Prune
