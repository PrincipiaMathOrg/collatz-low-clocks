import Mathlib

/-! Gap46 DIO30 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO30 pricing (after DIO29 sequence).
Thirty-term bracket B30 coeffs 1,2,4,...,536870912 over
p ≤ q ≤ r ≤ s ≤ u ≤ v ≤ w ≤ x ≤ y ≤ z ≤ aa ≤ ab ≤ ac ≤ ad ≤ ae ≤ af ≤ ag ≤ ah ≤ ai ≤ aj ≤ ak ≤ al ≤ am ≤ an ≤ ao ≤ ap ≤ aq ≤ ar ≤ as,
S30 = (2/3)^a * B30. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 536870912*(2/3)^as < 2e-9 for as >= 99 (sharp, fails 98).
Any DIO30 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO30Prune

def dio30B (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa + 4096 * (2 / 3 : ℚ) ^ ab + 8192 * (2 / 3 : ℚ) ^ ac + 16384 * (2 / 3 : ℚ) ^ ad + 32768 * (2 / 3 : ℚ) ^ ae + 65536 * (2 / 3 : ℚ) ^ af + 131072 * (2 / 3 : ℚ) ^ ag + 262144 * (2 / 3 : ℚ) ^ ah + 524288 * (2 / 3 : ℚ) ^ ai + 1048576 * (2 / 3 : ℚ) ^ aj + 2097152 * (2 / 3 : ℚ) ^ ak + 4194304 * (2 / 3 : ℚ) ^ al + 8388608 * (2 / 3 : ℚ) ^ am + 16777216 * (2 / 3 : ℚ) ^ an + 33554432 * (2 / 3 : ℚ) ^ ao + 67108864 * (2 / 3 : ℚ) ^ ap + 134217728 * (2 / 3 : ℚ) ^ aq + 268435456 * (2 / 3 : ℚ) ^ ar + 536870912 * (2 / 3 : ℚ) ^ as

def dio30S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio30_factor (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa) + 4096 * (2 / 3 : ℚ) ^ (a + ab) + 8192 * (2 / 3 : ℚ) ^ (a + ac) + 16384 * (2 / 3 : ℚ) ^ (a + ad) + 32768 * (2 / 3 : ℚ) ^ (a + ae) + 65536 * (2 / 3 : ℚ) ^ (a + af) + 131072 * (2 / 3 : ℚ) ^ (a + ag) + 262144 * (2 / 3 : ℚ) ^ (a + ah) + 524288 * (2 / 3 : ℚ) ^ (a + ai) + 1048576 * (2 / 3 : ℚ) ^ (a + aj) + 2097152 * (2 / 3 : ℚ) ^ (a + ak) + 4194304 * (2 / 3 : ℚ) ^ (a + al) + 8388608 * (2 / 3 : ℚ) ^ (a + am) + 16777216 * (2 / 3 : ℚ) ^ (a + an) + 33554432 * (2 / 3 : ℚ) ^ (a + ao) + 67108864 * (2 / 3 : ℚ) ^ (a + ap) + 134217728 * (2 / 3 : ℚ) ^ (a + aq) + 268435456 * (2 / 3 : ℚ) ^ (a + ar) + 536870912 * (2 / 3 : ℚ) ^ (a + as)
      = dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as := by
  unfold dio30S dio30B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio30B_bounds (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) :
    1 ≤ dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ∧ dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ 1073741823 := by
  unfold dio30B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag, h ah, h ai, h aj, h ak, h al, h am, h an, h ao, h ap, h aq, h ar, h as,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa, h1 ab, h1 ac, h1 ad, h1 ae, h1 af, h1 ag, h1 ah, h1 ai, h1 aj, h1 ak, h1 al, h1 am, h1 an, h1 ao, h1 ap, h1 aq, h1 ar, h1 as]

theorem dio30B_gt_one (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) :
    1 < dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as := by
  unfold dio30B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag, h ah, h ai, h aj, h ak, h al, h am, h an, h ao, h ap, h aq, h ar, h as]

theorem dio30B_sharp (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) (hacad : ac ≤ ad) (hadae : ad ≤ ae) (haeaf : ae ≤ af) (hafag : af ≤ ag) (hagah : ag ≤ ah) (hahai : ah ≤ ai) (haiaj : ai ≤ aj) (hajak : aj ≤ ak) (hakal : ak ≤ al) (halam : al ≤ am) (haman : am ≤ an) (hanao : an ≤ ao) (haoap : ao ≤ ap) (hapaq : ap ≤ aq) (haqar : aq ≤ ar) (haras : ar ≤ as) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
      ∧ dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ 1 + 1073741822 * (2 / 3 : ℚ) ^ p := by
  unfold dio30B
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
  have hao := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman) hanao)
  have hap := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman) hanao) haoap)
  have haq := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman) hanao) haoap) hapaq)
  have har := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman) hanao) haoap) hapaq) haqar)
  have has := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman) hanao) haoap) hapaq) haqar) haras)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag, h ah, h ai, h aj, h ak, h al, h am, h an, h ao, h ap, h aq, h ar, h as]

theorem dio30S_bounds (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
      ∧ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ 1073741823 * (2 / 3 : ℚ) ^ a := by
  unfold dio30S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio30B_bounds p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
        ≤ (2 / 3 : ℚ) ^ a * 1073741823 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 1073741823 * (2 / 3 : ℚ) ^ a := by ring

theorem dio30_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ)
    (hV : V = dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
      ∧ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ V + eps' := by
  constructor <;> linarith

theorem dio30_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af → af ≤ ag → ag ≤ ah → ah ≤ ai → ai ≤ aj → aj ≤ ak → ak ≤ al → al ≤ am → am ≤ an → an ≤ ao → ao ≤ ap → ap ≤ aq → aq ≤ ar → ar ≤ as →
      ¬ (V - bnd ≤ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
        ∧ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ af ≤ ag ∧ ag ≤ ah ∧ ah ≤ ai ∧ ai ≤ aj ∧ aj ≤ ak ∧ ak ≤ al ∧ al ≤ am ∧ am ≤ an ∧ an ≤ ao ∧ ao ≤ ap ∧ ap ≤ aq ∧ aq ≤ ar ∧ ar ≤ as ∧ ∃ theta : ℚ,
        V = dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, haaab, habac, hacad, hadae, haeaf, hafag, hagah, hahai, haiaj, hajak, hakal, halam, haman, hanao, haoap, hapaq, haqar, haras, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman hanao haoap hapaq haqar haras
    (dio30_mem_interval V theta bnd eps' a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as hV hlo hhi)

theorem dio30_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af → af ≤ ag → ag ≤ ah → ah ≤ ai → ai ≤ aj → aj ≤ ak → ak ≤ al → al ≤ am → am ≤ an → an ≤ ao → ao ≤ ap → ap ≤ aq → aq ≤ ar → ar ≤ as →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
        ∧ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ af ≤ ag ∧ ag ≤ ah ∧ ah ≤ ai ∧ ai ≤ aj ∧ aj ≤ ak ∧ ak ≤ al ∧ al ≤ am ∧ am ≤ an ∧ an ≤ ao ∧ ao ≤ ap ∧ ap ≤ aq ∧ aq ≤ ar ∧ ar ≤ as ∧ ∃ theta : ℚ,
        V = dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio30_prune V bnd eps'
  intro a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman hanao haoap hapaq haqar haras hmem
  exact hcert a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman hanao haoap hapaq haqar haras
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio30_trunc_as (as : ℕ) (has : 99 ≤ as) :
    536870912 * (2 / 3 : ℚ) ^ as < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ as ≤ (2 / 3 : ℚ) ^ 99 :=
    pow_two_thirds_antitone has
  have hnum : 536870912 * (2 / 3 : ℚ) ^ 99 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO30Prune
