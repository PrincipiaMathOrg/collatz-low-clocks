import Mathlib

/-! Gap46 DIO33 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h DIO33 pricing (after DIO32 sequence).
Thirty-three-term bracket B33 coeffs 1,2,4,...,4294967296 over
p ≤ q ≤ r ≤ s ≤ u ≤ v ≤ w ≤ x ≤ y ≤ z ≤ aa ≤ ab ≤ ac ≤ ad ≤ ae ≤ af ≤ ag ≤ ah ≤ ai ≤ aj ≤ ak ≤ al ≤ am ≤ an ≤ ao ≤ ap ≤ aq ≤ ar ≤ as ≤ atx ≤ au ≤ av,
S33 = (2/3)^a * B33. Factorization, bounds, sharp bounds,
interval membership, prune contrapositive, cert/tol forms,
truncation 4294967296*(2/3)^av < 2e-9 for av >= 105 (sharp, fails 104).
Any DIO33 enumeration is a certificate hypothesis only, NOT
Lean-checked here; identifications and x bounds are NOT
established in Lean; no S-cover Below claim. -/

namespace CollatzConjecture.Gap46DIO33Prune

def dio33B (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s + 32 * (2 / 3 : ℚ) ^ u + 64 * (2 / 3 : ℚ) ^ v + 128 * (2 / 3 : ℚ) ^ w + 256 * (2 / 3 : ℚ) ^ x + 512 * (2 / 3 : ℚ) ^ y + 1024 * (2 / 3 : ℚ) ^ z + 2048 * (2 / 3 : ℚ) ^ aa + 4096 * (2 / 3 : ℚ) ^ ab + 8192 * (2 / 3 : ℚ) ^ ac + 16384 * (2 / 3 : ℚ) ^ ad + 32768 * (2 / 3 : ℚ) ^ ae + 65536 * (2 / 3 : ℚ) ^ af + 131072 * (2 / 3 : ℚ) ^ ag + 262144 * (2 / 3 : ℚ) ^ ah + 524288 * (2 / 3 : ℚ) ^ ai + 1048576 * (2 / 3 : ℚ) ^ aj + 2097152 * (2 / 3 : ℚ) ^ ak + 4194304 * (2 / 3 : ℚ) ^ al + 8388608 * (2 / 3 : ℚ) ^ am + 16777216 * (2 / 3 : ℚ) ^ an + 33554432 * (2 / 3 : ℚ) ^ ao + 67108864 * (2 / 3 : ℚ) ^ ap + 134217728 * (2 / 3 : ℚ) ^ aq + 268435456 * (2 / 3 : ℚ) ^ ar + 536870912 * (2 / 3 : ℚ) ^ as + 1073741824 * (2 / 3 : ℚ) ^ atx + 2147483648 * (2 / 3 : ℚ) ^ au + 4294967296 * (2 / 3 : ℚ) ^ av

def dio33S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_two_thirds_antitone {m n : ℕ} (h : m ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dio33_factor (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p) + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r) + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u) + 64 * (2 / 3 : ℚ) ^ (a + v) + 128 * (2 / 3 : ℚ) ^ (a + w) + 256 * (2 / 3 : ℚ) ^ (a + x) + 512 * (2 / 3 : ℚ) ^ (a + y) + 1024 * (2 / 3 : ℚ) ^ (a + z) + 2048 * (2 / 3 : ℚ) ^ (a + aa) + 4096 * (2 / 3 : ℚ) ^ (a + ab) + 8192 * (2 / 3 : ℚ) ^ (a + ac) + 16384 * (2 / 3 : ℚ) ^ (a + ad) + 32768 * (2 / 3 : ℚ) ^ (a + ae) + 65536 * (2 / 3 : ℚ) ^ (a + af) + 131072 * (2 / 3 : ℚ) ^ (a + ag) + 262144 * (2 / 3 : ℚ) ^ (a + ah) + 524288 * (2 / 3 : ℚ) ^ (a + ai) + 1048576 * (2 / 3 : ℚ) ^ (a + aj) + 2097152 * (2 / 3 : ℚ) ^ (a + ak) + 4194304 * (2 / 3 : ℚ) ^ (a + al) + 8388608 * (2 / 3 : ℚ) ^ (a + am) + 16777216 * (2 / 3 : ℚ) ^ (a + an) + 33554432 * (2 / 3 : ℚ) ^ (a + ao) + 67108864 * (2 / 3 : ℚ) ^ (a + ap) + 134217728 * (2 / 3 : ℚ) ^ (a + aq) + 268435456 * (2 / 3 : ℚ) ^ (a + ar) + 536870912 * (2 / 3 : ℚ) ^ (a + as) + 1073741824 * (2 / 3 : ℚ) ^ (a + atx) + 2147483648 * (2 / 3 : ℚ) ^ (a + au) + 4294967296 * (2 / 3 : ℚ) ^ (a + av)
      = dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av := by
  unfold dio33S dio33B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio33B_bounds (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) :
    1 ≤ dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ∧ dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ≤ 8589934591 := by
  unfold dio33B
  have h := fun n => (pow_two_thirds_pos n).le
  have h1 := fun n => pow_two_thirds_le_one n
  constructor <;> linarith [h p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag, h ah, h ai, h aj, h ak, h al, h am, h an, h ao, h ap, h aq, h ar, h as, h atx, h au, h av,
    h1 p, h1 q, h1 r, h1 s, h1 u, h1 v, h1 w, h1 x, h1 y, h1 z, h1 aa, h1 ab, h1 ac, h1 ad, h1 ae, h1 af, h1 ag, h1 ah, h1 ai, h1 aj, h1 ak, h1 al, h1 am, h1 an, h1 ao, h1 ap, h1 aq, h1 ar, h1 as, h1 atx, h1 au, h1 av]

theorem dio33B_gt_one (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) :
    1 < dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av := by
  unfold dio33B
  have h := fun n => (pow_two_thirds_pos n).le
  linarith [pow_two_thirds_pos p, h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag, h ah, h ai, h aj, h ak, h al, h am, h an, h ao, h ap, h aq, h ar, h as, h atx, h au, h av]

theorem dio33B_sharp (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzaa : z ≤ aa) (haaab : aa ≤ ab) (habac : ab ≤ ac) (hacad : ac ≤ ad) (hadae : ad ≤ ae) (haeaf : ae ≤ af) (hafag : af ≤ ag) (hagah : ag ≤ ah) (hahai : ah ≤ ai) (haiaj : ai ≤ aj) (hajak : aj ≤ ak) (hakal : ak ≤ al) (halam : al ≤ am) (haman : am ≤ an) (hanao : an ≤ ao) (haoap : ao ≤ ap) (hapaq : ap ≤ aq) (haqar : aq ≤ ar) (haras : ar ≤ as) (hasat : as ≤ atx) (hatau : atx ≤ au) (hauav : au ≤ av) :
    1 + 2 * (2 / 3 : ℚ) ^ p ≤ dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
      ∧ dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ≤ 1 + 8589934590 * (2 / 3 : ℚ) ^ p := by
  unfold dio33B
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
  have hat := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman) hanao) haoap) hapaq) haqar) haras) hasat)
  have hau := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman) hanao) haoap) hapaq) haqar) haras) hasat) hatau)
  have hav := pow_two_thirds_antitone (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hpq hqr) hrs) hsu) huv) hvw) hwx) hxy) hyz) hzaa) haaab) habac) hacad) hadae) haeaf) hafag) hagah) hahai) haiaj) hajak) hakal) halam) haman) hanao) haoap) hapaq) haqar) haras) hasat) hatau) hauav)
  constructor <;> linarith [h q, h r, h s, h u, h v, h w, h x, h y, h z, h aa, h ab, h ac, h ad, h ae, h af, h ag, h ah, h ai, h aj, h ak, h al, h am, h an, h ao, h ap, h aq, h ar, h as, h atx, h au, h av]

theorem dio33S_bounds (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
      ∧ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ≤ 8589934591 * (2 / 3 : ℚ) ^ a := by
  unfold dio33S
  have ha := (pow_two_thirds_pos a).le
  have hb := dio33B_bounds p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
  constructor
  · calc (2 / 3 : ℚ) ^ a = (2 / 3 : ℚ) ^ a * 1 := by ring
      _ ≤ (2 / 3 : ℚ) ^ a * dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av :=
          mul_le_mul_of_nonneg_left hb.1 ha
  · calc (2 / 3 : ℚ) ^ a * dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
        ≤ (2 / 3 : ℚ) ^ a * 8589934591 :=
          mul_le_mul_of_nonneg_left hb.2 ha
      _ = 8589934591 * (2 / 3 : ℚ) ^ a := by ring

theorem dio33_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ)
    (hV : V = dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
      ∧ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ≤ V + eps' := by
  constructor <;> linarith

theorem dio33_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af → af ≤ ag → ag ≤ ah → ah ≤ ai → ai ≤ aj → aj ≤ ak → ak ≤ al → al ≤ am → am ≤ an → an ≤ ao → ao ≤ ap → ap ≤ aq → aq ≤ ar → ar ≤ as → as ≤ atx → atx ≤ au → au ≤ av →
      ¬ (V - bnd ≤ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
        ∧ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ≤ V + eps')) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ af ≤ ag ∧ ag ≤ ah ∧ ah ≤ ai ∧ ai ≤ aj ∧ aj ≤ ak ∧ ak ≤ al ∧ al ≤ am ∧ am ≤ an ∧ an ≤ ao ∧ ao ≤ ap ∧ ap ≤ aq ∧ aq ≤ ar ∧ ar ≤ as ∧ as ≤ atx ∧ atx ≤ au ∧ au ≤ av ∧ ∃ theta : ℚ,
        V = dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, v, w, x, y, z, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, atx, au, av, hpq, hqr, hrs, hsu, huv, hvw, hwx, hxy, hyz, hzaa, haaab, habac, hacad, hadae, haeaf, hafag, hagah, hahai, haiaj, hajak, hakal, halam, haman, hanao, haoap, hapaq, haqar, haras, hasat, hatau, hauav, theta, hV, hlo, hhi⟩
  exact hnone a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman hanao haoap hapaq haqar haras hasat hatau hauav
    (dio33_mem_interval V theta bnd eps' a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av hV hlo hhi)

theorem dio33_prune_of_tol_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ, p ≤ q → q ≤ r → r ≤ s → s ≤ u → u ≤ v → v ≤ w → w ≤ x → x ≤ y → y ≤ z → z ≤ aa → aa ≤ ab → ab ≤ ac → ac ≤ ad → ad ≤ ae → ae ≤ af → af ≤ ag → ag ≤ ah → ah ≤ ai → ai ≤ aj → aj ≤ ak → ak ≤ al → al ≤ am → am ≤ an → an ≤ ao → ao ≤ ap → ap ≤ aq → aq ≤ ar → ar ≤ as → as ≤ atx → atx ≤ au → au ≤ av →
      ¬ (V - bnd - 2 / 10 ^ 9 ≤ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
        ∧ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ≤ V + eps' + 2 / 10 ^ 9)) :
    ¬ ∃ a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ aa ∧ aa ≤ ab ∧ ab ≤ ac ∧ ac ≤ ad ∧ ad ≤ ae ∧ ae ≤ af ∧ af ≤ ag ∧ ag ≤ ah ∧ ah ≤ ai ∧ ai ≤ aj ∧ aj ≤ ak ∧ ak ≤ al ∧ al ≤ am ∧ am ≤ an ∧ an ≤ ao ∧ ao ≤ ap ∧ ap ≤ aq ∧ aq ≤ ar ∧ ar ≤ as ∧ as ≤ atx ∧ atx ≤ au ∧ au ≤ av ∧ ∃ theta : ℚ,
        V = dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio33_prune V bnd eps'
  intro a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman hanao haoap hapaq haqar haras hasat hatau hauav hmem
  exact hcert a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av hpq hqr hrs hsu huv hvw hwx hxy hyz hzaa haaab habac hacad hadae haeaf hafag hagah hahai haiaj hajak hakal halam haman hanao haoap hapaq haqar haras hasat hatau hauav
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem dio33_trunc_av (av : ℕ) (hav : 105 ≤ av) :
    4294967296 * (2 / 3 : ℚ) ^ av < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ av ≤ (2 / 3 : ℚ) ^ 105 :=
    pow_two_thirds_antitone hav
  have hnum : 4294967296 * (2 / 3 : ℚ) ^ 105 < 2 / 10 ^ 9 := by
    norm_num
  linarith

end CollatzConjecture.Gap46DIO33Prune
