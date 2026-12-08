import Mathlib
import Collatz.Community.Ledger.PadeAdjacentSwitch
import Collatz.Community.Ledger.PadeShiftIdentity

/-! Authorized frozen Forms/remainder/coverage delivery. Every original
component keeps its proof body, namespace and authorship. Only redundant
imports are removed. Remainder author ea77db8b; coverage author05602ffc;
sole publisher coordinated under existing integration part m-d25729afe550. -/


/- Authorized source component: PadeGrowthBundleImportFix.lean -/


/-!
The two exact integer linear forms in the paper-277 growth argument.
This module supplies the algebraic master-equation -> prime-power-divisibility
bridge. The actual Padé remainder congruences remain explicit inputs; this
does not prove them, adjacent nonvanishing, analytic bounds or Growth.
P/Q definitions are imported unchanged from the accepted switch module.
-/
namespace CollatzConjecture.PadeCofactorForms

open PadeAdjacentSwitch

set_option maxHeartbeats 2000000

/-- Place two uses a3^(M-2N)P+cQ. -/
theorem two_form_identity {a b c P Q : ℤ} {M L N : ℕ}
    (hscale : 2*N ≤ M) (hmaster : a*3^M+c=b*2^L) :
    a*3^(M-2*N)*P+c*Q = b*2^L*Q -
      a*3^(M-2*N)*(3^(2*N)*Q-P) := by
  have hp : (3:ℤ)^M = 3^(M-2*N)*3^(2*N) := by
    rw [← pow_add, Nat.sub_add_cancel hscale]
  calc
    _ = (a*3^M+c)*Q-a*3^(M-2*N)*(3^(2*N)*Q-P) := by rw [hp]; ring
    _ = _ := by rw [hmaster]

/-- The sign in the place-three form is essential. -/
theorem three_form_identity {a b c P Q : ℤ} {M L N : ℕ}
    (hscale : 3*N ≤ L) (hmaster : a*3^M+c=b*2^L) :
    (-1:ℤ)^N*b*2^(L-3*N)*P-c*Q = a*3^M*Q -
      (-1:ℤ)^N*b*2^(L-3*N)*(((-1:ℤ)^N)*2^(3*N)*Q-P) := by
  have hs : ((-1:ℤ)^N)*((-1:ℤ)^N)=1 := by rw [← mul_pow]; norm_num
  have hp : (2:ℤ)^L = 2^(L-3*N)*2^(3*N) := by
    rw [← pow_add, Nat.sub_add_cancel hscale]
  have hz : ((-1:ℤ)^N*b*2^(L-3*N))*(((-1:ℤ)^N)*2^(3*N)*Q) = b*2^L*Q := by
    calc
      _ = (((-1:ℤ)^N)*((-1:ℤ)^N))*(b*(2^(L-3*N)*2^(3*N))*Q) := by ring
      _ = _ := by rw [hs, one_mul, ← hp]
  have hm : b*2^L-c=a*3^M := by linarith [hmaster]
  calc
    _ = (b*2^L-c)*Q -
        (-1:ℤ)^N*b*2^(L-3*N)*(((-1:ℤ)^N)*2^(3*N)*Q-P) := by
      rw [mul_sub, hz]
      ring
    _ = _ := by rw [hm]

theorem two_form_dvd {a b c P Q : ℤ} {M L N k : ℕ}
    (hscale : 2*N ≤ M) (hmaster : a*3^M+c=b*2^L)
    (hrem : (2:ℤ)^k ∣ 3^(2*N)*Q-P) :
    (2:ℤ)^(min L k) ∣ a*3^(M-2*N)*P+c*Q := by
  rw [two_form_identity hscale hmaster]
  apply dvd_sub
  · exact ((pow_dvd_pow (2:ℤ) (Nat.min_le_left L k)).mul_left b).mul_right Q
  · exact ((pow_dvd_pow (2:ℤ) (Nat.min_le_right L k)).trans hrem).mul_left _

theorem three_form_dvd {a b c P Q : ℤ} {M L N k : ℕ}
    (hscale : 3*N ≤ L) (hmaster : a*3^M+c=b*2^L)
    (hrem : (3:ℤ)^k ∣ ((-1:ℤ)^N)*2^(3*N)*Q-P) :
    (3:ℤ)^(min M k) ∣ (-1:ℤ)^N*b*2^(L-3*N)*P-c*Q := by
  rw [three_form_identity hscale hmaster]
  apply dvd_sub
  · exact ((pow_dvd_pow (3:ℤ) (Nat.min_le_left M k)).mul_left a).mul_right Q
  · exact ((pow_dvd_pow (3:ℤ) (Nat.min_le_right M k)).trans hrem).mul_left _

def placeTwoForm (a c : ℤ) (M N p q : ℕ) : ℤ :=
  a*3^(M-2*N)*numerator N p q (-8)+c*denominator N p q (-8)

def placeThreeForm (b c : ℤ) (L N p q : ℕ) : ℤ :=
  (-1:ℤ)^N*b*2^(L-3*N)*numerator N p q 9-c*denominator N p q 9

theorem place_two_dvd {a b c : ℤ} {M L p q : ℕ}
    (hmaster : a*3^M+c=b*2^L)
    (hrem : (2:ℤ)^(3*(p+q+1)) ∣
      (1-(-8:ℤ))^(M/2)*denominator (M/2) p q (-8)-numerator (M/2) p q (-8)) :
    (2:ℤ)^(min L (3*(p+q+1))) ∣ placeTwoForm a c M (M/2) p q := by
  have hs : 2*(M/2) ≤ M := by omega
  have hp : (3:ℤ)^(2*(M/2)) = (1-(-8:ℤ))^(M/2) := by
    rw [pow_mul]
    norm_num
  unfold placeTwoForm
  apply two_form_dvd hs hmaster
  simpa only [hp] using hrem

theorem place_three_dvd {a b c : ℤ} {M L p q : ℕ}
    (hmaster : a*3^M+c=b*2^L)
    (hrem : (3:ℤ)^(2*(p+q+1)) ∣
      (1-(9:ℤ))^(L/3)*denominator (L/3) p q 9-numerator (L/3) p q 9) :
    (3:ℤ)^(min M (2*(p+q+1))) ∣ placeThreeForm b c L (L/3) p q := by
  have hs : 3*(L/3) ≤ L := by omega
  have hp : ((-1:ℤ)^(L/3))*2^(3*(L/3)) = (1-(9:ℤ))^(L/3) := by
    rw [pow_mul, ← mul_pow]
    norm_num
  unfold placeThreeForm
  apply three_form_dvd hs hmaster
  simpa only [hp] using hrem

theorem common_divisor_two {D a c : ℤ} {M N p q : ℕ}
    (hP : D ∣ numerator N p q (-8)) (hQ : D ∣ denominator N p q (-8)) :
    D ∣ placeTwoForm a c M N p q :=
  dvd_add (hP.mul_left _) (hQ.mul_left _)

theorem common_divisor_three {D b c : ℤ} {L N p q : ℕ}
    (hP : D ∣ numerator N p q 9) (hQ : D ∣ denominator N p q 9) :
    D ∣ placeThreeForm b c L N p q :=
  dvd_sub (hP.mul_left _) (hQ.mul_left _)

/-- One baseline degree controls both adjacent forms (and every higher degree)
once the corresponding actual remainder congruence is supplied. -/
theorem place_two_uniform_order {a b c : ℤ} {M L p p' q : ℕ}
    (hdegree : p ≤ p') (hmaster : a*3^M+c=b*2^L)
    (hrem : (2:ℤ)^(3*(p'+q+1)) ∣
      (1-(-8:ℤ))^(M/2)*denominator (M/2) p' q (-8)-numerator (M/2) p' q (-8)) :
    (2:ℤ)^(min L (3*(p+q+1))) ∣ placeTwoForm a c M (M/2) p' q := by
  exact (pow_dvd_pow (2:ℤ) (show min L (3*(p+q+1)) ≤ min L (3*(p'+q+1)) by omega)).trans
    (place_two_dvd hmaster hrem)

theorem place_three_uniform_order {a b c : ℤ} {M L p p' q : ℕ}
    (hdegree : p ≤ p') (hmaster : a*3^M+c=b*2^L)
    (hrem : (3:ℤ)^(2*(p'+q+1)) ∣
      (1-(9:ℤ))^(L/3)*denominator (L/3) p' q 9-numerator (L/3) p' q 9) :
    (3:ℤ)^(min M (2*(p+q+1))) ∣ placeThreeForm b c L (L/3) p' q := by
  exact (pow_dvd_pow (3:ℤ) (show min M (2*(p+q+1)) ≤ min M (2*(p'+q+1)) by omega)).trans
    (place_three_dvd hmaster hrem)

/-- Synthetic positive master equation: both plausible sign changes lose
the claimed divisibility. This is not asserted to be a Collatz path. -/
theorem sign_controls :
    (3:ℤ)^6+295=2^10 ∧
    placeTwoForm 1 295 6 3 1 1 = -4096 ∧
    placeThreeForm 1 295 10 3 1 1 = -5832 ∧
    ¬ ((2:ℤ)^9 ∣ numerator 3 1 1 (-8)-295*denominator 3 1 1 (-8)) ∧
    ¬ ((3:ℤ)^6 ∣ 2*numerator 3 1 1 9-295*denominator 3 1 1 9) := by
  decide

#print axioms two_form_dvd
#print axioms three_form_dvd
#print axioms place_two_dvd
#print axioms place_three_dvd
#print axioms place_two_uniform_order
#print axioms place_three_uniform_order
#print axioms sign_controls

end CollatzConjecture.PadeCofactorForms



/-!
# Exact matrix certificate for the seven-row prime-free growth target

Data: paper277 v1 m22_cert.json, ALL-kind0/capped-tier0, unchanged.
Original full certificate SHA256 d68b99f9314368dcb436b3e4ccea97efa836996bc0ce5e51c578923d5938117f.
The weighted-path proof follows the existing RunGrowth14424Matrix method;
its authors retain credit. This is formalization of existing source data,
not a new growth constant. Actual Collatz per-edge validity still requires
the independent Padé/remainder/complete-cover proof. No cycle exclusion or
unconditional Growth theorem is asserted by this standalone module.
-/
namespace CollatzConjecture.PrimeFreeGrowthMatrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def W : Matrix (Fin 29) (Fin 29) ℕ :=
  ![![1701840526497, 1718178195552, 1726347030079, 1726347030079, 1734515864606, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132, 1742684699132],
    ![1691075953738, 1705495626552, 1713604163604, 1713604163604, 1721712700655, 1721712700655, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706, 1729821237706],
    ![1692813057551, 1692813057551, 1700861297127, 1700861297127, 1710526045565, 1710526045565, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278, 1716957776278],
    ![1680130488550, 1680130488550, 1688118430650, 1688118430650, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851, 1704094314851],
    ![1669004130937, 1667447919549, 1676901626824, 1675375564174, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424, 1691230853424],
    ![1662632697698, 1662632697698, 1670500044848, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997, 1678367391997],
    ![1649889831222, 1657696880896, 1657696880896, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570, 1665503930570],
    ![1637146964746, 1644893716945, 1644893716945, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143, 1652640469143],
    ![1624404098270, 1639777007716, 1633345277003, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716, 1639777007716],
    ![1619287389042, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289, 1626913546289],
    ![1607618354148, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861, 1614050084861],
    ![1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435, 1601186623435],
    ![1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007, 1588323162007],
    ![1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580, 1575459700580],
    ![1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153, 1562596239153],
    ![1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726, 1549732777726],
    ![1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299, 1536869316299],
    ![1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872, 1524005854872],
    ![1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445, 1511142393445],
    ![1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018, 1498278932018],
    ![1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590, 1485415470590],
    ![1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164, 1472552009164],
    ![1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736, 1459688547736],
    ![1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882, 1433961624882],
    ![1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028, 1408234702028],
    ![1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746, 1369644317746],
    ![1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038, 1318190472038],
    ![1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902, 1253873164902],
    ![1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340, 1176692396340]]

def V : Fin 29 → ℕ :=
  ![1120856133430, 1112582640443, 1109915971814, 1101600472453, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776, 1099511627776]

private theorem finite_checks :
    (∀ i : Fin 29, 0 < V i) ∧
    (∀ i j : Fin 29, 50000 * W i j * V j < 77739 * 2 ^ 40 * V i) ∧
    (∀ i j : Fin 29, 20 * V i ≤ 21 * V j) := by
  decide +kernel

theorem V_pos (i : Fin 29) : 0 < V i :=
  finite_checks.1 i

theorem weighted_edge (i j : Fin 29) :
    50000 * W i j * V j < 77739 * 2 ^ 40 * V i :=
  finite_checks.2.1 i j

theorem weight_oscillation (i j : Fin 29) : 20 * V i ≤ 21 * V j :=
  finite_checks.2.2 i j

/-- Real form of the exact weighted-edge inequality. -/
theorem weighted_edge_real (i j : Fin 29) :
    (V j : ℝ) * ((W i j : ℝ) / (2 : ℝ) ^ 40) ≤
      (77739 / 50000 : ℝ) * (V i : ℝ) := by
  have h : (50000 : ℝ) * (W i j : ℝ) * (V j : ℝ) ≤
      77739 * (2 : ℝ) ^ 40 * (V i : ℝ) := by
    exact_mod_cast (Nat.le_of_lt (weighted_edge i j))
  norm_num at h ⊢
  nlinarith only [h]

/-- Weighted heights contract by at most `77739/50000` at each edge. -/
theorem weighted_height_bound (height : ℕ → ℝ) (state : ℕ → Fin 29)
    (hheight : ∀ t, 0 ≤ height t)
    (k : ℕ)
    (hedge : ∀ t < k, height (t + 1) ≤
      ((W (state t) (state (t + 1)) : ℝ) / (2 : ℝ) ^ 40) * height t)
    :
    (V (state k) : ℝ) * height k ≤
      (77739 / 50000 : ℝ) ^ k * ((V (state 0) : ℝ) * height 0) := by
  have hstep : ∀ t < k, (V (state (t + 1)) : ℝ) * height (t + 1) ≤
      (77739 / 50000 : ℝ) * ((V (state t) : ℝ) * height t) := by
    intro t ht
    have hV : (0 : ℝ) ≤ (V (state (t + 1)) : ℝ) := by positivity
    calc
      _ ≤ (V (state (t + 1)) : ℝ) *
          (((W (state t) (state (t + 1)) : ℝ) / (2 : ℝ) ^ 40) * height t) :=
        mul_le_mul_of_nonneg_left (hedge t ht) hV
      _ = ((V (state (t + 1)) : ℝ) *
          ((W (state t) (state (t + 1)) : ℝ) / (2 : ℝ) ^ 40)) * height t := by ring
      _ ≤ ((77739 / 50000 : ℝ) * (V (state t) : ℝ)) * height t :=
        mul_le_mul_of_nonneg_right
          (weighted_edge_real (state t) (state (t + 1))) (hheight t)
      _ = _ := by ring
  have hbound (r : ℕ) : r ≤ k →
      (V (state r) : ℝ) * height r ≤
        (77739 / 50000 : ℝ) ^ r * ((V (state 0) : ℝ) * height 0) := by
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      calc
        _ ≤ (77739 / 50000 : ℝ) * ((V (state r) : ℝ) * height r) :=
          hstep r (by omega)
        _ ≤ (77739 / 50000 : ℝ) *
            ((77739 / 50000 : ℝ) ^ r * ((V (state 0) : ℝ) * height 0)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  exact hbound k le_rfl

/-- The all-run envelope, conditional only on actual per-edge estimates.
Connecting these estimates to Collatz runs is a separate formal boundary. -/
theorem height_bound (height : ℕ → ℝ) (state : ℕ → Fin 29)
    (hheight : ∀ t, 0 ≤ height t)
    (k : ℕ)
    (hedge : ∀ t < k, height (t + 1) ≤
      ((W (state t) (state (t + 1)) : ℝ) / (2 : ℝ) ^ 40) * height t)
    :
    height k ≤ (21 / 20 : ℝ) * (77739 / 50000 : ℝ) ^ k * height 0 := by
  have hweighted := weighted_height_bound height state hheight k hedge
  have hratio : (V (state 0) : ℝ) ≤ (21 / 20 : ℝ) * (V (state k) : ℝ) := by
    have h : (20 : ℝ) * (V (state 0) : ℝ) ≤ 21 * (V (state k) : ℝ) := by
      exact_mod_cast weight_oscillation (state 0) (state k)
    linarith
  have hnonneg : 0 ≤ (77739 / 50000 : ℝ) ^ k * height 0 := by
    exact mul_nonneg (by positivity) (hheight 0)
  have hVk : (0 : ℝ) < (V (state k) : ℝ) := by exact_mod_cast V_pos (state k)
  apply (mul_le_mul_iff_right₀ hVk).mp
  calc
    _ ≤ (77739 / 50000 : ℝ) ^ k * ((V (state 0) : ℝ) * height 0) := hweighted
    _ = (V (state 0) : ℝ) * ((77739 / 50000 : ℝ) ^ k * height 0) := by ring
    _ ≤ ((21 / 20 : ℝ) * (V (state k) : ℝ)) *
          ((77739 / 50000 : ℝ) ^ k * height 0) :=
      mul_le_mul_of_nonneg_right hratio hnonneg
    _ = _ := by ring

/-- Any finite interval is controlled using only its own transition bounds.
This is the interface needed for actual high true-trough segments. -/
theorem height_bound_between (height : ℕ → ℝ) (state : ℕ → Fin 29)
    (hheight : ∀ t, 0 ≤ height t) (b r : ℕ) (hbr : b ≤ r)
    (hedge : ∀ t, b ≤ t → t < r → height (t + 1) ≤
      ((W (state t) (state (t + 1)) : ℝ) / (2 : ℝ)^40) * height t) :
    height r ≤ (21/20 : ℝ) * (77739/50000 : ℝ)^(r-b) * height b := by
  have h := height_bound (fun t => height (b+t)) (fun t => state (b+t))
    (fun t => hheight (b+t)) (r-b) (by
      intro t ht
      simpa only [Nat.add_assoc] using hedge (b+t) (by omega) (by omega))
  have he : b+(r-b) = r := by omega
  simpa only [he,Nat.add_zero] using h

#print axioms V_pos
#print axioms weighted_edge
#print axioms weight_oscillation
#print axioms height_bound
#print axioms height_bound_between

end CollatzConjecture.PrimeFreeGrowthMatrix



/-!
# Sound corner tests for the six-variable forward Padé witness

The forward coordinate expressions and four strict rate comparisons are
those in source277 `src/covers.py`, kind=ALL. Original Padé/certificate
mathematics retains its authors' credit. This file proves the missing
continuous-box propagation, including degenerate boxes and shared faces.
It does not prove the analytic rate bounds, interval evaluator, tree/data
acceptance, actual-run normalization, or Growth.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace CollatzConjecture.PadeForwardCorners
open Finset
noncomputable section

section Corners
variable {ι : Type*} [DecidableEq ι]

def SeparatelyAffine (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (x : ι → ℝ) (i : ι) (a b t : ℝ),
    f (Function.update x i ((1-t)*a+t*b)) =
      (1-t)*f (Function.update x i a)+t*f (Function.update x i b)

def InBox (lo hi x : ι → ℝ) : Prop := ∀ i, lo i ≤ x i ∧ x i ≤ hi i

def IsCorner (lo hi x : ι → ℝ) : Prop := ∀ i, x i = lo i ∨ x i = hi i

def vertex (lo hi : ι → ℝ) (bits : ι → Bool) : ι → ℝ :=
  fun i => if bits i then hi i else lo i

theorem coordinate_min_le {f : (ι → ℝ) → ℝ} (hf : SeparatelyAffine f)
    (x : ι → ℝ) (i : ι) (a b : ℝ) (ha : a ≤ x i) (hb : x i ≤ b) :
    min (f (Function.update x i a)) (f (Function.update x i b)) ≤ f x := by
  by_cases he : a = b
  · have hx : b = x i := by linarith
    rw [he,hx,Function.update_eq_self,min_self]
  · have hab : a < b := (lt_or_eq_of_le (ha.trans hb)).resolve_right he
    have hd : 0 < b-a := sub_pos.mpr hab
    let t := (x i-a)/(b-a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hx : (1-t)*a+t*b = x i := by
      dsimp [t]
      field_simp
      nlinarith
    have heq := hf x i a b t
    rw [hx, Function.update_eq_self] at heq
    let c := min (f (Function.update x i a)) (f (Function.update x i b))
    have hca : c ≤ f (Function.update x i a) := min_le_left _ _
    have hcb : c ≤ f (Function.update x i b) := min_le_right _ _
    have h₀ := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hca)
    have h₁ := mul_nonneg ht0 (sub_nonneg.mpr hcb)
    change c ≤ f x
    nlinarith

private theorem exists_corner_le_aux {f : (ι → ℝ) → ℝ} (hf : SeparatelyAffine f)
    (lo hi : ι → ℝ) (s : Finset ι) :
    ∀ x : ι → ℝ, (∀ i ∈ s, lo i ≤ x i ∧ x i ≤ hi i) →
      (∀ i ∉ s, x i = lo i ∨ x i = hi i) →
      ∃ y : ι → ℝ, IsCorner lo hi y ∧ f y ≤ f x := by
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hc
    exact ⟨x, fun i => hc i (by simp), le_rfl⟩
  | @insert i s hiS ih =>
    intro x hb hc
    have hbi := hb i (mem_insert_self i s)
    have hmin := coordinate_min_le hf x i (lo i) (hi i) hbi.1 hbi.2
    obtain ⟨a,ha,hle⟩ : ∃ a : ℝ, (a=lo i ∨ a=hi i) ∧
        f (Function.update x i a) ≤ f x := by
      rcases min_le_iff.mp hmin with h | h
      · exact ⟨lo i, Or.inl rfl, h⟩
      · exact ⟨hi i, Or.inr rfl, h⟩
    have hb' : ∀ j ∈ s, lo j ≤ (Function.update x i a) j ∧
        (Function.update x i a) j ≤ hi j := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hiS hj
      simpa only [Function.update_of_ne hji] using hb j (mem_insert_of_mem hj)
    have hc' : ∀ j ∉ s, (Function.update x i a) j=lo j ∨
        (Function.update x i a) j=hi j := by
      intro j hj
      by_cases hji : j=i
      · subst j
        simpa only [Function.update_self] using ha
      · simpa only [Function.update_of_ne hji] using
          hc j (by simp only [mem_insert, not_or]; exact ⟨hji,hj⟩)
    obtain ⟨y,hy,hyf⟩ := ih (Function.update x i a) hb' hc'
    exact ⟨y,hy,hyf.trans hle⟩

theorem exists_corner_le [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : SeparatelyAffine f) {lo hi x : ι → ℝ} (hx : InBox lo hi x) :
    ∃ y : ι → ℝ, IsCorner lo hi y ∧ f y ≤ f x := by
  exact exists_corner_le_aux hf lo hi univ x (fun i _ => hx i)
    (fun i h => False.elim (h (mem_univ i)))

theorem nonneg_of_corners [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : SeparatelyAffine f) {lo hi x : ι → ℝ} (hx : InBox lo hi x)
    (hc : ∀ y, IsCorner lo hi y → 0 ≤ f y) : 0 ≤ f x := by
  obtain ⟨y,hy,hfxy⟩ := exists_corner_le hf hx
  exact (hc y hy).trans hfxy

theorem pos_of_corners [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : SeparatelyAffine f) {lo hi x : ι → ℝ} (hx : InBox lo hi x)
    (hc : ∀ y, IsCorner lo hi y → 0 < f y) : 0 < f x := by
  obtain ⟨y,hy,hfxy⟩ := exists_corner_le hf hx
  exact (hc y hy).trans_le hfxy

omit [DecidableEq ι] in
theorem exists_vertex {lo hi y : ι → ℝ} (hy : IsCorner lo hi y) :
    ∃ bits : ι → Bool, vertex lo hi bits = y := by
  classical
  refine ⟨fun i => decide (y i = hi i), ?_⟩
  funext i
  by_cases he : y i = hi i
  · simp [vertex, he]
  · simpa only [vertex,decide_eq_true_eq,he,ite_false] using
      ((hy i).resolve_right he).symm

theorem nonneg_of_vertices [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : SeparatelyAffine f) {lo hi x : ι → ℝ} (hx : InBox lo hi x)
    (hc : ∀ bits : ι → Bool, 0 ≤ f (vertex lo hi bits)) : 0 ≤ f x := by
  apply nonneg_of_corners hf hx
  intro y hy
  obtain ⟨b,rfl⟩ := exists_vertex hy
  exact hc b

theorem pos_of_vertices [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : SeparatelyAffine f) {lo hi x : ι → ℝ} (hx : InBox lo hi x)
    (hc : ∀ bits : ι → Bool, 0 < f (vertex lo hi bits)) : 0 < f x := by
  apply pos_of_corners hf hx
  intro y hy
  obtain ⟨b,rfl⟩ := exists_vertex hy
  exact hc b

theorem SeparatelyAffine.add {f g : (ι → ℝ) → ℝ}
    (hf : SeparatelyAffine f) (hg : SeparatelyAffine g) :
    SeparatelyAffine (fun x => f x+g x) := by
  intro x i a b t
  dsimp only
  rw [hf x i a b t,hg x i a b t]
  ring

theorem SeparatelyAffine.sub {f g : (ι → ℝ) → ℝ}
    (hf : SeparatelyAffine f) (hg : SeparatelyAffine g) :
    SeparatelyAffine (fun x => f x-g x) := by
  intro x i a b t
  dsimp only
  rw [hf x i a b t,hg x i a b t]
  ring

theorem SeparatelyAffine.const_mul {f : (ι → ℝ) → ℝ}
    (hf : SeparatelyAffine f) (c : ℝ) : SeparatelyAffine (fun x => c*f x) := by
  intro x i a b t
  dsimp only
  rw [hf x i a b t]
  ring

theorem SeparatelyAffine.div_const {f : (ι → ℝ) → ℝ}
    (hf : SeparatelyAffine f) (c : ℝ) : SeparatelyAffine (fun x => f x/c) := by
  intro x i a b t
  dsimp only
  rw [hf x i a b t]
  ring
end Corners

/- Coordinate order is a,b,rho,lambda,t,eta. Output order is
t,u,g,next_u,v,S,M,L,a,b*g, exactly the kind=ALL formulas. -/
def forward (theta : ℝ) (x : Fin 6 → ℝ) : Fin 10 → ℝ :=
  let a := x 0
  let b := x 1
  let rho := x 2
  let lam := x 3
  let t := x 4
  let eta := x 5
  let u := 1-a-t
  let peak := 1+(theta-1)*u
  let g := rho*peak
  let diff := (1-rho+eta)*peak
  let v := diff*lam/(2-theta)
  let s := diff+theta*v
  let next := (1-b)*g-t
  ![t,u,g,next,v,s,u+v,next+s,a,b*g]

theorem forward_affine (theta : ℝ) (k : Fin 10) :
    SeparatelyAffine (fun x => forward theta x k) := by
  intro x i a b t
  fin_cases i <;> fin_cases k <;> simp [forward,Function.update] <;> ring

/-- `false` is the place-two witness; `true` is place three. -/
def degree (theta : ℝ) (place : Bool) (x : Fin 6 → ℝ) : ℝ :=
  if place then forward theta x 7/3 else forward theta x 6/2

def modulus (theta : ℝ) (place : Bool) (x : Fin 6 → ℝ) : ℝ :=
  if place then theta*forward theta x 6 else forward theta x 7

def active (theta : ℝ) (place : Bool) (x : Fin 6 → ℝ) : ℝ :=
  if place then forward theta x 9 else forward theta x 8

theorem degree_affine (theta : ℝ) (place : Bool) :
    SeparatelyAffine (degree theta place) := by
  cases place
  · change SeparatelyAffine (fun x => forward theta x 6/2)
    exact (forward_affine theta 6).div_const 2
  · change SeparatelyAffine (fun x => forward theta x 7/3)
    exact (forward_affine theta 7).div_const 3

theorem modulus_affine (theta : ℝ) (place : Bool) :
    SeparatelyAffine (modulus theta place) := by
  cases place
  · change SeparatelyAffine (fun x => forward theta x 7)
    exact forward_affine theta 7
  · change SeparatelyAffine (fun x => theta*forward theta x 6)
    exact (forward_affine theta 6).const_mul theta

theorem active_affine (theta : ℝ) (place : Bool) :
    SeparatelyAffine (active theta place) := by
  cases place
  · change SeparatelyAffine (fun x => forward theta x 8)
    exact forward_affine theta 8
  · change SeparatelyAffine (fun x => forward theta x 9)
    exact forward_affine theta 9

/-- Nonnegative guards in the original kind=ALL basis: u,next_u,v,
degree,active, and degree-(nstar+1)*t. -/
def guards (theta : ℝ) (place : Bool) (nstar : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![forward theta x 1,forward theta x 3,forward theta x 4,
    degree theta place x,active theta place x,
    degree theta place x-(nstar+1)*forward theta x 0]

/-- The four strict comparisons hidden by the source's min/max test.
D,P,Q are fixed rate constants, already divided by its working precision. -/
def margins (theta : ℝ) (place : Bool) (D P Q : ℝ)
    (x : Fin 6 → ℝ) : Fin 4 → ℝ :=
  let n := degree theta place x
  let m := modulus theta place x
  let h := active theta place x
  let t := forward theta x 0
  let s := forward theta x 5
  ![m-h-P*n,m-s-Q*n,D*(n-t)-h-P*n,D*(n-t)-s-Q*n]

theorem guards_affine (theta : ℝ) (place : Bool) (nstar : ℝ) (k : Fin 6) :
    SeparatelyAffine (fun x => guards theta place nstar x k) := by
  fin_cases k
  · simpa [guards] using forward_affine theta 1
  · simpa [guards] using forward_affine theta 3
  · simpa [guards] using forward_affine theta 4
  · simpa [guards] using degree_affine theta place
  · simpa [guards] using active_affine theta place
  · simpa [guards] using
      (degree_affine theta place).sub ((forward_affine theta 0).const_mul (nstar+1))

theorem margins_affine (theta : ℝ) (place : Bool) (D P Q : ℝ) (k : Fin 4) :
    SeparatelyAffine (fun x => margins theta place D P Q x k) := by
  have hn := degree_affine theta place
  have hm := modulus_affine theta place
  have ha := active_affine theta place
  have ht := forward_affine theta 0
  have hs := forward_affine theta 5
  fin_cases k
  · simpa [margins] using (hm.sub ha).sub (hn.const_mul P)
  · simpa [margins] using (hm.sub hs).sub (hn.const_mul Q)
  · simpa [margins] using (((hn.sub ht).const_mul D).sub ha).sub (hn.const_mul P)
  · simpa [margins] using (((hn.sub ht).const_mul D).sub hs).sub (hn.const_mul Q)

def ValidWitness (theta : ℝ) (place : Bool) (nstar D P Q : ℝ)
    (x : Fin 6 → ℝ) : Prop :=
  (∀ k,0 ≤ guards theta place nstar x k) ∧
    ∀ k,0 < margins theta place D P Q x k

/-- Soundness of the exact 64-vertex test on arbitrary closed real boxes.
No nondegeneracy, interior-only, or independent random-coordinate premise. -/
theorem witness_of_vertices (theta : ℝ) (place : Bool) (nstar D P Q : ℝ)
    {lo hi x : Fin 6 → ℝ} (hx : InBox lo hi x)
    (hc : ∀ bits : Fin 6 → Bool,
      ValidWitness theta place nstar D P Q (vertex lo hi bits)) :
    ValidWitness theta place nstar D P Q x := by
  constructor
  · intro k
    exact nonneg_of_vertices (guards_affine theta place nstar k) hx (fun b => (hc b).1 k)
  · intro k
    exact pos_of_vertices (margins_affine theta place D P Q k) hx (fun b => (hc b).2 k)

/-- The propagated threshold has the source's nstar+1 floor safety margin. -/
theorem witness_threshold (theta : ℝ) (place : Bool) (nstar D P Q : ℝ)
    {x : Fin 6 → ℝ} (hx : ValidWitness theta place nstar D P Q x) :
    (nstar+1)*forward theta x 0 ≤ degree theta place x := by
  have hh := hx.1 5
  simpa [guards] using hh

/-- The propagated strict margins recover the original min/max witness.
It is consequently a valid fixed witness at EVERY point in the box. -/
theorem witness_comparison (theta : ℝ) (place : Bool) (nstar D P Q : ℝ)
    {x : Fin 6 → ℝ} (hx : ValidWitness theta place nstar D P Q x) :
    max (active theta place x+P*degree theta place x)
        (forward theta x 5+Q*degree theta place x) <
      min (modulus theta place x) (D*(degree theta place x-forward theta x 0)) := by
  have h0 : 0 < modulus theta place x-active theta place x-P*degree theta place x := by
    simpa [margins] using hx.2 0
  have h1 : 0 < modulus theta place x-forward theta x 5-Q*degree theta place x := by
    simpa [margins] using hx.2 1
  have h2 : 0 < D*(degree theta place x-forward theta x 0)-active theta place x-P*degree theta place x := by
    simpa [margins] using hx.2 2
  have h3 : 0 < D*(degree theta place x-forward theta x 0)-forward theta x 5-Q*degree theta place x := by
    simpa [margins] using hx.2 3
  exact lt_min (max_lt (by linarith) (by linarith))
    (max_lt (by linarith) (by linarith))

theorem vertex_count : Fintype.card (Fin 6 → Bool) = 64 := by decide

#print axioms witness_of_vertices
#print axioms witness_threshold
#print axioms witness_comparison
end
end CollatzConjecture.PadeForwardCorners



/-!
# Adjacent Padé forms at the place two cannot both vanish

Uniform supporting algebra for the existing Cycle Arithmetic growth proof.
The P/Q definitions and original Padé mathematics retain their source277
and PadeAdjacentSwitch authors' credit. The place-three author's earlier
two-by-two selector motivates the final elementary linear-algebra step.

The proof here establishes four contiguous identities directly from Pascal
and weighted binomial identities, then a diagonal determinant recurrence.
It handles every q and every integer z != 0, including the negative point -8
where the place-three sign shortcut is unavailable. No Padé contact,
remainder estimate, prime estimate, finite cover or Growth premise is used.
The master-equation numerical regression is a synthetic cofactor example,
not a Collatz cycle. This file does not prove Growth or a new cycle bound.
-/

namespace CollatzConjecture.PadeTwoNonvanishing
open Finset PadeAdjacentSwitch
set_option maxHeartbeats 4000000

private def pc (N p q j : ℕ) : ℤ :=
  (-1)^j * ((p+q-j).choose q : ℤ) * ((N+q).choose j : ℤ)
private def qc (N p q j : ℕ) : ℤ :=
  ((p+q-j).choose p : ℤ) * ((N-p-1+j).choose j : ℤ)

private theorem choose_step (n k : ℕ) :
    ((k+1 : ℕ) : ℤ) * ((n+1).choose (k+1) : ℤ) =
      ((n+1 : ℕ) : ℤ) * (n.choose k : ℤ) := by
  exact_mod_cast (by nlinarith [Nat.add_one_mul_choose_eq n k] :
    (k+1)*(n+1).choose (k+1) = (n+1)*n.choose k)

private theorem choose_right (n k : ℕ) :
    ((k+1 : ℕ) : ℤ) * (n.choose (k+1) : ℤ) =
      ((n-k : ℕ) : ℤ) * (n.choose k : ℤ) := by
  exact_mod_cast (by nlinarith [Nat.choose_succ_right_eq n k] :
    (k+1)*n.choose (k+1) = (n-k)*n.choose k)

private theorem choose_left (n k : ℕ) :
    ((n+1-k : ℕ) : ℤ) * ((n+1).choose k : ℤ) =
      ((n+1 : ℕ) : ℤ) * (n.choose k : ℤ) := by
  exact_mod_cast (by nlinarith [Nat.choose_mul_succ_eq n k] :
    (n+1-k)*(n+1).choose k = (n+1)*n.choose k)

private theorem eval_step_full (f g h : ℕ → ℤ) (n : ℕ) (A B C z : ℤ)
    (hzero : A*f 0 = C*g 0)
    (hstep : ∀ k < n, A*f (k+1) = C*g (k+1)+B*h k) :
    A*(∑ j ∈ range (n+1), f j*z^j) =
      C*(∑ j ∈ range (n+1), g j*z^j) +
        B*z*(∑ j ∈ range n, h j*z^j) := by
  rw [sum_range_succ', sum_range_succ']
  simp only [pow_zero,mul_one]
  rw [mul_add,mul_add,hzero]
  have hs : A*(∑ k ∈ range n, f (k+1)*z^(k+1)) =
      C*(∑ k ∈ range n, g (k+1)*z^(k+1))+
        B*z*(∑ k ∈ range n, h k*z^k) := by
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hh := hstep k (mem_range.mp hk)
    rw [pow_succ]
    linear_combination z^k*z*hh
  rw [hs]
  ring

private theorem eval_step_padded (f g h : ℕ → ℤ) (n : ℕ) (A B C z : ℤ)
    (hzero : A*f 0 = C*g 0)
    (hstep : ∀ k < n, A*f (k+1) = C*g (k+1)+B*h k)
    (hlast : g n = 0) :
    A*(∑ j ∈ range (n+1), f j*z^j) =
      C*(∑ j ∈ range n, g j*z^j) +
        B*z*(∑ j ∈ range n, h j*z^j) := by
  have hh := eval_step_full f g h n A B C z hzero hstep
  simpa only [sum_range_succ,hlast,zero_mul,add_zero] using hh

private theorem p_raise_coeff {N p q k : ℕ} (hk : k ≤ p) :
    ((p+1 : ℕ) : ℤ) *
      ((p+q+1-k).choose (q+1) : ℤ) * ((N+q+1).choose (k+1) : ℤ) =
    ((p+q+2 : ℕ) : ℤ) *
      ((p+q-k).choose (q+1) : ℤ) * ((N+q+1).choose (k+1) : ℤ) +
    ((N+q+1 : ℕ) : ℤ) *
      ((p+q-k).choose q : ℤ) * ((N+q).choose k : ℤ) := by
  have hp : p+q+1-k=(p+q-k)+1 := by omega
  rw [hp,Nat.choose_succ_succ]
  push_cast
  have h₁ := choose_right (p+q-k) q
  have h₂ := choose_step (N+q) k
  have hd : p+q-k-q=p-k := by omega
  rw [hd] at h₁
  rw [Nat.cast_sub hk] at h₁
  push_cast at h₁ h₂ ⊢
  linear_combination
    -((N+q+1).choose (k+1) : ℤ)*h₁ +
      ((p+q-k).choose q : ℤ)*h₂

private theorem p_raise_q_coeff {N p q k : ℕ} (hk : k ≤ p) (hN : p+1 ≤ N) :
    ((q+1 : ℕ) : ℤ) *
      ((p+q+1-k).choose (q+1) : ℤ) * ((N+q+1).choose (k+1) : ℤ) =
    ((p+q+2 : ℕ) : ℤ) *
      ((p+q-k).choose q : ℤ) * ((N+q).choose (k+1) : ℤ) -
    ((N-p-1 : ℕ) : ℤ) *
      ((p+q-k).choose q : ℤ) * ((N+q).choose k : ℤ) := by
  have ht : p+q+1-k=(p+q-k)+1 := by omega
  rw [ht,Nat.choose_succ_succ (N+q) k]
  push_cast
  have h₁ := choose_step (p+q-k) q
  have h₂ := choose_right (N+q) k
  push_cast at h₁
  rw [Nat.cast_sub (by omega : k ≤ p+q)] at h₁
  rw [Nat.cast_sub (by omega : k ≤ N+q)] at h₂
  rw [show N-p-1=N-(p+1) by omega,Nat.cast_sub hN]
  push_cast at h₁ h₂ ⊢
  linear_combination
    (((N+q).choose k : ℤ)+((N+q).choose (k+1) : ℤ))*h₁ -
      ((p+q-k).choose q : ℤ)*h₂

private theorem q_raise_p_coeff {N p q k : ℕ} (hk : k ≤ q) (hN : p+1 < N) :
    ((p+1 : ℕ) : ℤ) *
      ((p+q+1-k).choose (p+1) : ℤ) * ((N-p-1+k).choose (k+1) : ℤ) =
    ((p+q+2 : ℕ) : ℤ) *
      ((p+q-k).choose p : ℤ) * ((N-p+k).choose (k+1) : ℤ) -
    ((N+q+1 : ℕ) : ℤ) *
      ((p+q-k).choose p : ℤ) * ((N-p-1+k).choose k : ℤ) := by
  have ht : p+q+1-k=(p+q-k)+1 := by omega
  have ha : N-p+k=(N-p-1+k)+1 := by omega
  rw [ht,ha,Nat.choose_succ_succ (N-p-1+k) k]
  push_cast
  have h₁ := choose_step (p+q-k) p
  have h₂ := choose_right (N-p-1+k) k
  have hd : N-p-1+k-k=N-p-1 := by omega
  rw [hd] at h₂
  push_cast at h₁
  rw [Nat.cast_sub (by omega : k ≤ p+q)] at h₁
  have hn : ((N-p-1 : ℕ) : ℤ)=(N:ℤ)-p-1 := by
    rw [show N-p-1=N-(p+1) by omega,Nat.cast_sub (by omega : p+1≤N)]
    push_cast
    ring
  rw [hn] at h₂
  push_cast at h₁ h₂ ⊢
  linear_combination
    ((N-p-1+k).choose (k+1) : ℤ)*h₁ -
      ((p+q-k).choose p : ℤ)*h₂

private theorem q_raise_q_coeff {N p q k : ℕ} (hk : k ≤ q) (hN : p+1 < N) :
    ((q+1 : ℕ) : ℤ) *
      ((p+q+1-k).choose (p+1) : ℤ) * ((N-p-1+k).choose (k+1) : ℤ) =
    ((p+q+2 : ℕ) : ℤ) *
      ((p+q-k).choose (p+1) : ℤ) * ((N-p-1+k).choose (k+1) : ℤ) +
    ((N-p-1 : ℕ) : ℤ) *
      ((p+q-k).choose p : ℤ) * ((N-p-1+k).choose k : ℤ) := by
  have ht : p+q+1-k=(p+q-k)+1 := by omega
  rw [ht,Nat.choose_succ_succ]
  push_cast
  have h₁ := choose_right (p+q-k) p
  have h₂ := choose_right (N-p-1+k) k
  have hd₁ : p+q-k-p=q-k := by omega
  have hd₂ : N-p-1+k-k=N-p-1 := by omega
  rw [hd₁,Nat.cast_sub hk] at h₁
  rw [hd₂] at h₂
  push_cast at h₁ h₂ ⊢
  linear_combination
    -((N-p-1+k).choose (k+1) : ℤ)*h₁ +
      ((p+q-k).choose p : ℤ)*h₂

theorem numerator_raise_p (N p q : ℕ) (z : ℤ) :
    ((p+1 : ℕ) : ℤ)*numerator N (p+1) (q+1) z =
      ((p+q+2 : ℕ) : ℤ)*numerator N p (q+1) z -
        ((N+q+1 : ℕ) : ℤ)*z*numerator N p q z := by
  have hzero : ((p+1 : ℕ) : ℤ)*pc N (p+1) (q+1) 0 =
      ((p+q+2 : ℕ) : ℤ)*pc N p (q+1) 0 := by
    have h := choose_left (p+q+1) (q+1)
    have he : p+q+1+1-(q+1)=p+1 := by omega
    rw [he] at h
    simpa [pc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have hstep : ∀ k < p+1, ((p+1 : ℕ) : ℤ)*pc N (p+1) (q+1) (k+1) =
      ((p+q+2 : ℕ) : ℤ)*pc N p (q+1) (k+1) +
        (-((N+q+1 : ℕ) : ℤ))*pc N p q k := by
    intro k hk
    have hc := p_raise_coeff (N:=N) (q:=q) (by omega : k≤p)
    have hl : p+1+(q+1)-(k+1)=p+q+1-k := by omega
    have hr : p+(q+1)-(k+1)=p+q-k := by omega
    dsimp [pc]
    rw [hl,hr,show N+(q+1)=N+q+1 by omega]
    simp only [pow_succ]
    push_cast at hc
    linear_combination (-1:ℤ)^k*(-1)*hc
  have hlast : pc N p (q+1) (p+1) = 0 := by
    simp only [pc,show p+(q+1)-(p+1)=q by omega,
      Nat.choose_eq_zero_of_lt (by omega : q<q+1),Int.natCast_zero,mul_zero,zero_mul]
  have h := eval_step_padded (pc N (p+1) (q+1)) (pc N p (q+1))
    (pc N p q) (p+1) ((p+1 : ℕ) : ℤ) (-((N+q+1 : ℕ) : ℤ))
      ((p+q+2 : ℕ) : ℤ) z hzero hstep hlast
  simpa only [pc,numerator,sub_eq_add_neg,neg_mul,mul_neg] using h

theorem numerator_raise_q {N p : ℕ} (hp : p+1<N) (q : ℕ) (z : ℤ) :
    ((q+1 : ℕ) : ℤ)*numerator N (p+1) (q+1) z =
      ((p+q+2 : ℕ) : ℤ)*numerator N (p+1) q z +
        ((N-p-1 : ℕ) : ℤ)*z*numerator N p q z := by
  have hzero : ((q+1 : ℕ) : ℤ)*pc N (p+1) (q+1) 0 =
      ((p+q+2 : ℕ) : ℤ)*pc N (p+1) q 0 := by
    have h := choose_step (p+q+1) q
    simpa [pc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have hstep : ∀ k < p+1, ((q+1 : ℕ) : ℤ)*pc N (p+1) (q+1) (k+1) =
      ((p+q+2 : ℕ) : ℤ)*pc N (p+1) q (k+1) +
        ((N-p-1 : ℕ) : ℤ)*pc N p q k := by
    intro k hk
    have hc := p_raise_q_coeff (N:=N) (q:=q) (by omega : k≤p) (by omega : p+1≤N)
    have hl : p+1+(q+1)-(k+1)=p+q+1-k := by omega
    have hr : p+1+q-(k+1)=p+q-k := by omega
    dsimp [pc]
    rw [hl,hr,show N+(q+1)=N+q+1 by omega]
    simp only [pow_succ]
    push_cast at hc
    linear_combination (-1:ℤ)^k*(-1)*hc
  have h := eval_step_full (pc N (p+1) (q+1)) (pc N (p+1) q)
    (pc N p q) (p+1) ((q+1 : ℕ) : ℤ) ((N-p-1 : ℕ) : ℤ)
      ((p+q+2 : ℕ) : ℤ) z hzero hstep
  simpa only [pc,numerator] using h

theorem denominator_raise_p {N p : ℕ} (hp : p+1<N) (q : ℕ) (z : ℤ) :
    ((p+1 : ℕ) : ℤ)*denominator N (p+1) (q+1) z =
      ((p+q+2 : ℕ) : ℤ)*denominator N p (q+1) z -
        ((N+q+1 : ℕ) : ℤ)*z*denominator N p q z := by
  have hzero : ((p+1 : ℕ) : ℤ)*qc N (p+1) (q+1) 0 =
      ((p+q+2 : ℕ) : ℤ)*qc N p (q+1) 0 := by
    have h := choose_step (p+q+1) p
    simpa [qc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have hstep : ∀ k < q+1, ((p+1 : ℕ) : ℤ)*qc N (p+1) (q+1) (k+1) =
      ((p+q+2 : ℕ) : ℤ)*qc N p (q+1) (k+1) +
        (-((N+q+1 : ℕ) : ℤ))*qc N p q k := by
    intro k hk
    have hc := q_raise_p_coeff (N:=N) (p:=p) (by omega : k≤q) hp
    have hl : p+1+(q+1)-(k+1)=p+q+1-k := by omega
    have hr : p+(q+1)-(k+1)=p+q-k := by omega
    have hn : N-(p+1)-1+(k+1)=N-p-1+k := by omega
    have hn' : N-p-1+(k+1)=N-p+k := by omega
    dsimp [qc]
    rw [hl,hr,hn,hn']
    push_cast at hc
    simpa only [sub_eq_add_neg,neg_mul,mul_assoc] using hc
  have h' := eval_step_full (qc N (p+1) (q+1)) (qc N p (q+1))
    (qc N p q) (q+1) ((p+1 : ℕ) : ℤ) (-((N+q+1 : ℕ) : ℤ))
      ((p+q+2 : ℕ) : ℤ) z hzero hstep
  simpa only [qc,denominator,sub_eq_add_neg,neg_mul,mul_neg] using h'

theorem denominator_raise_q {N p : ℕ} (hp : p+1<N) (q : ℕ) (z : ℤ) :
    ((q+1 : ℕ) : ℤ)*denominator N (p+1) (q+1) z =
      ((p+q+2 : ℕ) : ℤ)*denominator N (p+1) q z +
        ((N-p-1 : ℕ) : ℤ)*z*denominator N p q z := by
  have hzero : ((q+1 : ℕ) : ℤ)*qc N (p+1) (q+1) 0 =
      ((p+q+2 : ℕ) : ℤ)*qc N (p+1) q 0 := by
    have h := choose_left (p+q+1) (p+1)
    have he : p+q+1+1-(p+1)=q+1 := by omega
    rw [he] at h
    simpa [qc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have hstep : ∀ k < q+1, ((q+1 : ℕ) : ℤ)*qc N (p+1) (q+1) (k+1) =
      ((p+q+2 : ℕ) : ℤ)*qc N (p+1) q (k+1) +
        ((N-p-1 : ℕ) : ℤ)*qc N p q k := by
    intro k hk
    have hc := q_raise_q_coeff (N:=N) (p:=p) (by omega : k≤q) hp
    have hl : p+1+(q+1)-(k+1)=p+q+1-k := by omega
    have hr : p+1+q-(k+1)=p+q-k := by omega
    have hn : N-(p+1)-1+(k+1)=N-p-1+k := by omega
    dsimp [qc]
    rw [hl,hr,hn]
    push_cast at hc
    simpa only [mul_assoc] using hc
  have hlast : qc N (p+1) q (q+1) = 0 := by
    simp only [qc,show p+1+q-(q+1)=p by omega,
      Nat.choose_eq_zero_of_lt (by omega : p<p+1),Int.natCast_zero,zero_mul]
  have h := eval_step_padded (qc N (p+1) (q+1)) (qc N (p+1) q)
    (qc N p q) (q+1) ((q+1 : ℕ) : ℤ) ((N-p-1 : ℕ) : ℤ)
      ((p+q+2 : ℕ) : ℤ) z hzero hstep hlast
  simpa only [qc,denominator] using h

def determinant (N p q : ℕ) (z : ℤ) : ℤ :=
  numerator N p q z * denominator N (p+1) q z -
    numerator N (p+1) q z * denominator N p q z

theorem determinant_step {N p : ℕ} (hp : p+2<N) (q : ℕ) (z : ℤ) :
    ((p+2 : ℕ) : ℤ)*((q+1 : ℕ) : ℤ)*determinant N (p+1) (q+1) z =
      -((N+q+1 : ℕ) : ℤ)*((N-p-1 : ℕ) : ℤ)*z^2*determinant N p q z := by
  have hP₁ := numerator_raise_p N (p+1) q z
  have hQ₁ := denominator_raise_p (show (p+1)+1<N by omega) q z
  have hP₂ := numerator_raise_q (show p+1<N by omega) q z
  have hQ₂ := denominator_raise_q (show p+1<N by omega) q z
  unfold determinant
  push_cast at hP₁ hQ₁ hP₂ hQ₂ ⊢
  linear_combination
    ((q:ℤ)+1)*numerator N (p+1) (q+1) z*hQ₁ -
      ((q:ℤ)+1)*denominator N (p+1) (q+1) z*hP₁ +
      ((N:ℤ)+q+1)*z*numerator N (p+1) q z*hQ₂ -
      ((N:ℤ)+q+1)*z*denominator N (p+1) q z*hP₂

theorem numerator_zero_p (N q : ℕ) (z : ℤ) : numerator N 0 q z = 1 := by
  simp [numerator]

theorem denominator_zero_q (N p : ℕ) (z : ℤ) : denominator N p 0 z = 1 := by
  simp [denominator]

theorem determinant_zero_q (N p : ℕ) (z : ℤ) :
    determinant N p 0 z = (-1:ℤ)^p*(N.choose (p+1):ℤ)*z^(p+1) := by
  unfold determinant
  rw [denominator_zero_q,denominator_zero_q]
  simp only [mul_one,numerator,Nat.add_zero,Nat.choose_zero_right,Int.natCast_one,mul_one]
  rw [sum_range_succ (fun j : ℕ => (-1:ℤ)^j*(N.choose j:ℤ)*z^j) (p+1)]
  rw [pow_succ (-1:ℤ) p]
  ring

private theorem denominator_zero_p_step {N : ℕ} (hN : 0<N) (q : ℕ) (z : ℤ) :
    denominator N 0 (q+1) z = denominator N 0 q z +
      ((N+q).choose (q+1):ℤ)*z^(q+1) := by
  unfold denominator
  simp only [Nat.zero_add,Nat.sub_zero,Nat.choose_zero_right,Int.natCast_one,one_mul]
  rw [sum_range_succ]
  congr 2
  congr 2
  omega

theorem determinant_zero_p {N : ℕ} (hN : 1<N) (q : ℕ) (z : ℤ) :
    determinant N 0 (q+1) z =
      ((N+q+1 : ℕ):ℤ)*((N+q).choose (q+1):ℤ)*z^(q+2) := by
  have hP := numerator_raise_p N 0 q z
  have hQ := denominator_raise_p (show 0+1<N by omega) q z
  have htail := denominator_zero_p_step (by omega : 0<N) q z
  simp only [numerator_zero_p] at hP
  unfold determinant
  rw [numerator_zero_p]
  push_cast at hP hQ ⊢
  linear_combination hQ - denominator N 0 (q+1) z*hP +
    ((N:ℤ)+q+1)*z*htail

theorem determinant_ne_zero {N p : ℕ} (hp : p+1<N) (q : ℕ)
    {z : ℤ} (hz : z≠0) : determinant N p q z ≠ 0 := by
  induction q generalizing p with
  | zero =>
      rw [determinant_zero_q]
      have hc : (N.choose (p+1):ℤ)≠0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : p+1≤N)))
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc) (pow_ne_zero _ hz)
  | succ q ih =>
      cases p with
      | zero =>
          rw [determinant_zero_p (by omega : 1<N)]
          have hc : ((N+q).choose (q+1):ℤ)≠0 := by
            exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : q+1≤N+q)))
          have hn : ((N+q+1:ℕ):ℤ)≠0 := by exact_mod_cast (by omega : N+q+1≠0)
          exact mul_ne_zero (mul_ne_zero hn hc) (pow_ne_zero _ hz)
      | succ p =>
          have hold : determinant N p q z≠0 := ih (by omega)
          have hs := determinant_step (show p+2<N by omega) q z
          have hT : ((N+q+1:ℕ):ℤ)≠0 := by exact_mod_cast (by omega : N+q+1≠0)
          have hU : ((N-p-1:ℕ):ℤ)≠0 := by exact_mod_cast (by omega : N-p-1≠0)
          have hn : -((N+q+1:ℕ):ℤ)*((N-p-1:ℕ):ℤ)*z^2*determinant N p q z≠0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hT) hU)
              (pow_ne_zero _ hz)) hold
          intro hzero
          rw [hzero,mul_zero] at hs
          exact hn hs.symm

def linearForm (N p q : ℕ) (z x y : ℤ) : ℤ :=
  x*numerator N p q z+y*denominator N p q z

theorem adjacent_form_nonvanishing {N p : ℕ} (hp : p+1<N) (q : ℕ)
    {z x y : ℤ} (hz : z≠0) (hxy : x≠0 ∨ y≠0) :
    linearForm N p q z x y≠0 ∨ linearForm N (p+1) q z x y≠0 := by
  have hd := determinant_ne_zero hp q hz
  by_contra! h
  unfold linearForm at h
  have hx : x*determinant N p q z=0 := by
    unfold determinant
    linear_combination denominator N (p+1) q z*h.1-denominator N p q z*h.2
  have hy : y*determinant N p q z=0 := by
    unfold determinant
    linear_combination numerator N p q z*h.2-numerator N (p+1) q z*h.1
  have hx0 : x=0 := (mul_eq_zero.mp hx).resolve_right hd
  have hy0 : y=0 := (mul_eq_zero.mp hy).resolve_right hd
  exact hxy.elim (fun h => h hx0) (fun h => h hy0)

theorem place2_form_nonvanishing {N p : ℕ} (hp : p+1<N) (q M : ℕ)
    {a : ℤ} (ha : a≠0) (c : ℤ) :
    linearForm N p q (-8) (a*3^(M-2*N)) c≠0 ∨
      linearForm N (p+1) q (-8) (a*3^(M-2*N)) c≠0 := by
  apply adjacent_form_nonvanishing hp q (by norm_num : (-8:ℤ)≠0)
  exact Or.inl (mul_ne_zero ha (pow_ne_zero _ (by norm_num)))

theorem first_place2_zero_adjacent_nonzero :
    (7:ℤ)*3^6+17=5*2^10 ∧
    linearForm 3 1 1 (-8) 7 17=0 ∧ linearForm 3 2 1 (-8) 7 17=3072 := by
  decide

-- The degree guard is essential; no unrestricted determinant claim is made.
example : determinant 1 1 0 (-8)=0 := by decide

-- The selector still works in the imported valid denominator-cancellation case.
example : denominator 17 15 1 (-8)=0 ∧ determinant 17 15 1 (-8)≠0 := by
  exact ⟨PadeAdjacentSwitch.negative_denominator_cancellation.1,
    determinant_ne_zero (by decide) 1 (by norm_num)⟩

#print axioms determinant_ne_zero
#print axioms adjacent_form_nonvanishing
#print axioms place2_form_nonvanishing
#print axioms first_place2_zero_adjacent_nonzero
end CollatzConjecture.PadeTwoNonvanishing


/- Authorized source component: PadeRemainder.lean -/


/-!
# Exact Padé contact and remainder congruence

Uniform finite binomial algebra from paper277 section1, supplying the
previously explicit remainder hypothesis in the existing Cycle Arithmetic
cofactor estimates. This is a formal proof of a known identity, not a new
Collatz growth bound. It works for every p<N, every q, and every integer z.

The imported Shift identity belongs to its existing author and is unchanged.
The finite choose-product/dual-Vandermonde and scalar conversions were
checked independently by the same-task collaborators; all implementation
credits and exact component hashes are recorded in the accompanying note.
-/


/-! Component: alternating_convolution.lean -/

/-!
Finite generalized-binomial convolution for the actual Padé remainder order.
The choose-product swap proof is the separately checked contribution of
the dependency-review worker (ChooseSwap.lean), preserved unchanged.
-/
namespace CollatzConjecture.PadeRemainder
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem choose_product_swap (r : ℤ) (j s : ℕ) :
    Ring.choose r j * Ring.choose (r - j) s =
      Ring.choose r s * Ring.choose (r - s) j := by
  have hj := Ring.choose_smul_choose r (n := j+s) (k := j) (by omega : j ≤ j+s)
  have hs := Ring.choose_smul_choose r (n := j+s) (k := s) (by omega : s ≤ j+s)
  rw [show j+s-j=s by omega] at hj
  rw [show j+s-s=j by omega] at hs
  have heq : (j+s).choose j = (j+s).choose s := Nat.choose_symm_add
  rw [heq] at hj
  exact hj.symm.trans hs

theorem choose_add_range (a b : ℤ) (n : ℕ) :
    Ring.choose (a+b) n =
      ∑ j ∈ range (n+1), Ring.choose a j * Ring.choose b (n-j) := by
  rw [Ring.add_choose_eq n (Commute.all a b)]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.choose a i * Ring.choose b j) n

theorem choose_convolution (a b : ℤ) (n : ℕ) :
    (∑ j ∈ range (n+1), Ring.choose a (n-j) * Ring.choose b j) =
      Ring.choose (a+b) n := by
  rw [add_comm a b, choose_add_range]
  apply sum_congr rfl
  intro j hj
  ring

theorem dual_vandermonde (N r T : ℤ) (p k : ℕ) :
    (∑ j ∈ range (k+1), Ring.choose N (k-j) * Ring.choose r j *
      Ring.choose (T+r-j) p) =
    ∑ a ∈ range (p+1), Ring.choose T a * Ring.choose r (p-a) *
      Ring.choose (N+r-(p-a : ℕ)) k := by
  calc
    _ = ∑ j ∈ range (k+1), ∑ a ∈ range (p+1),
        Ring.choose T a * (Ring.choose N (k-j) *
          (Ring.choose r j * Ring.choose (r-j) (p-a))) := by
      apply sum_congr rfl
      intro j hj
      rw [show T+r-j = T+(r-j) by ring, choose_add_range, mul_sum]
      apply sum_congr rfl
      intro a ha
      ring
    _ = ∑ a ∈ range (p+1), ∑ j ∈ range (k+1),
        (Ring.choose T a * Ring.choose r (p-a)) *
          (Ring.choose N (k-j) * Ring.choose (r-(p-a : ℕ)) j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro j hj
      rw [choose_product_swap]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      rw [← mul_sum, choose_convolution]
      congr 2
      ring

theorem dual_vandermonde_at_degree (N r T : ℤ) (p k : ℕ)
    (hNr : N+r = (p : ℤ)) :
    (∑ j ∈ range (k+1), Ring.choose N (k-j) * Ring.choose r j *
      Ring.choose (T+r-j) p) =
    ∑ a ∈ range (p+1), Ring.choose T a * Ring.choose r (p-a) *
      Ring.choose (a : ℤ) k := by
  rw [dual_vandermonde]
  apply sum_congr rfl
  intro a ha
  have hap : a ≤ p := by have := mem_range.mp ha; omega
  rw [hNr, Nat.cast_sub hap]
  congr 2
  ring

theorem dual_vandermonde_above (N r T : ℤ) (p k : ℕ)
    (hNr : N+r = (p : ℤ)) (hpk : p < k) :
    (∑ j ∈ range (k+1), Ring.choose N (k-j) * Ring.choose r j *
      Ring.choose (T+r-j) p) = 0 := by
  rw [dual_vandermonde_at_degree N r T p k hNr]
  apply sum_eq_zero
  intro a ha
  have hak : a < k := by have := mem_range.mp ha; omega
  rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hak]
  simp

#print axioms choose_add_range
#print axioms dual_vandermonde
#print axioms dual_vandermonde_at_degree
#print axioms dual_vandermonde_above
end CollatzConjecture.PadeRemainder

/-! Component: ScalarCoefficients.lean -/

/-! Scalar generalized-binomial conversions for Padé remainder contact.
The negative-natural choose calculation uses the same Mathlib identity as
the already checked private helper in PadeShiftIdentity; no new formula is
claimed. All values here are the exact integer coefficients.
-/
namespace CollatzConjecture.PadeRemainder
set_option maxHeartbeats 2000000

theorem choose_negative_successor (q k : ℕ) :
    Ring.choose (-((q+1 : ℕ) : ℤ)) k =
      (-1 : ℤ)^k * ((q+k).choose k : ℤ) := by
  rw [Ring.choose_neg]
  have ht : ((q+1 : ℕ) : ℤ)+(k : ℤ)-1 = ((q+k : ℕ) : ℤ) := by
    push_cast
    ring
  rw [ht, Ring.choose_natCast]
  simp only [Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul]
  norm_cast

theorem choose_negative_factor {N p : ℕ} (hp : p < N) (j : ℕ) :
    (-1 : ℤ)^j * Ring.choose ((p : ℤ)-N) j =
      ((N-p-1+j).choose j : ℤ) := by
  have heq : (p : ℤ)-N = -((N-p-1+1 : ℕ) : ℤ) := by omega
  rw [heq, choose_negative_successor, ← mul_assoc, ← mul_pow]
  norm_num

def extCoeff (N p q j : ℕ) : ℤ :=
  (-1 : ℤ)^j * Ring.choose ((p : ℤ)-N) j *
    Ring.choose (((p+q : ℕ) : ℤ)-j) p

theorem extCoeff_of_le_q {N p q j : ℕ} (hp : p < N) (hj : j ≤ q) :
    extCoeff N p q j =
      ((p+q-j).choose p : ℤ)*((N-p-1+j).choose j : ℤ) := by
  rw [extCoeff, choose_negative_factor hp]
  have heq : ((p+q : ℕ) : ℤ)-j = ((p+q-j : ℕ) : ℤ) := by omega
  rw [heq, Ring.choose_natCast]
  ring

theorem extCoeff_eq_zero {N p q j : ℕ} (hqj : q < j) (hj : j ≤ p+q) :
    extCoeff N p q j = 0 := by
  have heq : ((p+q : ℕ) : ℤ)-j = ((p+q-j : ℕ) : ℤ) := by omega
  rw [extCoeff, heq, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (show p+q-j < p by omega)]
  simp

theorem extCoeff_at_order {N p q : ℕ} (hp : p < N) :
    extCoeff N p q (p+q+1) =
      (-1 : ℤ)^p * ((N+q).choose (p+q+1) : ℤ) := by
  rw [extCoeff, choose_negative_factor hp]
  have heq : ((p+q : ℕ) : ℤ)-(p+q+1 : ℕ) = -1 := by push_cast; ring
  have hminus : Ring.choose (-1 : ℤ) p = (-1 : ℤ)^p := by
    simpa using choose_negative_successor 0 p
  have hn : N-p-1+(p+q+1) = N+q := by omega
  rw [heq, hminus, hn]
  ring

theorem choose_negative_shift {N p a : ℕ} (hp : p < N) (ha : a ≤ p) :
    Ring.choose ((p : ℤ)-N) (p-a) =
      (-1 : ℤ)^(p-a) * ((N-1-a).choose (p-a) : ℤ) := by
  have heq : (p : ℤ)-N = -((N-p-1+1 : ℕ) : ℤ) := by omega
  have hn : N-p-1+(p-a) = N-1-a := by omega
  rw [heq, choose_negative_successor, hn]

#print axioms choose_negative_factor
#print axioms extCoeff_of_le_q
#print axioms extCoeff_eq_zero
#print axioms extCoeff_at_order
#print axioms choose_negative_shift
end CollatzConjecture.PadeRemainder

/-! Component: PolynomialGlue.lean -/

noncomputable section
namespace CollatzConjecture.PadeRemainder
open Polynomial Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def truncPoly (d : ℕ) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ j ∈ range (d+1), C (f j) * X^j

theorem coeff_truncPoly (d : ℕ) (f : ℕ → ℤ) (k : ℕ) (hk : k ≤ d) :
    (truncPoly d f).coeff k = f k := by
  unfold truncPoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hn
    exact False.elim (hn (mem_range.mpr (by omega)))

theorem coeff_truncPoly_above (d : ℕ) (f : ℕ → ℤ) (k : ℕ) (hk : d < k) :
    (truncPoly d f).coeff k = 0 := by
  unfold truncPoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  apply sum_eq_zero
  intro j hj
  have h : k ≠ j := by have := mem_range.mp hj; omega
  simp [h]

def numeratorPolynomial (N p q : ℕ) : ℤ[X] :=
  truncPoly p (fun j => (-1)^j * ((p+q-j).choose q : ℤ) * ((N+q).choose j : ℤ))

def denominatorPolynomial (N p q : ℕ) : ℤ[X] :=
  truncPoly q (fun j => ((p+q-j).choose p : ℤ) * ((N-p-1+j).choose j : ℤ))

theorem eval_numeratorPolynomial (N p q : ℕ) (z : ℤ) :
    (numeratorPolynomial N p q).eval z = PadeAdjacentSwitch.numerator N p q z := by
  unfold numeratorPolynomial truncPoly PadeAdjacentSwitch.numerator
  rw [eval_finsetSum]
  simp

theorem eval_denominatorPolynomial (N p q : ℕ) (z : ℤ) :
    (denominatorPolynomial N p q).eval z = PadeAdjacentSwitch.denominator N p q z := by
  unfold denominatorPolynomial truncPoly PadeAdjacentSwitch.denominator
  rw [eval_finsetSum]
  simp

theorem numeratorPolynomial_eq_shift {N p : ℕ} (hp : p < N) (q : ℕ) :
    numeratorPolynomial N p q =
      (PadeShiftIdentity.rightPolynomial N p q).comp (1-X) := by
  have h := congrArg (fun f : ℤ[X] => f.comp (1-X))
    (PadeShiftIdentity.polynomial_shift hp q)
  have hl : (PadeShiftIdentity.leftPolynomial N p q).comp (1-X) =
      numeratorPolynomial N p q := by
    simp only [PadeShiftIdentity.leftPolynomial, Polynomial.sum_comp, mul_comp, C_comp,
      pow_comp, sub_comp, one_comp, X_comp]
    have hs : (1-(1-X) : ℤ[X]) = X := by ring
    simp only [hs]
    rfl
  exact hl.symm.trans h

theorem coeff_one_sub_mul_trunc (N d k : ℕ) (f : ℕ → ℤ) (hk : k ≤ d) :
    (((1-X)^N : ℤ[X]) * truncPoly d f).coeff k =
      ∑ j ∈ range (k+1),
        ((N.choose (k-j) : ℤ) * (-1)^(k-j)) * f j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by have := mem_range.mp hj; omega
  simp only [Nat.succ_sub_one, Nat.sub_sub_self hjk]
  rw [PadeShiftIdentity.coeff_one_sub_X_pow, coeff_truncPoly d f j (by omega)]

end CollatzConjecture.PadeRemainder

/-! Component: ExtendedProduct.lean -/

noncomputable section
namespace CollatzConjecture.PadeRemainder
open Polynomial Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem coeff_extended_product (N p q d k : ℕ) (hp : p < N) (hk : k ≤ d) :
    (((1-X)^N : ℤ[X]) * truncPoly d (extCoeff N p q)).coeff k =
      (numeratorPolynomial N p q).coeff k := by
  rw [coeff_one_sub_mul_trunc N d k (extCoeff N p q) hk,
    numeratorPolynomial_eq_shift hp q]
  have hv := dual_vandermonde_at_degree (N : ℤ) ((p : ℤ)-N)
    ((N+q : ℕ) : ℤ) p k (by omega)
  calc
    _ = (-1 : ℤ)^k *
        (∑ j ∈ range (k+1), Ring.choose (N : ℤ) (k-j) *
          Ring.choose ((p : ℤ)-N) j *
            Ring.choose (((N+q : ℕ) : ℤ)+((p : ℤ)-N)-j) p) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hjk : j ≤ k := by have := mem_range.mp hj; omega
      have hs : (-1 : ℤ)^(k-j)*(-1)^j = (-1)^k := by
        rw [← pow_add, Nat.sub_add_cancel hjk]
      have ht : ((N+q : ℕ) : ℤ)+((p : ℤ)-N)-j =
          ((p+q : ℕ) : ℤ)-j := by push_cast; ring
      rw [ht, Ring.choose_natCast, extCoeff]
      calc
        _ = ((N.choose (k-j) : ℤ)*
            ((-1 : ℤ)^(k-j)*(-1)^j)) *
              Ring.choose ((p : ℤ)-N) j * Ring.choose (((p+q : ℕ) : ℤ)-j) p := by ring
        _ = _ := by rw [hs]; ring
    _ = (-1 : ℤ)^k *
        (∑ a ∈ range (p+1), Ring.choose ((N+q : ℕ) : ℤ) a *
          Ring.choose ((p : ℤ)-N) (p-a) * Ring.choose (a : ℤ) k) := by rw [hv]
    _ = _ := by
      simp only [PadeShiftIdentity.rightPolynomial, Polynomial.sum_comp,
        mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul,
        PadeShiftIdentity.coeff_one_sub_X_pow]
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      have hap : a ≤ p := by have := mem_range.mp ha; omega
      rw [choose_negative_shift hp hap, Ring.choose_natCast, Ring.choose_natCast]
      ring

#print axioms coeff_extended_product
end CollatzConjecture.PadeRemainder

/-! Component: ContactAssembly.lean -/

noncomputable section
namespace CollatzConjecture.PadeRemainder
open Polynomial Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def extendedPolynomial (N p q : ℕ) : ℤ[X] :=
  truncPoly (p+q+1) (extCoeff N p q)

def errorPolynomial (N p q : ℕ) : ℤ[X] :=
  (1-X)^N * denominatorPolynomial N p q - numeratorPolynomial N p q

theorem extendedPolynomial_eq {N p : ℕ} (hp : p < N) (q : ℕ) :
    extendedPolynomial N p q = denominatorPolynomial N p q +
      C ((-1 : ℤ)^p * ((N+q).choose (p+q+1) : ℤ)) * X^(p+q+1) := by
  ext k
  rw [coeff_add, coeff_C_mul_X_pow]
  unfold extendedPolynomial
  by_cases he : k = p+q+1
  · subst k
    rw [ite_eq_left rfl]
    rw [coeff_truncPoly _ _ _ (le_refl _), extCoeff_at_order hp,
      denominatorPolynomial, coeff_truncPoly_above _ _ _ (by omega)]
    ring
  · rw [ite_eq_right he, add_zero]
    by_cases hk : k ≤ p+q+1
    · rw [coeff_truncPoly _ _ _ hk]
      by_cases hq : k ≤ q
      · rw [denominatorPolynomial, coeff_truncPoly _ _ _ hq]
        exact extCoeff_of_le_q hp hq
      · rw [extCoeff_eq_zero (by omega : q < k) (by omega : k ≤ p+q),
          denominatorPolynomial, coeff_truncPoly_above _ _ _ (by omega)]
    · rw [coeff_truncPoly_above _ _ _ (by omega), denominatorPolynomial,
        coeff_truncPoly_above _ _ _ (by omega)]

theorem contact_of_extended_coeff {N p : ℕ} (hp : p < N) (q : ℕ)
    (hc : ∀ k ≤ p+q+1,
      (((1-X)^N : ℤ[X]) * extendedPolynomial N p q).coeff k =
        (numeratorPolynomial N p q).coeff k) :
    (X : ℤ[X])^(p+q+1) ∣ errorPolynomial N p q := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro k hk
  have h := hc k (by omega)
  rw [extendedPolynomial_eq hp q, mul_add, coeff_add] at h
  have hd : (X : ℤ[X])^(p+q+1) ∣
      (1-X)^N * (C ((-1 : ℤ)^p * ((N+q).choose (p+q+1) : ℤ)) * X^(p+q+1)) := by
    refine ⟨(1-X)^N * C ((-1 : ℤ)^p * ((N+q).choose (p+q+1) : ℤ)), ?_⟩
    ring
  have hz := Polynomial.X_pow_dvd_iff.mp hd k hk
  rw [hz, add_zero] at h
  simp only [errorPolynomial, coeff_sub, h, sub_self]

theorem leading_of_extended_coeff {N p : ℕ} (hp : p < N) (q : ℕ)
    (hc : (((1-X)^N : ℤ[X]) * extendedPolynomial N p q).coeff (p+q+1) =
        (numeratorPolynomial N p q).coeff (p+q+1)) :
    (errorPolynomial N p q).coeff (p+q+1) =
      (-1 : ℤ)^(p+1) * ((N+q).choose (p+q+1) : ℤ) := by
  rw [extendedPolynomial_eq hp q, mul_add, coeff_add] at hc
  have hz : (((1-X)^N : ℤ[X]) *
      (C ((-1 : ℤ)^p * ((N+q).choose (p+q+1) : ℤ)) * X^(p+q+1))).coeff (p+q+1) =
      (-1 : ℤ)^p * ((N+q).choose (p+q+1) : ℤ) := by
    rw [← mul_assoc, coeff_mul_X_pow']
    simp [coeff_zero_eq_eval_zero]
  rw [hz] at hc
  simp only [errorPolynomial, coeff_sub]
  rw [pow_succ]
  linarith

theorem polynomial_contact {N p : ℕ} (hp : p < N) (q : ℕ) :
    (X : ℤ[X])^(p+q+1) ∣ errorPolynomial N p q := by
  apply contact_of_extended_coeff hp q
  intro k hk
  exact coeff_extended_product N p q (p+q+1) k hp hk

theorem polynomial_remainder_leading {N p : ℕ} (hp : p < N) (q : ℕ) :
    (errorPolynomial N p q).coeff (p+q+1) =
      (-1 : ℤ)^(p+1) * ((N+q).choose (p+q+1) : ℤ) := by
  apply leading_of_extended_coeff hp q
  exact coeff_extended_product N p q (p+q+1) (p+q+1) hp (le_refl _)

theorem remainder_dvd {N p : ℕ} (hp : p < N) (q : ℕ) (z : ℤ) :
    z^(p+q+1) ∣ (1-z)^N * PadeAdjacentSwitch.denominator N p q z -
      PadeAdjacentSwitch.numerator N p q z := by
  obtain ⟨r, hr⟩ := polynomial_contact hp q
  refine ⟨r.eval z, ?_⟩
  have h := congrArg (fun f : ℤ[X] => f.eval z) hr
  simpa only [errorPolynomial, eval_sub, eval_mul, eval_pow, eval_one, eval_X,
    eval_numeratorPolynomial, eval_denominatorPolynomial] using h

#print axioms polynomial_contact
#print axioms polynomial_remainder_leading
#print axioms remainder_dvd
end CollatzConjecture.PadeRemainder

/-! Same-component actual cofactor consumers; original Forms imported unchanged. -/

/-!
# Actual cofactor divisibility without assumed Padé remainders

The root's proved uniform Padé contact theorem supplies the old remainder
inputs at -8 and9, including each selected adjacent degree. The existing
PadeCofactorForms master-equation identities and cofactor definitions are
imported unchanged and retain their author's credit. No determinant,
nonvanishing selector, cancellation, size-rate or Growth proof is duplicated.
The original Catalan-pair identities are from paper277 section1.
-/

namespace CollatzConjecture.PadeRemainder

open PadeAdjacentSwitch

theorem two_power_dvd_neg_eight_pow (s : ℕ) :
    (2 : ℤ) ^ (3*s) ∣ (-8 : ℤ) ^ s := by
  have hb : (2 : ℤ)^3 ∣ (-8 : ℤ) := by norm_num
  simpa only [← pow_mul] using pow_dvd_pow_of_dvd hb s

theorem three_power_dvd_nine_pow (s : ℕ) :
    (3 : ℤ) ^ (2*s) ∣ (9 : ℤ) ^ s := by
  have hb : (3 : ℤ)^2 ∣ (9 : ℤ) := by norm_num
  simpa only [← pow_mul] using pow_dvd_pow_of_dvd hb s

theorem remainder_two_dvd {N p : ℕ} (hp : p < N) (q : ℕ) :
    (2 : ℤ)^(3*(p+q+1)) ∣
      (1-(-8 : ℤ))^N * denominator N p q (-8) - numerator N p q (-8) := by
  exact (two_power_dvd_neg_eight_pow (p+q+1)).trans (remainder_dvd hp q (-8))

theorem remainder_three_dvd {N p : ℕ} (hp : p < N) (q : ℕ) :
    (3 : ℤ)^(2*(p+q+1)) ∣
      (1-(9 : ℤ))^N * denominator N p q 9 - numerator N p q 9 := by
  exact (three_power_dvd_nine_pow (p+q+1)).trans (remainder_dvd hp q 9)

/-- The old place-two hrem input is supplied by the contact theorem. -/
theorem actual_place_two_dvd {a b c : ℤ} {M L p q : ℕ}
    (hp : p < M/2) (hmaster : a*3^M+c=b*2^L) :
    (2 : ℤ)^(min L (3*(p+q+1))) ∣
      PadeCofactorForms.placeTwoForm a c M (M/2) p q := by
  exact PadeCofactorForms.place_two_dvd hmaster (remainder_two_dvd hp q)

/-- The old place-three hrem input is supplied by the contact theorem. -/
theorem actual_place_three_dvd {a b c : ℤ} {M L p q : ℕ}
    (hp : p < L/3) (hmaster : a*3^M+c=b*2^L) :
    (3 : ℤ)^(min M (2*(p+q+1))) ∣
      PadeCofactorForms.placeThreeForm b c L (L/3) p q := by
  exact PadeCofactorForms.place_three_dvd hmaster (remainder_three_dvd hp q)

/-- Selected degrees keep their own validity guard and need no hrem input. -/
theorem actual_place_two_uniform_order {a b c : ℤ} {M L p p' q : ℕ}
    (hdegree : p ≤ p') (hp' : p' < M/2) (hmaster : a*3^M+c=b*2^L) :
    (2 : ℤ)^(min L (3*(p+q+1))) ∣
      PadeCofactorForms.placeTwoForm a c M (M/2) p' q := by
  exact PadeCofactorForms.place_two_uniform_order hdegree hmaster
    (remainder_two_dvd hp' q)

theorem actual_place_three_uniform_order {a b c : ℤ} {M L p p' q : ℕ}
    (hdegree : p ≤ p') (hp' : p' < L/3) (hmaster : a*3^M+c=b*2^L) :
    (3 : ℤ)^(min M (2*(p+q+1))) ∣
      PadeCofactorForms.placeThreeForm b c L (L/3) p' q := by
  exact PadeCofactorForms.place_three_uniform_order hdegree hmaster
    (remainder_three_dvd hp' q)

/-- Supplies the exact family expected by the existing adjacent selector
and normalized two-form clients, without duplicating their proofs. -/
theorem adjacent_remainders_two {N p q : ℕ} (hp : p+1 < N) :
    ∀ r, r=p ∨ r=p+1 → (2 : ℤ)^(3*(r+q+1)) ∣
      (1-(-8 : ℤ))^N * denominator N r q (-8) - numerator N r q (-8) := by
  intro r hr
  rcases hr with rfl | rfl
  · exact remainder_two_dvd (by omega) q
  · exact remainder_two_dvd hp q

theorem adjacent_remainders_three {N p q : ℕ} (hp : p+1 < N) :
    ∀ r, r=p ∨ r=p+1 → (3 : ℤ)^(2*(r+q+1)) ∣
      (1-(9 : ℤ))^N * denominator N r q 9 - numerator N r q 9 := by
  intro r hr
  rcases hr with rfl | rfl
  · exact remainder_three_dvd (by omega) q
  · exact remainder_three_dvd hp q

#print axioms two_power_dvd_neg_eight_pow
#print axioms three_power_dvd_nine_pow
#print axioms remainder_two_dvd
#print axioms remainder_three_dvd
#print axioms actual_place_two_dvd
#print axioms actual_place_three_dvd
#print axioms actual_place_two_uniform_order
#print axioms actual_place_three_uniform_order
#print axioms adjacent_remainders_two
#print axioms adjacent_remainders_three

end CollatzConjecture.PadeRemainder


/- Authorized source component: PadeBoxCoverageCore.authorized.lean -/


/-!
Closed-box coverage for the actual prefix-token convention used by source277
`covers.py`.  This supplies geometry and complete-stream soundness only.
Leaf inequalities, analytic rates, and actual-run coordinates remain separate.
The original certificate and corner-proof authors retain their credits.
-/

namespace CollatzConjecture.PadeBoxCoverage

set_option maxRecDepth 100000

abbrev Box := Fin 6 → ℚ × ℚ
abbrev Point := Fin 6 → ℝ

def Mem (B : Box) (x : Point) : Prop :=
  ∀ i, (B i).1 ≤ x i ∧ x i ≤ (B i).2

def lower (B : Box) (i : Fin 6) : Box :=
  Function.update B i ((B i).1, ((B i).1+(B i).2)/2)

def upper (B : Box) (i : Fin 6) : Box :=
  Function.update B i (((B i).1+(B i).2)/2, (B i).2)

/-- Closed halves include the shared midpoint; zero-width axes cause no gap. -/
theorem mem_lower_or_upper (B : Box) (i : Fin 6) (x : Point) (hx : Mem B x) :
    Mem (lower B i) x ∨ Mem (upper B i) x := by
  by_cases hm : x i ≤ (((B i).1+(B i).2)/2 : ℚ)
  · left
    intro j
    by_cases hji : j = i
    · subst j
      simpa [lower] using And.intro (hx i).1 hm
    · simpa [lower, Function.update_of_ne hji] using hx j
  · right
    intro j
    by_cases hji : j = i
    · subst j
      simpa [upper] using And.intro (le_of_not_ge hm) (hx i).2
    · simpa [upper, Function.update_of_ne hji] using hx j

/-- The source visits lower first on state axes 0,1 and upper first otherwise. -/
def firstHalf (B : Box) (i : Fin 6) : Box :=
  if i.val < 2 then lower B i else upper B i

def secondHalf (B : Box) (i : Fin 6) : Box :=
  if i.val < 2 then upper B i else lower B i

theorem mem_first_or_second (B : Box) (i : Fin 6) (x : Point) (hx : Mem B x) :
    Mem (firstHalf B i) x ∨ Mem (secondHalf B i) x := by
  have h := mem_lower_or_upper B i x hx
  by_cases hi : i.val < 2
  · simpa [firstHalf, secondHalf, hi] using h
  · simpa [firstHalf, secondHalf, hi] using h.symm

inductive Tree where
  | leaf (rule : ℕ)
  | branch (axis : Fin 6) (first second : Tree)
  deriving DecidableEq

def Tree.leaves : Tree → Box → List (Box × ℕ)
  | .leaf rule, B => [(B,rule)]
  | .branch i t₁ t₂, B =>
      t₁.leaves (firstHalf B i) ++ t₂.leaves (secondHalf B i)

def Tree.depth : Tree → ℕ
  | .leaf _ => 0
  | .branch _ t₁ t₂ => max t₁.depth t₂.depth + 1

def Tree.encode : Tree → List ℕ
  | .leaf rule => [rule]
  | .branch i t₁ t₂ => (10+i.val) :: (t₁.encode ++ t₂.encode)

/-- Every decoded tree covers its complete closed root box. -/
theorem Tree.covers (T : Tree) (B : Box) (x : Point) (hx : Mem B x) :
    ∃ l ∈ T.leaves B, Mem l.1 x := by
  induction T generalizing B with
  | leaf rule => exact ⟨(B,rule), by simp [Tree.leaves], hx⟩
  | branch i t₁ t₂ ih₁ ih₂ =>
      rcases mem_first_or_second B i x hx with h | h
      · obtain ⟨l, hl, hmem⟩ := ih₁ _ h
        exact ⟨l, List.mem_append_left _ hl, hmem⟩
      · obtain ⟨l, hl, hmem⟩ := ih₂ _ h
        exact ⟨l, List.mem_append_right _ hl, hmem⟩

/-- Exactly the ALL certificate leaf syntax: retain=0; invalid=1..3;
Padé=20+6*row+place, with place=0 or1. -/
def validLeaf (rule : ℕ) : Bool :=
  rule ≤ 3 || (20 ≤ rule && (rule-20)%6 < 2)

def parse : ℕ → List ℕ → Option (Tree × List ℕ)
  | 0, _ => none
  | _+1, [] => none
  | fuel+1, rule::rest =>
      if _h : 10 ≤ rule ∧ rule < 16 then
        let i : Fin 6 := ⟨rule-10, by omega⟩
        match parse fuel rest with
        | none => none
        | some (t₁, rest₁) =>
          match parse fuel rest₁ with
          | none => none
          | some (t₂, rest₂) => some (.branch i t₁ t₂,rest₂)
      else if validLeaf rule then some (.leaf rule,rest) else none

def complete (fuel : ℕ) (tokens : List ℕ) : Bool :=
  match parse fuel tokens with
  | some (_,[]) => true
  | _ => false

def decoded (fuel : ℕ) (tokens : List ℕ) : Tree :=
  ((parse fuel tokens).getD (.leaf 0,[])).1

def leafRegions (fuel : ℕ) (B : Box) (tokens : List ℕ) : List (Box × ℕ) :=
  (decoded fuel tokens).leaves B

def Tree.Valid : Tree → Prop
  | .leaf rule => validLeaf rule = true
  | .branch _ t₁ t₂ => t₁.Valid ∧ t₂.Valid

instance treeValidDecidable : (T : Tree) → Decidable T.Valid
  | .leaf rule => inferInstanceAs (Decidable (validLeaf rule = true))
  | .branch _ t₁ t₂ => @instDecidableAnd _ _ (treeValidDecidable t₁) (treeValidDecidable t₂)

/-- Prefix parsing inverts the exact source token encoding at sufficient depth. -/
theorem parse_encode (T : Tree) (hT : T.Valid) (fuel : ℕ)
    (hfuel : T.depth < fuel) (rest : List ℕ) :
    parse fuel (T.encode ++ rest) = some (T,rest) := by
  induction T generalizing fuel rest with
  | leaf rule =>
      cases fuel with
      | zero => simp [Tree.depth] at hfuel
      | succ fuel =>
          change validLeaf rule = true at hT
          have hs : ¬ (10 ≤ rule ∧ rule < 16) := by
            have hh := hT
            simp [validLeaf] at hh
            omega
          simp [Tree.encode, parse, hs, hT]
  | branch i t₁ t₂ ih₁ ih₂ =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have h₁ : t₁.depth < fuel := by
            have := Nat.le_max_left t₁.depth t₂.depth
            simp only [Tree.depth] at hfuel
            omega
          have h₂ : t₂.depth < fuel := by
            have := Nat.le_max_right t₁.depth t₂.depth
            simp only [Tree.depth] at hfuel
            omega
          have hi : 10 ≤ 10+i.val ∧ 10+i.val < 16 := by
            have := i.isLt
            omega
          have he : (⟨10+i.val-10, by omega⟩ : Fin 6) = i := by
            apply Fin.ext
            simp
          simp only [Tree.encode, List.cons_append, List.append_assoc, parse, dite_eq_left hi, he]
          rw [ih₁ hT.1 fuel h₁ (t₂.encode ++ rest)]
          dsimp only
          rw [ih₂ hT.2 fuel h₂ rest]

theorem complete_encode (T : Tree) (hT : T.Valid) (fuel : ℕ)
    (hfuel : T.depth < fuel) : complete fuel T.encode = true := by
  have hp := parse_encode T hT fuel hfuel []
  simp only [List.append_nil] at hp
  simp [complete, hp]

/-- Successful complete parsing leaves neither a missing branch nor trailing tokens. -/
theorem complete_iff (fuel : ℕ) (tokens : List ℕ) :
    complete fuel tokens = true ↔ ∃ T, parse fuel tokens = some (T,[]) := by
  cases h : parse fuel tokens with
  | none => simp [complete, h]
  | some pair =>
      obtain ⟨T,rest⟩ := pair
      cases rest <;> simp [complete, h]

theorem complete_covers {fuel : ℕ} {tokens : List ℕ}
    (h : complete fuel tokens = true) (B : Box) (x : Point) (hx : Mem B x) :
    ∃ l ∈ leafRegions fuel B tokens, Mem l.1 x := by
  obtain ⟨T,hT⟩ := (complete_iff fuel tokens).mp h
  simpa [leafRegions, decoded, hT] using T.covers B x hx

/-- A consumer needs only the actual emitted leaf statements. The geometry
and complete-domain quantifier are proved here, rather than assumed. -/
theorem of_leaf_statements {fuel : ℕ} {tokens : List ℕ}
    (h : complete fuel tokens = true) (B : Box) (P : Point → Prop)
    (hleaf : ∀ l ∈ leafRegions fuel B tokens, ∀ x, Mem l.1 x → P x)
    (x : Point) (hx : Mem B x) : P x := by
  obtain ⟨l,hl,hmem⟩ := complete_covers h B x hx
  exact hleaf l hl x hmem

def partition : Fin 30 → ℚ :=
  ![0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,
    48,52,58,66,76,88,100] / 100

/-- All 29 closed state bins cover [0,1]; endpoints may use either bin. -/
theorem bins_cover (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ i : Fin 29, (partition i.castSucc : ℝ) ≤ x ∧ x ≤ partition i.succ := by
  by_contra! h
  have hchain : ∀ k (hk : k < 30), (partition ⟨k,hk⟩ : ℝ) ≤ x := by
    intro k
    induction k with
    | zero => intro hk; simpa [partition] using hx0
    | succ k ih =>
        intro hk
        exact (h ⟨k,by omega⟩ (ih (by omega))).le
  have ht := h ⟨28,by decide⟩ (hchain 28 (by decide))
  have hh : (1 : ℝ) < x := by simpa [partition] using ht
  linarith

def rootBox (H : ℕ) (i j : Fin 29) (upper₃ : ℚ := 1) : Box :=
  ![(partition i.castSucc, partition i.succ),
    (partition j.castSucc, partition j.succ),
    (7/10,1), (0,upper₃), (0,1/(H : ℚ)), (0,1/(2^40 : ℚ))]

/-- Exactly the closed normalized ALL root domain of source277. -/
def InDomain (H : ℕ) (x : Point) (upper₃ : ℚ := 1) : Prop :=
  0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧
  (7/10 : ℚ) ≤ x 2 ∧ x 2 ≤ 1 ∧ 0 ≤ x 3 ∧ x 3 ≤ upper₃ ∧
  0 ≤ x 4 ∧ x 4 ≤ (1/(H : ℚ) : ℚ) ∧
  0 ≤ x 5 ∧ x 5 ≤ (1/(2^40 : ℚ) : ℚ)

theorem root_domain_covered (H : ℕ) (upper₃ : ℚ) (x : Point) (hx : InDomain H x upper₃) :
    ∃ i j : Fin 29, Mem (rootBox H i j upper₃) x := by
  obtain ⟨i,hi⟩ := bins_cover (x 0) hx.1 hx.2.1
  obtain ⟨j,hj⟩ := bins_cover (x 1) hx.2.2.1 hx.2.2.2.1
  refine ⟨i,j,?_⟩
  intro k
  fin_cases k
  · exact hi
  · exact hj
  · exact ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
  · exact ⟨hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1⟩
  · exact ⟨hx.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨hx.2.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2.2⟩

theorem forest_covers (H fuel : ℕ) (upper₃ : ℚ) (tokens : Fin 29 → Fin 29 → List ℕ)
    (hc : ∀ i j, complete fuel (tokens i j) = true)
    (x : Point) (hx : InDomain H x upper₃) :
    ∃ i j : Fin 29, ∃ l ∈ leafRegions fuel (rootBox H i j upper₃) (tokens i j), Mem l.1 x := by
  obtain ⟨i,j,hij⟩ := root_domain_covered H upper₃ x hx
  obtain ⟨l,hl,hmem⟩ := complete_covers (hc i j) _ x hij
  exact ⟨i,j,l,hl,hmem⟩

/-! A sharing-preserving, bounded decoder keeps the original finite token
forests small. The public extraction audit checks Tree.encode against EVERY
original prefix stream, byte-for-byte after canonical JSON normalization. -/

abbrev Node := ℕ × ℕ × ℕ

abbrev NodeTable := ℕ → Option Node

def decodeDAG (nodes : NodeTable) : ℕ → ℕ → Option Tree
  | 0, _ => none
  | fuel+1, index =>
      match nodes index with
      | none => none
      | some (rule,l,r) =>
        if h : 10 ≤ rule ∧ rule < 16 then
          match decodeDAG nodes fuel l with
          | none => none
          | some t₁ =>
            match decodeDAG nodes fuel r with
            | none => none
            | some t₂ => some (.branch ⟨rule-10, by omega⟩ t₁ t₂)
        else if validLeaf rule then some (.leaf rule) else none

def Tree.RowsValid (rows₂ rows₃ : ℕ) : Tree → Prop
  | .leaf rule => rule ≤ 3 ∨
      (20 ≤ rule ∧ (rule-20)%6 < 2 ∧
        (rule-20)/6 < if (rule-20)%6 = 0 then rows₂ else rows₃)
  | .branch _ t₁ t₂ => t₁.RowsValid rows₂ rows₃ ∧ t₂.RowsValid rows₂ rows₃

instance treeRowsDecidable (rows₂ rows₃ : ℕ) : (T : Tree) → Decidable (T.RowsValid rows₂ rows₃)
  | .leaf _ => by dsimp [Tree.RowsValid]; infer_instance
  | .branch _ t₁ t₂ => @instDecidableAnd _ _
      (treeRowsDecidable rows₂ rows₃ t₁) (treeRowsDecidable rows₂ rows₃ t₂)

def acceptedDAG (nodes : NodeTable) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, rows₂, rows₃, index =>
    match nodes index with
    | none => false
    | some (rule,l,r) =>
      if _h : 10 ≤ rule ∧ rule < 16 then
        acceptedDAG nodes fuel rows₂ rows₃ l && acceptedDAG nodes fuel rows₂ rows₃ r
      else validLeaf rule && decide ((Tree.leaf rule).RowsValid rows₂ rows₃)

def dagTree (nodes : NodeTable) (fuel index : ℕ) : Tree :=
  (decodeDAG nodes fuel index).getD (.leaf 0)

theorem acceptedDAG_spec {nodes : NodeTable} {fuel rows₂ rows₃ index : ℕ}
    (h : acceptedDAG nodes fuel rows₂ rows₃ index = true) :
    ∃ T, decodeDAG nodes fuel index = some T ∧ T.Valid ∧
      T.depth < fuel ∧ T.RowsValid rows₂ rows₃ := by
  induction fuel generalizing index with
  | zero => simp [acceptedDAG] at h
  | succ fuel ih =>
      unfold acceptedDAG at h
      cases hn : nodes index with
      | none => simp [hn] at h
      | some node =>
          obtain ⟨rule,l,r⟩ := node
          rw [hn] at h
          dsimp only at h
          by_cases hs : 10 ≤ rule ∧ rule < 16
          · rw [dite_eq_left hs] at h
            obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
            obtain ⟨t₁,hd₁,hv₁,hdepth₁,hrows₁⟩ := ih hl
            obtain ⟨t₂,hd₂,hv₂,hdepth₂,hrows₂⟩ := ih hr
            refine ⟨.branch ⟨rule-10,by omega⟩ t₁ t₂,?_,⟨hv₁,hv₂⟩,?_,⟨hrows₁,hrows₂⟩⟩
            · unfold decodeDAG
              rw [hn]
              dsimp only
              rw [dite_eq_left hs,hd₁]
              dsimp only
              rw [hd₂]
            · simp only [Tree.depth]
              omega
          · rw [dite_eq_right hs] at h
            obtain ⟨hv,hr⟩ := Bool.and_eq_true_iff.mp h
            refine ⟨.leaf rule,?_,hv,?_,of_decide_eq_true hr⟩
            · unfold decodeDAG
              rw [hn]
              dsimp only
              rw [dite_eq_right hs]
              simp [hv]
            · simp [Tree.depth]

theorem acceptedDAG_complete {nodes : NodeTable} {fuel rows₂ rows₃ index : ℕ}
    (h : acceptedDAG nodes fuel rows₂ rows₃ index = true) :
    complete fuel (dagTree nodes fuel index).encode = true := by
  obtain ⟨T,hT,hvalid,hdepth,_⟩ := acceptedDAG_spec h
  simpa [dagTree,hT] using complete_encode T hvalid fuel hdepth

theorem acceptedDAG_covers {nodes : NodeTable} {fuel rows₂ rows₃ index : ℕ}
    (h : acceptedDAG nodes fuel rows₂ rows₃ index = true)
    (B : Box) (x : Point) (hx : Mem B x) :
    ∃ l ∈ leafRegions fuel B (dagTree nodes fuel index).encode, Mem l.1 x := by
  exact complete_covers (acceptedDAG_complete h) B x hx

structure CoverRecord where
  height : ℕ
  rows₂ : ℕ
  rows₃ : ℕ
  roots : Array ℕ
  upper₃ : ℚ := 1
  deriving Inhabited

def checkRecord (nodes : NodeTable) (fuel : ℕ) (c : CoverRecord) : Bool :=
  decide (c.roots.size = 841) &&
    c.roots.toList.all (acceptedDAG nodes fuel c.rows₂ c.rows₃)

def recordRoot (c : CoverRecord) (i j : Fin 29) : ℕ :=
  c.roots.toList.getD (29*i.val+j.val) 0

def recordTokens (nodes : NodeTable) (fuel : ℕ) (c : CoverRecord) (i j : Fin 29) : List ℕ :=
  (dagTree nodes fuel (recordRoot c i j)).encode

/-- Batches bound the memory of finite kernel checks; they do not change
the accepted forest or any mathematical statement. -/
def rootBlock (nodes : NodeTable) (fuel : ℕ) (c : CoverRecord) (b : ℕ) : Bool :=
  (List.range 32).all fun t =>
    if 32*b+t < c.roots.size then
      acceptedDAG nodes fuel c.rows₂ c.rows₃ (c.roots.toList.getD (32*b+t) 0)
    else true

theorem rootBlock_accepted {nodes : NodeTable} {fuel : ℕ} {c : CoverRecord} {b t : ℕ}
    (h : rootBlock nodes fuel c b = true) (ht : t < 32)
    (hn : 32*b+t < c.roots.size) :
    acceptedDAG nodes fuel c.rows₂ c.rows₃ (c.roots.toList.getD (32*b+t) 0) = true := by
  have hh := (List.all_eq_true.mp h) t (List.mem_range.mpr ht)
  simpa only [ite_eq_left hn] using hh

theorem checkRecord_accepted {nodes : NodeTable} {fuel : ℕ} {c : CoverRecord}
    (hc : checkRecord nodes fuel c = true) (i j : Fin 29) :
    acceptedDAG nodes fuel c.rows₂ c.rows₃ (recordRoot c i j) = true := by
  unfold checkRecord at hc
  obtain ⟨hsize,hall⟩ := Bool.and_eq_true_iff.mp hc
  have hs : c.roots.size = 841 := of_decide_eq_true hsize
  apply (List.all_eq_true.mp hall)
  have hb : 29*i.val+j.val < c.roots.toList.length := by
    simp only [Array.length_toList,hs]
    have := i.isLt
    have := j.isLt
    omega
  unfold recordRoot
  rw [List.getD_eq_getElem _ _ hb]
  exact List.getElem_mem hb

theorem checkRecord_complete {nodes : NodeTable} {fuel : ℕ} {c : CoverRecord}
    (hc : checkRecord nodes fuel c = true) (i j : Fin 29) :
    complete fuel (recordTokens nodes fuel c i j) = true := by
  exact acceptedDAG_complete (checkRecord_accepted hc i j)

/-- A checked actual record covers its whole six-dimensional closed domain. -/
theorem checkRecord_covers {nodes : NodeTable} {fuel : ℕ} {c : CoverRecord}
    (hc : checkRecord nodes fuel c = true) (x : Point) (hx : InDomain c.height x c.upper₃) :
    ∃ i j : Fin 29, ∃ l ∈ leafRegions fuel (rootBox c.height i j c.upper₃)
      (recordTokens nodes fuel c i j), Mem l.1 x := by
  exact forest_covers c.height fuel c.upper₃ (recordTokens nodes fuel c)
    (checkRecord_complete hc) x hx

-- Negative controls for complete-stream and finite-row acceptance.
example : complete 14 [10,0] = false := by decide
example : complete 14 [0,0] = false := by decide
example : complete 14 [22] = false := by decide
example : acceptedDAG (fun _ => some (26,0,0)) 14 1 6 0 = false := by decide
example : acceptedDAG (fun _ => some (10,0,0)) 14 1 6 0 = false := by decide
example : checkRecord (fun _ => some (0,0,0)) 14
    {height := 20000, rows₂ := 1, rows₃ := 6, roots := Array.replicate 840 0} = false := by
  decide

end CollatzConjecture.PadeBoxCoverage

#print axioms CollatzConjecture.PadeBoxCoverage.Tree.covers
#print axioms CollatzConjecture.PadeBoxCoverage.parse_encode
#print axioms CollatzConjecture.PadeBoxCoverage.complete_covers
#print axioms CollatzConjecture.PadeBoxCoverage.root_domain_covered
#print axioms CollatzConjecture.PadeBoxCoverage.forest_covers
#print axioms CollatzConjecture.PadeBoxCoverage.acceptedDAG_complete
#print axioms CollatzConjecture.PadeBoxCoverage.checkRecord_covers
