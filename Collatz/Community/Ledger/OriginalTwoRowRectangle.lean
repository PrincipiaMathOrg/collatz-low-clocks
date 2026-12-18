import Collatz.Community.Ledger.SignedResidueRectangle
import Collatz.Community.Ledger.OriginalTwoRowWords
namespace CollatzConjecture.OriginalTwoRowRectangle
open Function OriginalTwoRowWords SignedResidueRectangle
set_option maxRecDepth 7000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 50000
private def lower0 : List (ℕ×ℕ) := [(2101,7471),(3151,11207),(4726,16811),(2363,37930),(3544,27371),(1772,43210),(886,21605),(443,40327),(664,1442),(332,721),(166,29885),(83,44467),(124,7652),(62,3826),(31,1913),(46,2870),(23,1435),(34,2153),(17,30601),(25,45902),(37,39329),(55,58994),(82,58967),(41,59008),(61,58988),(91,58958),(136,58913),(68,58981),(34,59015),(17,59032),(25,59024),(37,59012)]
private def upper0 : List (ℕ×ℕ) := [(18910,8189),(9455,33619),(14182,50429),(7091,54739),(10636,23060),(5318,11530),(2659,5765),(3988,8648),(1994,4324),(997,2162),(1495,32768),(2242,19628),(1121,9814),(1681,44246),(2521,36845),(3781,55268),(5671,53378),(8506,50543),(4253,54796),(6379,52670),(9568,49481),(4784,54265),(2392,56657),(1196,57853),(598,58451),(299,58750),(448,58601),(224,58825),(112,58937),(56,58993),(28,59021),(14,59035),(7,59042),(10,59039),(5,59044)]
private def lower1 : List (ℕ×ℕ) := [(11470,289),(5735,1238),(8602,764),(4301,382),(6451,1667),(9676,314),(4838,157),(2419,1172),(3628,665),(1814,1426),(907,713),(1360,1070),(680,535),(340,1361),(170,1774),(85,887),(127,1331),(190,1997),(95,2092),(142,2045),(71,2116),(106,2081),(53,2134),(79,2108),(118,2069),(59,2128),(88,2099),(44,2143),(22,2165),(11,2176),(16,2171),(8,2179),(4,2183),(2,2185),(1,2186)]
private def upper1 : List (ℕ×ℕ) := [(103231,413),(154846,620),(77423,310),(116134,1559),(58067,1873),(87100,623),(43550,1405),(21775,1796),(32662,1601),(16331,1894),(24496,1748),(12248,874),(6124,437),(3062,1312),(1531,656),(2296,2078),(1148,1039),(574,1613),(287,1900),(430,1757),(215,1972),(322,1865),(161,2026),(241,1946),(361,1826),(541,1646),(811,1376),(1216,971),(608,1579),(304,1883),(152,2035),(76,2111),(38,2149),(19,2168),(28,2159),(14,2173),(7,2180),(10,2177),(5,2182)]
private def modulus (r : Bool) := if r then 2187 else 59049
private def inverse (r : Bool) := (modulus r+1)/2
private def lower (r : Bool) := if r then lower1 else lower0
private def upper (r : Bool) := if r then upper1 else upper0
private def lo (r : Bool) := if r then 289 else 7471
private def hi (r : Bool) := if r then 413 else 8189

private theorem finite (r : Bool) : 2*inverse r ≡ 1 [MOD modulus r] ∧
    closed (modulus r) (inverse r) (lower r)=true ∧ closed (modulus r) (inverse r) (upper r)=true ∧
    disjoint (lower r) (upper r)=true ∧ (seed r,lo r)∈lower r ∧ (9*seed r+1,hi r)∈upper r := by
  cases r <;> decide +kernel

private theorem shape (r : Bool) (t : ℕ) : value r t+seed r=2^(exponent t) := by
  have bound:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent t by unfold exponent;omega)
  cases r <;> simp only [value,seed,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem initial (r : Bool) (t : ℕ) : value r (729*t)%modulus r=lo r ∧
    (9*value r (729*t)-1)%modulus r=hi r := by
  have period : (2:ℕ)^39366 ≡ 1 [MOD modulus r] := by cases r <;> decide +kernel
  have clock : exponent (729*t)=827+39366*t := by unfold exponent;omega
  have con : (2:ℕ)^(exponent (729*t)) ≡ 2^827 [MOD modulus r] := by
    rw [clock,pow_add,pow_mul]
    simpa only [one_pow,Nat.mul_one] using (period.pow t).mul_left (2^827)
  have shape0:=shape r (729*t)
  cases r with
  | false =>
    change (2:ℕ)^(exponent (729*t))%59049=9572 at con
    change value false (729*t)+2101=_ at shape0
    change _%59049=7471 ∧ _%59049=8189
    omega
  | true =>
    change (2:ℕ)^(exponent (729*t))%2187=824 at con
    change value true (729*t)+11470=_ at shape0
    change _%2187=289 ∧ _%2187=413
    omega

/-- Independent lower and upper clocks, each through the full dyadic precision. -/
theorem apart (r : Bool) (t j k : ℕ) (lj : j≤exponent (729*t)) (uk : k≤exponent (729*t)) :
    shortcutStep^[j] (value r (729*t))≠shortcutStep^[k] (9*value r (729*t)-1) := by
  let b:=value r (729*t)
  have s:=shape r (729*t)
  have large:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent (729*t) by unfold exponent;omega)
  have size : 0<seed r ∧ seed r≤11470 := by cases r <;> decide
  have up : 9*b-1+(9*seed r+1)=2^(exponent (729*t))*9 := by change b+seed r=_ at s;omega
  obtain ⟨inv,lc,uc,sep,loMem,upMem⟩:=finite r
  obtain ⟨l,h⟩:=initial r t
  apply rectangle inv lc uc sep size.1 (by omega : 0<9*seed r+1)
  · rw [s];exact pow_dvd_pow 2 lj
  · rw [up];exact (pow_dvd_pow 2 uk).trans (dvd_mul_right ..)
  · rwa [l]
  rwa [h]

#print axioms apart
end CollatzConjecture.OriginalTwoRowRectangle
