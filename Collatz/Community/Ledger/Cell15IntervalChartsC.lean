import Collatz.Community.Ledger.Cell15IntervalChartsBase

namespace CollatzConjecture.Cell15IntervalCharts
open ThreeLowPairRank (Q)
open Original54Crossed (B)

set_option exponentiation.threshold 20000
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## Ray c15c: `B 15 (322609177229 + 892616806656 k)`, `k = 2^8469 (rho + 3^2989 j)` -/
namespace RayC
def rho : ℕ := 5967386508576609049126585631188668686738407269835659648683602578468015365945483835698227702274046431263226679502746138999367348687786555487361580071486173351297833557477616102747804265734070525284250959564054221707890481170704834809640787382032594904433512243210804531898896486456452613161272824382804507101127618246074967165929331057311345276418207862507716782745163818227947870314992886792151849569010125507827909910829970825856488911166843493110898856981732860008094993880217605935789943297815360947460151830888674820211896510093991770146541132886031135770750652765069024981096775130857364494000434513836136872636786355440840510188466112045134144463437885049222176385729653916466616214147922802042355996532870701459906044631587697974416331900327164985366427695739901633066555753495195966762946928273734264784318167095187190651963501960676672426902654239721961632836933219839131971575463222984871374588974785024362864205998995346045482220144891609410594326004713508061071701689553713286336891462004880539050743530826891424536549252471070639218215447430533613199308218622264065570401492192411627068173378050386496512285931591078432264797669881904996247210120618003438441354829826407557420921112927786741287272915138882473281725121813058049124963578288143021107288559842830285868329827140300263629014171132248646892801743155303021552180321327544378876985611595988636171508838115470126158910628458370127461905985683985706817836
def bc (j : ℕ) : ℕ := 12178088662421887282 + 2^8499*(31381059609*(rho+3^2989*j))
def w0 : ℕ := (steer [0, 2, 1, 2, 1, 0, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 3, 1] (9*bc 0-1)+1)/3^2989
def w1 : ℕ := 9*2^8499*31381059609*2^45/3^24
def X : ℕ := 9*2^8499*31381059609*3^2989/3^24

theorem bc_eq (j : ℕ) : bc j = B 15 (322609177229 + 892616806656*(2^8469*(rho+3^2989*j))) := by
  show _ = 27154738 + 37748736*(322609177229 + 892616806656*(2^8469*(rho+3^2989*j)))
  unfold bc
  rw [show 8499 = 30+8469 from rfl, pow_add]
  ring

theorem bc_lin (j : ℕ) : bc j = bc 0 + 2^8499*(31381059609*3^2989)*j := by unfold bc; ring

private theorem base : shortcutStep^[425] 12178088662421887282 = 1 := by decide +kernel
private theorem slope : shortcutSlope 425 12178088662421887282 = 3^228 := by decide +kernel
private theorem hw0 : 2 ≤ 2^2989*w0 := by decide +kernel
private theorem hs : shortcutStep^[45] (3^2989*w0-1) = 9*bc 0-1 := by decide +kernel
private theorem hsl : shortcutSlope 45 (3^2989*w0-1) * X = 9*(2^8499*(31381059609*3^2989)) := by decide +kernel
private theorem hw1 : 3^2989*w1 = 2^45*X := by decide +kernel
private theorem f0 : 2^1738*(1+3^4037*(3^228*(31381059609*rho))) ≤ bc 0 := by decide +kernel
private theorem f1 : 2^1738*(3^4037*(3^228*(31381059609*3^2989))) ≤ 2^8499*(31381059609*3^2989) := by decide +kernel
private theorem g0 : 2^1738*(2^2989*w0) ≤ bc 0 := by decide +kernel
private theorem g1 : 2^1738*(2^2989*w1) ≤ 2^8499*(31381059609*3^2989) := by decide +kernel

theorem low (j : ℕ) : shortcutStep^[8499] (bc j) = 1+3^4037*(3^228*(31381059609*(rho+3^2989*j))) := by
  have h1 : bc j = 12178088662421887282 + 2^425*(4^4037*(31381059609*(rho+3^2989*j))) := by
    unfold bc
    rw [show 8499 = 425+2*4037 from rfl, pow_add, pow_mul, show (2:ℕ)^2 = 4 from rfl, mul_assoc]
  rw [h1]
  have e : shortcutStep^[8499] (12178088662421887282 + 2^425*(4^4037*(31381059609*(rho+3^2989*j)))) =
      shortcutStep^[2*4037] (shortcutStep^[425] (12178088662421887282 + 2^425*(4^4037*(31381059609*(rho+3^2989*j))))) :=
    Function.iterate_add_apply shortcutStep (2*4037) 425 _
  rw [e, shortcutIterate_add_pow 425 12178088662421887282 (4^4037*(31381059609*(rho+3^2989*j))), base, slope,
    Nat.mul_left_comm (3^228) (4^4037)]
  exact laps 4037 _

theorem w0p : 0 < w0 :=
  Nat.pos_of_ne_zero fun h => absurd hw0 (by rw [h, Nat.mul_zero]; decide)

theorem nine_sub (Y V : ℕ) (hY : 0 < Y) : 9*Y-1+9*V = 9*(Y+V)-1 := by omega

theorem up_split (j : ℕ) : 3^2989*(w0+w1*j)-1 = (3^2989*w0-1) + 2^45*(X*j) := by
  have e : 3^2989*(w0+w1*j) = 3^2989*w0 + 2^45*(X*j) :=
    (Nat.mul_add (3^2989) w0 (w1*j)).trans (congrArg (3^2989*w0 + ·)
      ((Nat.mul_assoc (3^2989) w1 j).symm.trans ((congrArg (· * j) hw1).trans (Nat.mul_assoc (2^45) X j))))
  have h0 : 1 ≤ 3^2989*w0 := Nat.mul_pos (by positivity) w0p
  rw [e]
  exact Nat.sub_add_comm h0

theorem up_tail (j : ℕ) : shortcutStep^[45] ((3^2989*w0-1) + 2^45*(X*j)) = 9*bc j-1 := by
  rw [shortcutIterate_add_pow 45 (3^2989*w0-1) (X*j), hs, ← Nat.mul_assoc (shortcutSlope 45 (3^2989*w0-1)) X j, hsl, bc_lin j,
    Nat.mul_assoc 9 (2^8499*(31381059609*3^2989)) j]
  have b0p : 0 < bc 0 := by unfold bc; positivity
  exact nine_sub _ _ b0p

theorem up (j : ℕ) : shortcutStep^[45+2989] (2^2989*(w0+w1*j)-1) = 9*bc j-1 := by
  have pw : 0 < w0+w1*j := by have := w0p; omega
  rw [Function.iterate_add_apply shortcutStep 45 2989 _, odd_run 2989 _ pw, up_split j]
  exact up_tail j

theorem Fb (j : ℕ) : 2^1738*(1+3^4037*(3^228*(31381059609*(rho+3^2989*j)))) ≤ bc j := by
  have hid : ∀ T A G C : ℕ, T*(1+A*(G*(31381059609*(rho+C*j)))) = T*(1+A*(G*(31381059609*rho))) + T*(A*(G*(31381059609*C)))*j := by
    intro T A G C; ring
  rw [bc_lin j]
  calc 2^1738*(1+3^4037*(3^228*(31381059609*(rho+3^2989*j))))
      = 2^1738*(1+3^4037*(3^228*(31381059609*rho))) + 2^1738*(3^4037*(3^228*(31381059609*3^2989)))*j := hid _ _ _ _
    _ ≤ bc 0 + 2^8499*(31381059609*3^2989)*j := Nat.add_le_add f0 (Nat.mul_le_mul_right j f1)

theorem Gb (j : ℕ) : 2^1738*(2^2989*(w0+w1*j)-1) ≤ bc j := by
  have hid : ∀ T R : ℕ, T*(R*(w0+w1*j)) = T*(R*w0) + T*(R*w1)*j := by intro T R; ring
  rw [bc_lin j]
  calc 2^1738*(2^2989*(w0+w1*j)-1) ≤ 2^1738*(2^2989*(w0+w1*j)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2^1738*(2^2989*w0) + 2^1738*(2^2989*w1)*j := hid _ _
    _ ≤ bc 0 + 2^8499*(31381059609*3^2989)*j := Nat.add_le_add g0 (Nat.mul_le_mul_right j g1)

/-- **c15c chart.** Both weights at `L = 2^78` pay `Q P B` on the whole progression. -/
theorem chart {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight (2^78)) P
        (B 15 (322609177229 + 892616806656*(2^8469*(rho+3^2989*j)))) →
      Q P (B 15 (322609177229 + 892616806656*(2^8469*(rho+3^2989*j))))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint (2^78)) P
        (B 15 (322609177229 + 892616806656*(2^8469*(rho+3^2989*j)))) →
      Q P (B 15 (322609177229 + 892616806656*(2^8469*(rho+3^2989*j))))) := by
  have Gp : 0 < 2^2989*(w0+w1*j)-1 := by
    have := hw0; have : 2^2989*w0 ≤ 2^2989*(w0+w1*j) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _); omega
  have l := low j
  have u := up j
  have f := Fb j
  have g := Gb j
  rw [bc_eq j] at l u f g
  exact pay inv l u (by positivity) Gp f g
end RayC

end CollatzConjecture.Cell15IntervalCharts
