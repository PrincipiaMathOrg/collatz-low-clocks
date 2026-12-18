import Collatz.Community.Ledger.Cell15IntervalChartsBase

namespace CollatzConjecture.Cell15IntervalCharts
open ThreeLowPairRank (Q)
open Original54Crossed (B)

set_option exponentiation.threshold 20000
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## Ray c15e: `B 15 (699858423 + 967458816 k)`, `k = 2^8322 (rho + 3^2990 j)` -/
namespace RayE
def rho : ℕ := 22705811095150457329258904402355503834067963634102888344459470509803308489275422368481568210263354870721788414459713514849620144668766004165904167609219267396518236450171341654975604241427000279886370676992167287878203759772760763252691149801061586633255467469925631865026879748641616182350876468312013309858030019627355748983571831648070642878967602214517990917770362904714929598774393797184455923692892090947834287826051357763309105759307241307101009857343541279501454112737462037502092221130799124715231792218474764255104366820724222526974740159688663382403372193662762054123572906128481678132651910283250472484944335979148420561575148623373304969623194045491291348312101139142695414466889368010155969501993106035667866017397308572082175401260688051082758776052408014827023379872743969292697299256392066940053975675600370347810156491981490683795347781791874477359586461164604197341797991709740095756762930517320680866203195907956038472353372616964220102810692745578493139527280515885284985295812109753627045627639970447303790989459742921044837339933741913401050239245948977442285244685858024303188896160967263456652074133902331005022249807532712021453760999811700450180147410953980621367358215747891030426594191622402286757645714394652590627563854132399238020843242419715874459755381438533813753422979275861845806087087451358845346318798504207549026149778765273554681856027249722668081375283385580573084273430620056205300853
def bc (j : ℕ) : ℕ := 26418770874358066 + 2^8358*(531441*(rho+3^2990*j))
def w0 : ℕ := (steer [0, 2, 1, 0, 2, 3, 1, 1, 1, 0, 1, 3, 1, 0] (9*bc 0-1)+1)/3^2990
def w1 : ℕ := 9*2^8358*531441*2^30/3^14
def X : ℕ := 9*2^8358*531441*3^2990/3^14

theorem bc_eq (j : ℕ) : bc j = B 15 (699858423 + 967458816*(2^8322*(rho+3^2990*j))) := by
  show _ = 27154738 + 37748736*(699858423 + 967458816*(2^8322*(rho+3^2990*j)))
  unfold bc
  rw [show 8358 = 36+8322 from rfl, pow_add]
  ring

theorem bc_lin (j : ℕ) : bc j = bc 0 + 2^8358*(531441*3^2990)*j := by unfold bc; ring

private theorem base : shortcutStep^[240] 26418770874358066 = 1 := by decide +kernel
private theorem slope : shortcutSlope 240 26418770874358066 = 3^117 := by decide +kernel
private theorem hw0 : 2 ≤ 2^2990*w0 := by decide +kernel
private theorem hs : shortcutStep^[30] (3^2990*w0-1) = 9*bc 0-1 := by decide +kernel
private theorem hsl : shortcutSlope 30 (3^2990*w0-1) * X = 9*(2^8358*(531441*3^2990)) := by decide +kernel
private theorem hw1 : 3^2990*w1 = 2^30*X := by decide +kernel
private theorem f0 : 2^1738*(1+3^4059*(3^117*(531441*rho))) ≤ bc 0 := by decide +kernel
private theorem f1 : 2^1738*(3^4059*(3^117*(531441*3^2990))) ≤ 2^8358*(531441*3^2990) := by decide +kernel
private theorem g0 : 2^1738*(2^2990*w0) ≤ bc 0 := by decide +kernel
private theorem g1 : 2^1738*(2^2990*w1) ≤ 2^8358*(531441*3^2990) := by decide +kernel

theorem low (j : ℕ) : shortcutStep^[8358] (bc j) = 1+3^4059*(3^117*(531441*(rho+3^2990*j))) := by
  have h1 : bc j = 26418770874358066 + 2^240*(4^4059*(531441*(rho+3^2990*j))) := by
    unfold bc
    rw [show 8358 = 240+2*4059 from rfl, pow_add, pow_mul, show (2:ℕ)^2 = 4 from rfl, mul_assoc]
  rw [h1]
  have e : shortcutStep^[8358] (26418770874358066 + 2^240*(4^4059*(531441*(rho+3^2990*j)))) =
      shortcutStep^[2*4059] (shortcutStep^[240] (26418770874358066 + 2^240*(4^4059*(531441*(rho+3^2990*j))))) :=
    Function.iterate_add_apply shortcutStep (2*4059) 240 _
  rw [e, shortcutIterate_add_pow 240 26418770874358066 (4^4059*(531441*(rho+3^2990*j))), base, slope,
    Nat.mul_left_comm (3^117) (4^4059)]
  exact laps 4059 _

theorem w0p : 0 < w0 :=
  Nat.pos_of_ne_zero fun h => absurd hw0 (by rw [h, Nat.mul_zero]; decide)

theorem nine_sub (Y V : ℕ) (hY : 0 < Y) : 9*Y-1+9*V = 9*(Y+V)-1 := by omega

theorem up_split (j : ℕ) : 3^2990*(w0+w1*j)-1 = (3^2990*w0-1) + 2^30*(X*j) := by
  have e : 3^2990*(w0+w1*j) = 3^2990*w0 + 2^30*(X*j) :=
    (Nat.mul_add (3^2990) w0 (w1*j)).trans (congrArg (3^2990*w0 + ·)
      ((Nat.mul_assoc (3^2990) w1 j).symm.trans ((congrArg (· * j) hw1).trans (Nat.mul_assoc (2^30) X j))))
  have h0 : 1 ≤ 3^2990*w0 := Nat.mul_pos (by positivity) w0p
  rw [e]
  exact Nat.sub_add_comm h0

theorem up_tail (j : ℕ) : shortcutStep^[30] ((3^2990*w0-1) + 2^30*(X*j)) = 9*bc j-1 := by
  rw [shortcutIterate_add_pow 30 (3^2990*w0-1) (X*j), hs, ← Nat.mul_assoc (shortcutSlope 30 (3^2990*w0-1)) X j, hsl, bc_lin j,
    Nat.mul_assoc 9 (2^8358*(531441*3^2990)) j]
  have b0p : 0 < bc 0 := by unfold bc; positivity
  exact nine_sub _ _ b0p

theorem up (j : ℕ) : shortcutStep^[30+2990] (2^2990*(w0+w1*j)-1) = 9*bc j-1 := by
  have pw : 0 < w0+w1*j := by have := w0p; omega
  rw [Function.iterate_add_apply shortcutStep 30 2990 _, odd_run 2990 _ pw, up_split j]
  exact up_tail j

theorem Fb (j : ℕ) : 2^1738*(1+3^4059*(3^117*(531441*(rho+3^2990*j)))) ≤ bc j := by
  have hid : ∀ T A G C : ℕ, T*(1+A*(G*(531441*(rho+C*j)))) = T*(1+A*(G*(531441*rho))) + T*(A*(G*(531441*C)))*j := by
    intro T A G C; ring
  rw [bc_lin j]
  calc 2^1738*(1+3^4059*(3^117*(531441*(rho+3^2990*j))))
      = 2^1738*(1+3^4059*(3^117*(531441*rho))) + 2^1738*(3^4059*(3^117*(531441*3^2990)))*j := hid _ _ _ _
    _ ≤ bc 0 + 2^8358*(531441*3^2990)*j := Nat.add_le_add f0 (Nat.mul_le_mul_right j f1)

theorem Gb (j : ℕ) : 2^1738*(2^2990*(w0+w1*j)-1) ≤ bc j := by
  have hid : ∀ T R : ℕ, T*(R*(w0+w1*j)) = T*(R*w0) + T*(R*w1)*j := by intro T R; ring
  rw [bc_lin j]
  calc 2^1738*(2^2990*(w0+w1*j)-1) ≤ 2^1738*(2^2990*(w0+w1*j)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2^1738*(2^2990*w0) + 2^1738*(2^2990*w1)*j := hid _ _
    _ ≤ bc 0 + 2^8358*(531441*3^2990)*j := Nat.add_le_add g0 (Nat.mul_le_mul_right j g1)

/-- **c15e chart.** Both weights at `L = 2^78` pay `Q P B` on the whole progression. -/
theorem chart {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight (2^78)) P
        (B 15 (699858423 + 967458816*(2^8322*(rho+3^2990*j)))) →
      Q P (B 15 (699858423 + 967458816*(2^8322*(rho+3^2990*j))))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint (2^78)) P
        (B 15 (699858423 + 967458816*(2^8322*(rho+3^2990*j)))) →
      Q P (B 15 (699858423 + 967458816*(2^8322*(rho+3^2990*j))))) := by
  have Gp : 0 < 2^2990*(w0+w1*j)-1 := by
    have := hw0; have : 2^2990*w0 ≤ 2^2990*(w0+w1*j) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _); omega
  have l := low j
  have u := up j
  have f := Fb j
  have g := Gb j
  rw [bc_eq j] at l u f g
  exact pay inv l u (by positivity) Gp f g
end RayE

end CollatzConjecture.Cell15IntervalCharts
