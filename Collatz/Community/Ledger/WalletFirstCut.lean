import Collatz.Community.Ledger.WalletChartPrimitivePeriod
import Collatz.Community.Ledger.WalletChartSlopeEquality
import Collatz.Community.Ledger.WalletFarClockPhysical

/-! Original strict dyadic chart prices at all but a tiny initial part of the
primitive period. The denominator estimate uses the 256 by 16 residue cycles
of 3 and 2 modulo 67107840. -/
namespace CollatzConjecture.WalletFirstCut
open WalletChartNaturalPorts (slope owner intercept)
open WalletChartNaturalPrice (W D Match start)
open WalletChartSurplus (chosen factor)
open WalletCriticalSampleCheck (Row S axis)
open WalletChartAllMembers (Funded)
open WalletFarClockPhysical (num den bval common norm_num' norm_den)
open WalletChartPrimitivePeriod (period)
open WalletPumpedContacts (clock)
open WalletLadderWords (C)
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000


def da : Row → ℕ | .r29 => 1 | .r40 => 0 | .k24 => 1
def db : Row → ℕ | .r29 => 0 | .r40 => 1 | .k24 => 0
def power : Row → ℕ | .r29 => 34 | .r40 => 38 | .k24 => 46
def left (z : Row) : ℕ := 3^da z
def right (z : Row) : ℕ := 3^db z
def bot (z : Row) (R : ℕ) := left z * 2^power z * R

theorem intercept_bound (z : Row) (R : ℕ) :
    bot z R * S z * owner z (chosen z) R <
      (bot z R + right z) * slope z (chosen z) * axis z R := by
  have base : left z * 2^power z * S z * intercept z (chosen z) ≤
      left z * 2^power z * slope z (chosen z) * WalletCriticalSampleCheck.A z +
      right z * slope z (chosen z) * S z := by cases z <;> decide +kernel
  have extra : 0 < right z * slope z (chosen z) * WalletCriticalSampleCheck.A z := by
    cases z <;> decide +kernel
  unfold owner axis bot
  linear_combination R * base + extra

private theorem close_arm {z arm h j R n g}
    (p : WalletPositiveFareFloor.Path j h ((start arm n:ℤ)+1)
      ((owner z (chosen z) R:ℤ)+1))
    (debt : W*axis z R ≤ 2^g*C n) :
    (bot z R) * (W*S z*factor arm*3^h) <
      (bot z R + right z) * (2^g*D*slope z (chosen z)*2^j) := by
  have raw := WalletChartSurplus.raw arm n
  have disc : factor arm * C n ≤ D * start arm n := by
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,mul_comm (factor arm) 2,
      Nat.mul_assoc, Nat.mul_assoc 2] at raw
    omega
  have h0 := WalletChartSurplus.plain p
  simp only [add_sub_cancel_right] at h0
  have traj : 3^h*start arm n ≤ 2^j*owner z (chosen z) R := by exact_mod_cast h0
  have cost : (W * axis z R) * (factor arm * 3^h) ≤
      2^g * D * 2^j * owner z (chosen z) R := by
    calc
      _ ≤ (2^g*C n)*(factor arm*3^h) := Nat.mul_le_mul_right _ debt
      _ = (2^g*3^h)*(factor arm*C n) := by ring
      _ ≤ (2^g*3^h)*(D*start arm n) := Nat.mul_le_mul_left _ disc
      _ = (2^g*D)*(3^h*start arm n) := by ring
      _ ≤ (2^g*D)*(2^j*owner z (chosen z) R) := Nat.mul_le_mul_left _ traj
      _ = _ := by ring
  have pos : 0 < 2^g*D*2^j := by unfold D; positivity
  have a := Nat.mul_le_mul_left ((bot z R)*S z) cost
  have b := Nat.mul_lt_mul_of_pos_left (intercept_bound z R) pos
  have total : ((bot z R)*(W*S z*factor arm*3^h))*axis z R <
      ((bot z R + right z)*(2^g*D*slope z (chosen z)*2^j))*axis z R := by
    linear_combination a+b
  exact Nat.lt_of_mul_lt_mul_right total

theorem close {z b R j h k n g} (p : Match z b R j h k (n:ℕ))
    (fit : Funded z b j h k g) (debt : W*axis z R ≤ 2^g*C n) :
    (bot z R) * den z h < (bot z R + right z) * num z b j g := by
  suffices small : (bot z R) * (W*S z*3^19*3^h) <
      (bot z R + right z) * (2^g*D*slope z b*2^j) by
    rw [norm_num',norm_den,←Nat.mul_assoc,←Nat.mul_assoc] at small
    exact Nat.lt_of_mul_lt_mul_right small
  by_cases side : b = chosen z
  · subst b
    apply close_arm (arm:=false) (z:=z) (R:=R) _ debt
    rw [show (start false n:ℤ)+1 = 3199029554+3^19*(n:ℤ) by simp [start];ring]
    exact p.1
  have other : (!b) = chosen z := by cases b <;> cases hh : chosen z <;> simp_all
  have hi : WalletPositiveFareFloor.Path j k ((start true n:ℤ)+1)
      ((owner z (chosen z) R:ℤ)+1) := by
    rw [show (start true n:ℤ)+1 = 2332092543642+3^25*(n:ℤ) by simp [start];ring,←other]
    exact p.2
  have rel : slope z b*(3^25*3^k) = slope z (chosen z)*(3^19*3^h) := by
    have eq := WalletChartSlopeEquality.balance p fit debt
    rw [other] at eq
    simpa only [pow_add,WalletChartSlopeEquality.slope_pow,Nat.mul_assoc]
      using congrArg (fun v => (3:ℕ)^v) eq
  have a := close_arm hi debt
  change (bot z R)*(W*S z*3^25*3^k) <
      (bot z R + right z)*(2^g*D*slope z (chosen z)*2^j) at a
  have bnd := Nat.mul_lt_mul_of_pos_right a (by positivity : 0 < (3:ℕ)^19*3^h)
  have total : (bot z R) * (W*S z*3^19*3^h) * (3^25*3^k) <
      (bot z R + right z) * (2^g*D*slope z b*2^j) * (3^25*3^k) := by
    linear_combination bnd - ((bot z R + right z)*2^g*D*2^j)*rel
  exact Nat.lt_of_mul_lt_mul_right total

set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

private theorem periodic {x M step start : ℕ} (pos : 0 < step)
    (eq : x^(start+step) % M = x^start % M) (n : ℕ) :
    x^(start+n) % M = x^(start+n%step) % M := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < step
    · rw [Nat.mod_eq_of_lt h]
    have le := Nat.le_of_not_lt h
    calc
      _ = x^(start+step) * x^(n-step) % M := by rw [← pow_add,show start+step+(n-step)=start+n by omega]
      _ = x^start * x^(n-step) % M := by
        rw [Nat.mul_mod,eq,← Nat.mul_mod]
      _ = x^(start+n%step) % M := by
        rw [← pow_add,ih (n-step) (by omega),←Nat.mod_eq_sub_mod le]

/-- With exponents at least 1 and 10, the two residue cycles are disjoint
even if 2^l is shifted forward by any amount 0 through 138. -/
private theorem finite_gap : ∀ i : Fin 256, ∀ j : Fin 16,
    139 ≤ ((3^(1+i.val)%67107840 + 67107840) - 2^(10+j.val)%67107840) % 67107840 := by
  decide +kernel

theorem gap139 {k l : ℕ} (hk : 1 ≤ k) (hl : 10 ≤ l) (lt : 2^l < (3:ℕ)^k) :
    139 ≤ 3^k - 2^l := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  have r := finite_gap ⟨i%256,Nat.mod_lt _ (by decide)⟩ ⟨j%16,Nat.mod_lt _ (by decide)⟩
  have e := periodic (x:=3) (M:=67107840) (step:=256) (start:=1)
    (by decide) (by decide +kernel) i
  have f := periodic (x:=2) (M:=67107840) (step:=16) (start:=10)
    (by decide) (by decide +kernel) j
  change 139 ≤ (3^(1+i%256)%67107840+67107840-2^(10+j%16)%67107840)%67107840 at r
  rw [← e,← f] at r
  omega

#print axioms gap139
theorem late {z b j h g} (low : j+g ≤ clock z + 19) :
    num z b j g ∣ (2^9 * 3^13) * den z h := by
  have e : bval z b ≤ 13+(h+9) := by
    have : bval z b ≤ 22 := by cases z <;> cases b <;> decide
    omega
  unfold den num
  rw [mul_mul_mul_comm,←pow_add,←pow_add]
  exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 3 e)

theorem scaled_gap {z b j h g} (high : clock z + 20 ≤ j+g)
    (hlt : num z b j g < den z h) :
    139 * right z * den z h ≤ left z*period z b h*(den z h-num z b j g) := by
  have exp : bval z b < h+9 := by
    by_contra! no
    apply hlt.not_ge
    unfold den num
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) no)
  let k := h+9-bval z b
  let l := j+g-(clock z+10)
  let c := 2^(clock z+10)*3^bval z b
  have denom : den z h = c*3^k := by
    dsimp [den,c,k]
    rw [mul_assoc,←pow_add,show bval z b+(h+9-bval z b)=h+9 by omega]
  have numerator : num z b j g = c*2^l := by
    dsimp [num,c,l]
    rw [mul_right_comm,←pow_add,show clock z+10+(j+g-(clock z+10))=j+g by omega]
  have per : left z*period z b h = right z*3^k := by
    dsimp [left,period,right,k]
    rw [←pow_add,←pow_add]
    congr 1
    cases z <;> cases b <;>
      simp only [WalletChartSlopeEquality.power,da,db,bval] at exp ⊢ <;> omega
  rw [denom,numerator] at hlt
  have big := gap139 (k:=k) (l:=l) (by unfold k; omega) (by unfold l; omega)
    (Nat.lt_of_mul_lt_mul_left hlt)
  rw [denom,numerator,per,←Nat.mul_sub]
  calc
    _ = (right z * 3^k * c)*139 := by ring
    _ ≤ (right z * 3^k * c)*(3^k-2^l) := Nat.mul_le_mul_left _ big
    _ = _ := by rw [Nat.mul_assoc]

theorem tiny {z b R j h k n g} (p : Match z b R j h k (n:ℕ))
    (fit : Funded z b j h k g) (debt : W*axis z R ≤ 2^g*C n) :
    139 * 2^power z * R < period z b h := by
  let H := den z h
  let N := num z b j g
  have np : 0 < N := by unfold N num; positivity
  have raw := fit.1
  change 2^g*D*slope z b*2^j < W*S z*3^19*3^h at raw
  rw [norm_num',norm_den] at raw
  have lt : N < H := Nat.lt_of_mul_lt_mul_right raw
  have cost : bot z R * (H-N) < right z * N := by
    have nearby : bot z R * H < (bot z R + right z)*N := close p fit debt
    rw [Nat.add_mul] at nearby
    have levels := Nat.mul_le_mul_left (bot z R) lt.le
    rw [Nat.mul_sub]
    omega
  by_contra! big
  have pd : 0 < H - N := by omega
  have pp : 0 < period z b h := by unfold period; positivity
  have lp : 0 < left z := by unfold left; positivity
  have rp : 0 < right z := by unfold right; positivity
  by_cases lo : j+g ≤ clock z+19
  · have rem : N ∣ (2^9*3^13)*(H-N) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_sub (late lo) (dvd_mul_left _ _)
    have size : N ≤ (2^9*3^13)*(H-N) := Nat.le_of_dvd (by positivity) rem
    have rpos : 0 < R := Nat.pos_of_mul_pos_left (pp.trans_le big)
    have scale : right z * (2^9*3^13) ≤ bot z R := by
      cases z <;> simp only [bot,left,right,power,da,db] <;> omega
    apply cost.not_ge
    exact (Nat.mul_le_mul_left (right z) size).trans
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ scale)
  have size := scaled_gap (show clock z + 20 ≤ j+g by omega) lt
  have scale : left z*period z b h ≤ 139 * bot z R := by
    unfold bot
    exact (Nat.mul_le_mul_left _ big).trans (by exact le_of_eq (by ring))
  have back : 139 * (right z * H) ≤ 139 * (bot z R * (H-N)) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact size.trans (Nat.mul_le_mul_right _ scale)
  exact cost.not_ge ((Nat.mul_le_mul_left (right z) lt.le).trans
    (Nat.le_of_mul_le_mul_left back (by decide)))
#print axioms tiny

open WalletChartPrimitivePeriod (multiplier scales)
open WalletChartSurplus (Strict)

theorem second_test {z b j h k g}
    (par : WalletChartSlopeEquality.power z b+25+k =
      WalletChartSlopeEquality.power z (!b)+19+h)
    (first : Strict z b false j h g) : Funded z b j h k g := by
  have link : slope z b*(3^25*3^k) = slope z (!b)*(3^19*3^h) := by
    simpa only [pow_add,WalletChartSlopeEquality.slope_pow,Nat.mul_assoc]
      using congrArg (fun v => (3:ℕ)^v) par
  refine ⟨first,?_⟩
  change 2^g*D*slope z b*2^j < W*S z*3^19*3^h at first
  change 2^g*D*slope z (!b)*2^j < W*S z*3^25*3^k
  have bound := Nat.mul_lt_mul_of_pos_right first (by positivity : 0 < (3:ℕ)^25*3^k)
  have total : 2^g*D*slope z (!b)*2^j*(3^19*3^h) < W*S z*3^25*3^k*(3^19*3^h) := by
    linear_combination bound - (2^g*D*2^j)*link
  exact Nat.lt_of_mul_lt_mul_right total

theorem first_cut {z b R j h k n g} (p : Match z b R j h k (n:ℕ))
    (par : WalletChartSlopeEquality.power z b+25+k =
      WalletChartSlopeEquality.power z (!b)+19+h)
    (first : Strict z b false j h g)
    (large : period z b h ≤ 139 * 2^power z * R) :
    2^g*C n < W*axis z R :=
  lt_of_not_ge fun bad => (tiny p (second_test par first) bad).not_ge large

theorem at_28 {z b R j h k n g} (p : Match z b R j h k (n:ℕ))
    (fit : Funded z b j h k g) (large : period z b h ≤ 2^28 * R) :
    2^g*C n < W*axis z R := by
  have e : (2:ℕ)^28 ≤ 139 * 2^power z := by cases z <;> decide
  exact lt_of_not_ge fun bad => (tiny p fit bad).not_ge
    (large.trans (Nat.mul_le_mul_right _ e))

/-- When the two slopes tie, price strictness at one natural lift is
equivalent to strictness at every subsequent lift of that same chart. -/
theorem tie {z b j h g}
    (eq : 2^g*D*slope z b*2^j = W*S z*3^19*3^h) (R n t : ℕ) :
    2^g*C (n+2^j*(multiplier z b h*t)) < W*axis z (R+period z b h*t) ↔
    2^g*C n < W*axis z R := by
  have slope_eq : 2^g*D*2^j*multiplier z b h = W*S z*period z b h := by
    have pos : 0 < (3:ℕ)^(19+h) := by positivity
    apply Nat.eq_of_mul_eq_mul_left pos
    have e := scales z b h
    rw [pow_add] at e ⊢
    linear_combination period z b h * eq - (2^g*D*2^j)*e
  have donor : 2^g*C (n+2^j*(multiplier z b h*t)) =
      2^g*C n + W*S z*period z b h*t := by
    unfold D at slope_eq
    unfold C
    linear_combination t * slope_eq
  have buyer : W*axis z (R+period z b h*t) =
      W*axis z R + W*S z*period z b h*t := by unfold axis; ring
  rw [donor,buyer,Nat.add_lt_add_iff_right]

#print axioms first_cut
#print axioms at_28
#print axioms tie


open WalletPumpedContacts (value)
open WalletLadderWords (up)

/-- A signed point on a parallel chart, with both physical contacts and
a strict raw price at the specified saving. -/
theorem actual {z b R j h k g n} (p : Match z b R j h k n)
    (par : WalletChartSlopeEquality.power z b+25+k =
      WalletChartSlopeEquality.power z (!b)+19+h)
    (first : Strict z b false j h g)
    (large : period z b h ≤ 139 * 2^power z * R) :
    ∃ u : ℕ, (u:ℤ) = n ∧ 2^g*C u < W*axis z R ∧
      shortcutStep^[20+j] (C u) = shortcutStep^[clock z] (value b (axis z R)) ∧
      shortcutStep^[20+j] (up (C u)) = shortcutStep^[clock z] (value (!b) (axis z R)) := by
  have pos := WalletChartNaturalPorts.genuine p.1
  have nat : Match z b R j h k (n.toNat:ℤ) := by
    rw [Int.toNat_of_nonneg pos]
    exact p
  have strict := first_cut nat par first large
  apply WalletChartAllMembers.buy p (second_test par first)
  intro d _ eq
  omega

/-- Apply the cutoff even before the published chart base. -/
theorem every_lift {z b R₀ j h k g n₀} {R : ℕ} (p : Match z b R₀ j h k (n₀:ℕ))
    (par : WalletChartSlopeEquality.power z b+25+k =
      WalletChartSlopeEquality.power z (!b)+19+h)
    (first : Strict z b false j h g)
    (t : ℤ) (coord : (R:ℤ) = R₀ + period z b h*t)
    (large : period z b h ≤ 139 * 2^power z * R) :
    ∃ u : ℕ, (u:ℤ) = n₀ + 2^j*((multiplier z b h:ℤ)*t) ∧ 2^g*C u < W*axis z R ∧
      shortcutStep^[20+j] (C u) = shortcutStep^[clock z] (value b (axis z R)) ∧
      shortcutStep^[20+j] (up (C u)) = shortcutStep^[clock z] (value (!b) (axis z R)) :=
  actual (WalletChartPrimitivePeriod.translate p par t coord) par first large

#print axioms every_lift

end CollatzConjecture.WalletFirstCut
