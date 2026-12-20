import Collatz.Community.Ledger.FixedPointTowerMinimalWindow
import Collatz.Community.Ledger.NativeBottom1024
import Collatz.Community.Ledger.PositiveCycleTowerPair
import Collatz.Community.Ledger.ThreeOriginalPrices

/-!
# Paired tower payments at the original Three rank

The three native caps give distinct strict endpoint prices. The
fixed-point pair pays at depths growing by three laps per two grades.
At every sufficiently large original Bottom, each grade has an
originally uncovered comparison with a paid pair of endpoints.

Credits: PhysicalBinaryRank supplies the full original windows.
FixedPointTowerShadow and FixedPointTowerInstances supply the paired
fixed-point clock and the dyadic/ternary congruence. PositiveCycleTowerPair
supplies the replay from arbitrary certified positive-cycle anchors. NativeBottom1024
supplies the strict native interval at the original Three rank.
-/

namespace CollatzConjecture.NativeThreeTowerPayments

open Function PhysicalBinaryRank
open TriplingNineStackedThree (Bottom rank)

/-- The greatest binary index for this original Three window. -/
def ceiling (B : ℕ) : ℕ := threeCap B / threeDen B

/-- The endpoint's price in units of the binary index, for rows 303, 224
and 314 respectively. The strict comparison leaves room for the native
interval's strict rank inequality. -/
def tariff (B : ℕ) : ℕ := if B%144=91 then 2048 else if B%288=244 then 256 else 512

/-- The base depth for rows 303, 224 and 314 respectively. -/
def baseDepth (B : ℕ) : ℕ := if B%144=91 then 39 else if B%288=244 then 31 else 34

theorem affordable_iff {B u : ℕ} : threeDen B*u ≤ threeCap B ↔ u ≤ ceiling B := by
  unfold ceiling threeDen threeCap
  split_ifs <;> omega

private theorem ceiling_floor (B : ℕ) : B/4 ≤ ceiling B := by
  unfold ceiling threeDen threeCap
  split_ifs <;> omega

theorem native_fee {B u n : ℕ} (price : threeDen B*u ≤ threeCap B)
    (endpoint : tariff B*n < u) : 1024*n < B := by
  unfold tariff at endpoint
  unfold threeDen threeCap at price
  by_cases row303 : B%144=91
  · simp only [ite_eq_left row303] at price endpoint
    omega
  · by_cases row224 : B%288=244
    · simp only [ite_eq_right row303, ite_eq_left row224] at price endpoint
      omega
    · simp only [ite_eq_right row303, ite_eq_right row224] at price endpoint
      omega

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-- A paired payment may use different clocks on its two arms. -/
def Paid (B s w : ℕ) : Prop :=
  ∃ d e : ℕ,
    let x := shortcutStep^[d] (3^(s+2)*w-1)
    let y := shortcutStep^[e] (3^(s+3)*w-1)
    0 < x ∧ 1024*x < B ∧ 0 < y ∧ 1024*y < B

theorem tower_of_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B s w : ℕ} (bottom : Bottom B) (below : TriplingAgreementBelowWith rank P B)
    (paid : Paid B s w) : Tower P s w := by
  obtain ⟨d,e,px,fx,py,fy⟩ := paid
  have rB := ThreeOriginalPrices.rank_bottom B bottom
  have left := NativeBottom1024.native_interval inv below px (by rwa [rB])
  have right := NativeBottom1024.native_interval inv below py (by rwa [rB])
  exact ((label_iterate inv d _).trans left).trans (((label_iterate inv e _).trans right).symm)

/-- The price at the first positive displacement and the slope of the
price as the displacement grows. -/
def AffineFits (B s w₀ stride phase slope : ℕ) : Prop :=
  tariff B*(phase+slope) < 2^s*(w₀+stride) ∧ tariff B*slope ≤ 2^s*stride

theorem affine_fits_iff {B s w₀ stride phase slope : ℕ} :
    AffineFits B s w₀ stride phase slope ↔
      ∀ a, 0 < a → tariff B*(phase+slope*a) < 2^s*(w₀+stride*a) := by
  constructor
  · rintro ⟨first,rate⟩ a ap
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
    calc
      _ = tariff B*(phase+slope)+(tariff B*slope)*j := by ring
      _ < 2^s*(w₀+stride)+(2^s*stride)*j :=
        Nat.add_lt_add_of_lt_of_le first (Nat.mul_le_mul_right _ rate)
      _ = _ := by ring
  · intro all
    refine ⟨by simpa using all 1 (by decide),?_⟩
    by_contra! bad
    let a := 2^s*w₀+1
    have h := all a (by dsimp [a]; omega)
    have rate := Nat.mul_le_mul_right a (Nat.succ_le_of_lt bad)
    rw [Nat.succ_mul] at rate
    rw [show tariff B*(phase+slope*a)=tariff B*phase+(tariff B*slope)*a by ring,
        show 2^s*(w₀+stride*a)=2^s*w₀+(2^s*stride)*a by ring] at h
    have aeq : a=2^s*w₀+1 := rfl
    omega

/-- An arbitrary certified positive-cycle pair pays all positive
displacements for which the literal Three window can ask. Each arm
keeps its own entry clock. The prices use the two actual prefix slopes
and the native row's tariff. -/
theorem positive_cycle_paid {B s w₀ d e h a : ℕ} (wp : 0 < w₀) (ap : 0 < a)
    (left : PositiveCycleTowerPair.OnPositiveCycle (shortcutStep^[d] (3^(s+2)*w₀-1)))
    (right : PositiveCycleTowerPair.OnPositiveCycle (shortcutStep^[e] (3^(s+3)*w₀-1)))
    (lo : AffineFits B s w₀ (2^(max d e+2*h))
      (shortcutStep^[d] (3^(s+2)*w₀-1))
      (3^h*(shortcutSlope d (3^(s+2)*w₀-1)*(2^(max d e-d)*3^(s+2)))))
    (hi : AffineFits B s w₀ (2^(max d e+2*h))
      (shortcutStep^[e] (3^(s+3)*w₀-1))
      (3^h*(shortcutSlope e (3^(s+3)*w₀-1)*(2^(max d e-e)*3^(s+3)))))
    (price : threeDen B*(2^s*(w₀+2^(max d e+2*h)*a)) ≤ threeCap B) :
    Paid B s (w₀+2^(max d e+2*h)*a) := by
  let D := max d e
  let stride := 2^(D+2*h)
  have arm {k j : ℕ} (le : j ≤ D)
      (cycle : PositiveCycleTowerPair.OnPositiveCycle (shortcutStep^[j] (3^k*w₀-1)))
      (fit : AffineFits B s w₀ stride (shortcutStep^[j] (3^k*w₀-1))
        (3^h*(shortcutSlope j (3^k*w₀-1)*(2^(D-j)*3^k)))) :
      let z := shortcutStep^[j+2*h] (3^k*(w₀+stride*a)-1)
      0 < z ∧ 1024*z < B := by
    have cp : 0 < 3^k*w₀ := by positivity
    have form : 3^k*(w₀+stride*a)-1 = (3^k*w₀-1)+stride*(3^k*a) := by
      rw [mul_add, show 3^k*(stride*a)=stride*(3^k*a) by ring]
      omega
    have replay := PositiveCycleTowerPair.iterate_at le cycle h (3^k*a)
    change shortcutStep^[j+2*h] ((3^k*w₀-1)+stride*(3^k*a)) =
      shortcutStep^[j] (3^k*w₀-1) + 3^h*(shortcutSlope j (3^k*w₀-1)*(2^(D-j)*(3^k*a))) at replay
    dsimp only
    rw [form,replay]
    have pos : 0 < shortcutStep^[j] (3^k*w₀-1) := by
      rcases cycle with one | two
      · exact one.symm ▸ (by decide : 0 < 1)
      · exact two.symm ▸ (by decide : 0 < 2)
    refine ⟨pos.trans_le (Nat.le_add_right _ _), native_fee price ?_⟩
    rw [show 3^h*(shortcutSlope j (3^k*w₀-1)*(2^(D-j)*(3^k*a))) =
      (3^h*(shortcutSlope j (3^k*w₀-1)*(2^(D-j)*3^k)))*a by ring]
    exact affine_fits_iff.mp fit a ap
  obtain ⟨lp,lf⟩ := arm (le_max_left d e) left lo
  obtain ⟨rp,rf⟩ := arm (le_max_right d e) right hi
  exact ⟨d+2*h,e+2*h,lp,lf,rp,rf⟩

private theorem tariff_base (B : ℕ) : tariff B*28*3^(baseDepth B) ≤ 4^(baseDepth B) := by
  unfold tariff baseDepth
  split_ifs <;> decide

private theorem tariff_pos (B : ℕ) : 0 < tariff B := by
  unfold tariff
  split_ifs <;> decide

private theorem baseDepth_lower (B : ℕ) : 3 ≤ baseDepth B := by
  unfold baseDepth
  split_ifs <;> decide

private theorem scale_two (C k h : ℕ) (bound : C*3^(k+h) ≤ 2^k*4^h) :
    C*3^(k+2+(h+3)) ≤ 2^(k+2)*4^(h+3) := by
  rw [show k+2+(h+3)=k+h+5 by omega, pow_add 3, pow_add 2, pow_add 4]
  norm_num only [Nat.reducePow]
  calc
    _ = (C*3^(k+h))*243 := by ring
    _ ≤ (2^k*4^h)*256 := Nat.mul_le_mul bound (by decide)
    _ = _ := by ring

private theorem scale_one (C k h : ℕ) (bound : C*3^(k+h) ≤ 2^k*4^h) :
    C*3^(k+1+(h+2)) ≤ 2^(k+1)*4^(h+2) := by
  rw [show k+1+(h+2)=k+h+3 by omega, pow_add 3, pow_add 2, pow_add 4]
  norm_num only [Nat.reducePow]
  calc
    _ = (C*3^(k+h))*27 := by ring
    _ ≤ (2^k*4^h)*32 := Nat.mul_le_mul bound (by decide)
    _ = _ := by ring

private theorem tariff_scale {B s h : ℕ}
    (depth : baseDepth B + 3*(s/2) + 2*(s%2) ≤ h) :
    tariff B*28*3^(s+h) ≤ 2^s*4^h := by
  let C := tariff B*28
  let F := baseDepth B
  have evenGrade (k : ℕ) : C*3^(2*k+(F+3*k)) ≤ 2^(2*k)*4^(F+3*k) := by
    induction k with
    | zero => simpa only [mul_zero, zero_add, add_zero, pow_zero, one_mul, C, F] using tariff_base B
    | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by omega,show F+3*(k+1)=F+3*k+3 by omega]
      exact scale_two C (2*k) (F+3*k) ih
  let t := 3*(s/2)+F+2*(s%2)
  have start : C*3^(s+t) ≤ 2^s*4^t := by
    have hs : s%2=0 ∨ s%2=1 := by omega
    rcases hs with even | odd
    · have shape : s=2*(s/2) := by omega
      have th : t=F+3*(s/2) := by dsimp [t]; omega
      rw [th]
      simpa only [show 2*(s/2)=s from shape.symm] using evenGrade (s/2)
    · have shape : s=2*(s/2)+1 := by omega
      have th : t=F+3*(s/2)+2 := by dsimp [t]; omega
      rw [th]
      simpa only [show 2*(s/2)+1=s from shape.symm] using
        scale_one C (2*(s/2)) (F+3*(s/2)) (evenGrade (s/2))
  have le : t ≤ h := by dsimp [t,F]; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  change C*3^(s+(t+j)) ≤ 2^s*4^(t+j)
  rw [← Nat.add_assoc, pow_add 3, pow_add 4, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul start (Nat.pow_le_pow_left (by decide) j)

/-- The fixed-point arms fit the actual original Three reserve, using
depth 31, 39 or 34 at grade zero and three more laps per two grades. -/
theorem fixed_point_prices {B s w h a : ℕ}
    (depth : baseDepth B + 3*(s/2) + 2*(s%2) ≤ h)
    (ap : 0 < a) (crest : 3^(s+2)*w = 1+4^h*a)
    (price : threeDen B*(2^s*w) ≤ threeCap B) :
    1024*a < B ∧ 1024*(2+3^(h+1)*a) < B := by
  have hp : 3 ≤ h := (baseDepth_lower B).trans (by omega)
  have h3 : 27 ≤ (3:ℕ)^h := Nat.pow_le_pow_right (n:=3) (by decide) hp
  have ha : (3:ℕ)^h ≤ 3^h*a := Nat.le_mul_of_pos_right _ ap
  have htop : 9*(2+3^(h+1)*a) ≤ 28*(3^h*a) := by
    rw [pow_succ, show (3:ℕ)^h*3*a=3*(3^h*a) by ring]
    omega
  have bnd := tariff_scale depth
  have shrink : (4:ℕ)^h*a < 3^(s+2)*w := by omega
  have hi : tariff B*(2+3^(h+1)*a) < 2^s*w := by
    apply Nat.lt_of_mul_lt_mul_left (a := 9*4^h)
    calc
      (9*4^h)*(tariff B*(2+3^(h+1)*a)) =
          (4^h*tariff B)*(9*(2+3^(h+1)*a)) := by ring
      _ ≤ (4^h*tariff B)*(28*(3^h*a)) := Nat.mul_le_mul_left _ htop
      _ = (tariff B*28*3^h)*(4^h*a) := by ring
      _ < (tariff B*28*3^h)*(3^(s+2)*w) := by
        have pos : 0 < tariff B*28*3^h := by
          have := tariff_pos B
          positivity
        exact Nat.mul_lt_mul_of_pos_left shrink pos
      _ = 9*((tariff B*28*3^(s+h))*w) := by rw [pow_add 3 s 2,pow_add 3 s h]; ring
      _ ≤ 9*((2^s*4^h)*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bnd)
      _ = (9*4^h)*(2^s*w) := by ring
  have small : a ≤ 2+3^(h+1)*a := by
    have p : 0 < (3:ℕ)^(h+1) := by positivity
    exact (Nat.le_mul_of_pos_left a p).trans (Nat.le_add_left _ _)
  exact ⟨native_fee price ((Nat.mul_le_mul_left _ small).trans_lt hi), native_fee price hi⟩

theorem fixed_point_paid {B s w h a : ℕ}
    (depth : baseDepth B + 3*(s/2) + 2*(s%2) ≤ h)
    (ap : 0 < a) (crest : 3^(s+2)*w = 1+4^h*a)
    (price : threeDen B*(2^s*w) ≤ threeCap B) : Paid B s w := by
  obtain ⟨lo,hi⟩ := fixed_point_prices depth ap crest price
  obtain ⟨x,y⟩ := FixedPointTowerShadow.iterate_pair h a
  refine ⟨2*h,2*h,?_⟩
  dsimp only
  rw [show 3^(s+3)*w=3*(3^(s+2)*w) by ring, crest, x, y]
  exact ⟨ap,lo,by omega,hi⟩

open private cofactor_residue from Collatz.Community.Ledger.PaidTowerFixedPoint

/-- Use one complete dyadic/ternary period at depth `h+1` to prescribe
the next quaternary digit of the fixed-point displacement. -/
private theorem exact_cofactor_in_window {s h U : ℕ} (hh : 1 ≤ h)
    (large : 4*(2^s*(4^(h+1)*3)) ≤ U) :
    ∃ w a : ℕ, 0 < a ∧ a%4=3 ∧ 3^(s+2)*w=1+4^h*a ∧ Odd w ∧ w%3=1 ∧
      (3^s*w)%4=1 ∧ U/2 < 2^s*w ∧ 2^s*w ≤ U := by
  obtain ⟨r₀,_,original,unit₀⟩ := cofactor_residue s (h+1)
  let m := 4^h
  let q := 3^(s+2)
  let big := m*4
  let period := 2^s*(big*3)
  let target := 1+m*3
  let r := (target*r₀)%(big*3)
  let k := U/2/period
  let w := r+(k+1)*(big*3)
  have mpos : 0 < m := by dsimp [m]; positivity
  have bigpos : 0 < big*3 := by dsimp [big,m]; positivity
  have pp : 0 < period := by dsimp [period,big,m]; positivity
  have wpos : 0 < w :=
    (Nat.mul_pos (Nat.succ_pos k) bigpos).trans_le (Nat.le_add_left _ _)
  have cap : 4*period ≤ U := by simpa only [period,big,m,pow_succ 4 h] using large
  have repeatPeriod : w ≡ target*r₀ [MOD big*3] :=
    (Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl r)).trans (Nat.mod_modEq _ _)
  have stable : w ≡ target*r₀ [MOD big] := repeatPeriod.of_dvd (dvd_mul_right _ _)
  have original' : q*r₀ ≡ 1 [MOD big] := by simpa only [q,big,m,pow_succ 4 h] using original
  have exactPhase : q*w ≡ target [MOD big] := by
    have mid := stable.mul_left q
    rw [show q*(target*r₀)=target*(q*r₀) by ring] at mid
    simpa only [mul_one] using mid.trans (original'.mul_left target)
  have tmod : target ≡ 1 [MOD m] := by
    rw [show target=1+3*m by dsimp [target]; ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl 1)
  have basePhase : q*w ≡ 1 [MOD m] := (exactPhase.of_dvd (dvd_mul_right _ _)).trans tmod
  have qsmall : 9 ≤ q :=
    Nat.pow_le_pow_right (n:=3) (by decide) (show 2 ≤ s+2 by omega)
  have qwsmall := qsmall.trans (Nat.le_mul_of_pos_right q wpos)
  obtain ⟨a,ha⟩ := basePhase.symm.dvd'
  have form : q*w=1+m*a := by omega
  have digit : a%4=3 := by
    rw [form] at exactPhase
    have scaled : m*a ≡ m*3 [MOD m*4] := Nat.ModEq.add_left_cancel' 1 exactPhase
    exact Nat.ModEq.mul_left_cancel' mpos.ne' scaled
  have ap : 0 < a := by omega
  have unit : w%3=1 := by
    change r₀ ≡ 1 [MOD 3] at unit₀
    have tar : target ≡ 1 [MOD 3] := by
      change (1+m*3)%3=1%3
      omega
    change w ≡ 1 [MOD 3]
    simpa only [one_mul] using (repeatPeriod.of_dvd (dvd_mul_left _ _)).trans (tar.mul unit₀)
  have m4 : 4 ∣ m := dvd_pow_self 4 (by omega : h≠0)
  have dy4 := basePhase.of_dvd m4
  have cofactor4 : (3^s*w)%4=1 := by
    change q*w ≡ 1 [MOD 4] at dy4
    rw [show q*w=(3^s*w)*9 by dsimp [q]; ring] at dy4
    change 3^s*w ≡ 1 [MOD 4]
    simpa only [mul_one] using
      (((show 9 ≡ 1 [MOD 4] by decide).mul_left (3^s*w)).symm.trans dy4)
  have odd : Odd w := by
    have dy2 := dy4.of_dvd (by decide : 2 ∣ 4)
    have qodd : q ≡ 1 [MOD 2] := by
      dsimp only [q]
      simpa using (show 3 ≡ 1 [MOD 2] by decide).pow (s+2)
    apply Nat.odd_iff.mpr
    change w ≡ 1 [MOD 2]
    simpa only [one_mul] using ((qodd.mul_right w).symm.trans dy2)
  have stride : 2^s*w=2^s*r+(k+1)*period := by dsimp only [w,period]; ring
  have euclid : U/2%period+k*period=U/2 := by
    simpa only [k,Nat.mul_comm] using Nat.mod_add_div (U/2) period
  have rlt : 2^s*r < period :=
    Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ bigpos) (by positivity)
  have remainder := Nat.mod_lt (U/2) pp
  have advance : (k+1)*period=k*period+period := by rw [Nat.add_mul,one_mul]
  exact ⟨w,a,ap,digit,form,odd,unit,cofactor4,by omega,by omega⟩

/-- Every sufficiently large original Three bottom at each grade has a
native unit-window query in its upper half that is outside the original
direct-coverage interval. The fixed-point pair has exactly `h` quaternary
laps of alignment. -/
theorem paid_in_each_large_bottom {B s h : ℕ} (bottom : Bottom B)
    (depth : baseDepth B+3*(s/2)+2*(s%2) ≤ h)
    (large : 4*(2^s*(4^(h+1)*3)) ≤ ceiling B) :
    ∃ w a : ℕ, let u := 2^s*w
      0 < a ∧ a%4=3 ∧ 3^(s+2)*w=1+4^h*a ∧ Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧
      ceiling B/2 < u ∧ threeDen B*u ≤ threeCap B ∧ ¬threeCovered B u ∧ Paid B s w ∧
      ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith rank P B → Tower P s w := by
  have hh : 1 ≤ h := by have := baseDepth_lower B; omega
  obtain ⟨w,a,ap,digit,e,odd,unit,near,low,high⟩ := exact_cofactor_in_window (s:=s) hh large
  have price := affordable_iff.mpr high
  have floor := ceiling_floor B
  have still : ¬threeCovered B (2^s*w) := by
    unfold threeCovered
    omega
  have paid := fixed_point_paid depth ap e price
  exact ⟨w,a,ap,digit,e,odd,unit,near,low,price,still,paid,
    fun _ inv below => tower_of_paid inv bottom below paid⟩

/-- At sufficiently high grades in each original row, the native-price
pair also pays a query still present after the earlier minimal-window
fixed-point cutoff. -/
theorem paid_below_shadow_cutoff {B s : ℕ} (bottom : Bottom B)
    (sharper : baseDepth B < s/2+12)
    (large : 4*(2^s*(4^(baseDepth B+3*(s/2)+2*(s%2)+1)*3)) ≤ ceiling B) :
    ∃ w : ℕ, let u := 2^s*w
      Odd w ∧ w%3≠0 ∧ (3^s*w)%4=1 ∧ threeDen B*u ≤ threeCap B ∧
      ¬threeCovered B u ∧ ¬4^(2*s+12) ∣ (3^(s+2)*w-1) ∧ Paid B s w := by
  let h := baseDepth B+3*(s/2)+2*(s%2)
  obtain ⟨w,a,_,digit,crest,odd,unit,near,_,price,fresh,paid,_⟩ :=
    paid_in_each_large_bottom (h:=h) bottom le_rfl large
  have old : h+1 ≤ 2*s+12 := by dsimp [h]; omega
  refine ⟨w,odd,by omega,near,price,fresh,?_,paid⟩
  intro divides
  have next := (pow_dvd_pow 4 old).trans divides
  have displ : 3^(s+2)*w-1=4^h*a := by omega
  rw [displ,pow_succ 4 h] at next
  have f : 4 ∣ a := (Nat.mul_dvd_mul_iff_left (by positivity)).mp next
  have zero := Nat.mod_eq_zero_of_dvd f
  omega

open FixedPointTowerMinimalWindow (MinimalWindow ThreeMinimalTest)

/-- The original Three minimal window after omitting the comparisons
paid by a pair of native-priced forward iterates. -/
def RemainingWindow (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → threeDen B*(2^s*w) ≤ threeCap B →
    ¬threeCovered B (2^s*w) → ¬4^(2*s+12) ∣ (3^(s+2)*w-1) → ¬Paid B s w → Tower P s w

def RemainingTest : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, Bottom B →
    TriplingAgreementBelowWith rank P B → RemainingWindow P B

theorem minimal_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (bottom : Bottom B) (below : TriplingAgreementBelowWith rank P B) :
    MinimalWindow P (threeDen B) (threeCap B) (threeCovered B) ↔ RemainingWindow P B := by
  classical
  constructor
  · intro test s w odd unit near price fresh depth _
    exact test s w odd unit near price fresh depth
  · intro test s w odd unit near price fresh depth
    by_cases paid : Paid B s w
    · exact tower_of_paid inv bottom below paid
    · exact test s w odd unit near price fresh depth paid

theorem three_minimal_iff_remaining : ThreeMinimalTest ↔ RemainingTest := by
  constructor
  · intro test P inv B bottom below
    exact (minimal_iff_remaining inv bottom below).mp (test P inv B bottom below)
  · intro test P inv B bottom below
    exact (minimal_iff_remaining inv bottom below).mpr (test P inv B bottom below)

open private bottom_of_bank three_paid from Collatz.Community.Ledger.PhysicalBinaryRank

/-- The original bottom callback follows from the remaining comparisons
in the one window at `B`. The caller retains its own native Below. -/
theorem bottom_of_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (bottom : Bottom B) (below : TriplingAgreementBelowWith rank P B)
    (test : RemainingWindow P B) : TriplingOneFamilySparseRequests.Q P B := by
  apply bottom_of_bank inv bottom
  apply FixedPointTowerMinimalWindow.window_of_minimal inv ?_
    ((minimal_iff_remaining inv bottom below).mpr test)
  intro u pos _ paid _
  exact three_paid inv bottom below pos paid

theorem bottom_callbacks_of_remaining (test : RemainingTest) : ThreeRowsTowerZero.BottomCallbacks := by
  intro P inv B _ _ _ bottom below
  exact bottom_of_remaining inv bottom below (test P inv B bottom below)

theorem collatz_iff_remaining : (∀ n, 0 < n → ReachesOne n) ↔ RemainingTest :=
  FixedPointTowerMinimalWindow.collatz_iff_three_minimal.trans three_minimal_iff_remaining

#print axioms tower_of_paid
#print axioms affine_fits_iff
#print axioms positive_cycle_paid
#print axioms fixed_point_prices
#print axioms fixed_point_paid
#print axioms paid_in_each_large_bottom
#print axioms paid_below_shadow_cutoff
#print axioms minimal_iff_remaining
#print axioms three_minimal_iff_remaining
#print axioms bottom_of_remaining
#print axioms bottom_callbacks_of_remaining
#print axioms collatz_iff_remaining

end CollatzConjecture.NativeThreeTowerPayments
