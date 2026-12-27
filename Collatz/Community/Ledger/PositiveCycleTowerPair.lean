import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.PaidTowerFixedPoint
import Collatz.Community.Ledger.OriginalRowZeroDistinctResidual
import Collatz.Ledger.MixedResiduesMore
import Collatz.Ledger.OddMergerObstruction
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paired positive-cycle perturbations

Any pair of anchors with certified entry to the positive shortcut cycle
provides exact variable-clock endpoints. The same perturbation maintains
the factor-three relation between adjacent tower starts, and the
physical-price bound is uniform in both anchors and the perturbation.

The prefix uses MixedResiduesMore.shortcutIterate_add_pow and the slope
bound from OddMergerObstruction. The phase-one cycle lap is the ladder
from TrivialCycleLadder, proved here together with the phase-two lap.
-/

namespace CollatzConjecture.PositiveCycleTowerPair

open Function

/-- Either phase of the positive shortcut cycle. -/
def OnPositiveCycle (n : ℕ) : Prop := n = 1 ∨ n = 2

private theorem step_even (n : ℕ) : shortcutStep (2*n) = n := by
  rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
  omega

private theorem step_odd (n : ℕ) : shortcutStep (2*n+1) = 3*n+2 := by
  rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

private theorem cycle_positive {v : ℕ} (cycle : OnPositiveCycle v) : 0 < v := by
  rcases cycle with rfl | rfl <;> decide

private theorem cycle_small {v : ℕ} (cycle : OnPositiveCycle v) : v ≤ 2 := by
  rcases cycle with rfl | rfl <;> decide

private theorem cycle_lap {v : ℕ} (cycle : OnPositiveCycle v) (z : ℕ) :
    shortcutStep^[2] (v+4*z) = v+3*z := by
  change shortcutStep (shortcutStep (v+4*z)) = _
  rcases cycle with rfl | rfl
  · rw [show 1+4*z=2*(2*z)+1 by ring,step_odd,
        show 3*(2*z)+2=2*(1+3*z) by ring,step_even]
  · rw [show 2+4*z=2*(2*z+1) by ring,step_even,step_odd]
    ring

private theorem cycle_laps {v : ℕ} (cycle : OnPositiveCycle v) (h a : ℕ) :
    shortcutStep^[2*h] (v+4^h*a) = v+3^h*a := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega,iterate_add_apply,
        show v+4^(h+1)*a=v+4*(4^h*a) by rw [pow_succ];ring,
        cycle_lap cycle, show v+3*(4^h*a)=v+4^h*(3*a) by ring,ih,pow_succ]
    ring

private theorem cycle_later {x d D : ℕ} (le : d ≤ D)
    (cycle : OnPositiveCycle (shortcutStep^[d] x)) :
    OnPositiveCycle (shortcutStep^[D] x) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  rw [Nat.add_comm d j, iterate_add_apply]
  induction j with
  | zero => exact cycle
  | succ j ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h
    · rw [h, show shortcutStep 1=2 by decide]
      exact Or.inr rfl
    · rw [h, show shortcutStep 2=1 by decide]
      exact Or.inl rfl

/-- An anchor certified at clock `d` can use any common input stride with
`D ≥ d`. The original entry clock can still be used for the endpoint. -/
theorem iterate_at {x d D : ℕ} (le : d ≤ D)
    (cycle : OnPositiveCycle (shortcutStep^[d] x)) (h a : ℕ) :
    shortcutStep^[d+2*h] (x+2^(D+2*h)*a) =
      shortcutStep^[d] x + 3^h*(shortcutSlope d x*(2^(D-d)*a)) := by
  have exp : D+2*h = d+(D-d)+2*h := by omega
  have power : (2:ℕ)^(2*h) = 4^h := by rw [pow_mul]; rfl
  have stride : 2^(D+2*h)*a = 2^d*(4^h*(2^(D-d)*a)) := by
    conv_lhs => rw [exp,pow_add,pow_add,power]
    ring
  rw [stride, Nat.add_comm d (2*h), iterate_add_apply, shortcutIterate_add_pow,
      show shortcutSlope d x*(4^h*(2^(D-d)*a))=
          4^h*(shortcutSlope d x*(2^(D-d)*a)) by ring,
      cycle_laps cycle]

/-- At the synchronized clock `D+2*h`, the two perturbed arms have the
specified positive-cycle phases and exact affine endpoints. -/
theorem iterate_pair {x y d e : ℕ}
    (left : OnPositiveCycle (shortcutStep^[d] x))
    (right : OnPositiveCycle (shortcutStep^[e] y)) (h a : ℕ) :
    let D := max d e
    shortcutStep^[D+2*h] (x+2^(D+2*h)*a) =
        shortcutStep^[D] x + 3^h*(shortcutSlope D x*a) ∧
      shortcutStep^[D+2*h] (y+3*2^(D+2*h)*a) =
        shortcutStep^[D] y + 3^h*(shortcutSlope D y*(3*a)) := by
  let D := max d e
  have lo := iterate_at (D:=D) le_rfl (cycle_later (le_max_left d e) left) h a
  have hi := iterate_at (D:=D) le_rfl (cycle_later (le_max_right d e) right) h (3*a)
  dsimp only
  rw [show 3*2^(D+2*h)*a=2^(D+2*h)*(3*a) by ring]
  simpa only [Nat.sub_self, pow_zero, one_mul] using And.intro lo hi

/-- If the cofactor is outside the zero quaternary class, both input
offsets admit exactly `h` full dyadic laps beyond the prefix of length
`D`. The extra factor three on the right preserves the lap count. -/
theorem next_lap_dvd_iff (D h a : ℕ) :
    let m := 2^(D+2*(h+1))
    ((m ∣ 2^(D+2*h)*a) ↔ 4 ∣ a) ∧
      ((m ∣ 3*2^(D+2*h)*a) ↔ 4 ∣ a) := by
  have left (u : ℕ) : (2^(D+2*(h+1)) ∣ 2^(D+2*h)*u) ↔ 4 ∣ u := by
    rw [show D+2*(h+1)=D+2*h+2 by omega, pow_add,
        show (2:ℕ)^2=4 by decide]
    exact Nat.mul_dvd_mul_iff_left (by positivity)
  refine ⟨left a, ?_⟩
  rw [show 3*2^(D+2*h)*a=2^(D+2*h)*(3*a) by ring, left]
  exact (by decide : Nat.Coprime 4 3).dvd_mul_left

private theorem scale_at_depth (n h : ℕ) (deep : 2*n+54 ≤ h) :
    196609*45*3^(n+h) ≤ 2^(n+1)*4^h := by
  have base (n : ℕ) : 196609*45*3^(n+(2*n+54)) ≤ 2^(n+1)*4^(2*n+54) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+(2*(n+1)+54)=n+(2*n+54)+3 by omega,
          show 2*(n+1)+54=(2*n+54)+2 by omega,
          pow_add 3, pow_succ 2 (n+1), pow_add 4]
      calc
        _ = (196609*45*3^(n+(2*n+54)))*27 := by ring
        _ ≤ (2^(n+1)*4^(2*n+54))*32 := Nat.mul_le_mul ih (by decide)
        _ = _ := by ring
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le deep
  calc
    196609*45*3^(n+(2*n+54+j)) =
      (196609*45*3^(n+(2*n+54)))*3^j := by rw [← Nat.add_assoc, pow_add]; ring
    _ ≤ (2^(n+1)*4^(2*n+54))*4^j :=
      Nat.mul_le_mul (base n) (Nat.pow_le_pow_left (by decide) j)
    _ = 2^(n+1)*4^(2*n+54+j) := by rw [pow_add]; ring

/-- Both perturbed tower arms reach positive endpoints affordable at the
least physical cap for the new cofactor. The base cofactor is arbitrary
subject to the two finite entry certificates. -/
theorem endpoint_prices {s w₀ d e h a : ℕ} (wp : 0 < w₀) (ap : 0 < a)
    (left : OnPositiveCycle (shortcutStep^[d] (3^(s+2)*w₀-1)))
    (right : OnPositiveCycle (shortcutStep^[e] (3^(s+3)*w₀-1)))
    (deep : 2*(max d e+s)+54 ≤ h) :
    let D := max d e
    let w := w₀+2^(D+2*h)*a
    let l := shortcutStep^[D+2*h] (3^(s+2)*w-1)
    let r := shortcutStep^[D+2*h] (3^(s+3)*w-1)
    0 < l ∧ 0 < r ∧ 196609*l ≤ 2*(2^s*w) ∧ 196609*r ≤ 2*(2^s*w) := by
  let D := max d e
  let w := w₀+2^(D+2*h)*a
  let x := 3^(s+2)*w₀-1
  let y := 3^(s+3)*w₀-1
  let t := 3^(s+2)*a
  have tp : 0 < t := by dsimp [t]; positivity
  have xl : 0 < 3^(s+2)*w₀ := by positivity
  have yl : 0 < 3^(s+3)*w₀ := by positivity
  have xform : 3^(s+2)*w-1 = x+2^(D+2*h)*t := by
    dsimp [w,x,t]
    rw [mul_add, show 3^(s+2)*(2^(D+2*h)*a)=2^(D+2*h)*(3^(s+2)*a) by ring]
    omega
  have yform : 3^(s+3)*w-1 = y+3*2^(D+2*h)*t := by
    dsimp [w,y,t]
    rw [mul_add, show 3^(s+3)*(2^(D+2*h)*a)=3*2^(D+2*h)*(3^(s+2)*a) by
      rw [show s+3=(s+2)+1 by omega, pow_succ]; ring]
    omega
  have lcy := cycle_later (le_max_left d e) left
  have rcy := cycle_later (le_max_right d e) right
  obtain ⟨lo,hi⟩ := iterate_pair left right h t
  change shortcutStep^[D+2*h] (3^(s+2)*w-1) > 0 ∧
      shortcutStep^[D+2*h] (3^(s+3)*w-1) > 0 ∧
      196609*shortcutStep^[D+2*h] (3^(s+2)*w-1) ≤ 2*(2^s*w) ∧
      196609*shortcutStep^[D+2*h] (3^(s+3)*w-1) ≤ 2*(2^s*w)
  rw [xform,yform,lo,hi]
  have bnd (z q : ℕ) (cy : OnPositiveCycle (shortcutStep^[D] z)) (hq : q ≤ 3*t) :
      shortcutStep^[D] z+3^h*(shortcutSlope D z*q) ≤ 5*3^(D+h)*t := by
    have hslope : shortcutSlope D z ≤ 3^D := by apply shortcutSlope_le_three_pow
    have hprod := Nat.mul_le_mul_left (3^h) (Nat.mul_le_mul hslope hq)
    have heq : 3^h*(3^D*(3*t)) = 3*(3^(D+h)*t) := by rw [pow_add]; ring
    rw [heq] at hprod
    have term : 0 < 3^(D+h)*t := by positivity
    have phase := cycle_small cy
    rw [show 5*3^(D+h)*t=5*(3^(D+h)*t) by ring]
    omega
  have cash : 196609*(5*3^(D+h)*t) ≤ 2*(2^s*w) := by
    calc
      _ = (196609*45*3^((D+s)+h))*a := by
        dsimp only [t]
        rw [pow_add 3 s 2, pow_add 3 (D+s) h, pow_add 3 D s, pow_add 3 D h]
        ring
      _ ≤ (2^((D+s)+1)*4^h)*a := Nat.mul_le_mul_right _ (scale_at_depth (D+s) h deep)
      _ = 2*(2^s*(2^(D+2*h)*a)) := by
        rw [pow_add 2 D (2*h), pow_mul 2 2 h,
            pow_add 2 (D+s) 1, pow_add 2 D s, show (2:ℕ)^2=4 by decide]
        ring
      _ ≤ 2*(2^s*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  refine ⟨Nat.lt_of_lt_of_le (cycle_positive lcy) (Nat.le_add_right _ _),
          Nat.lt_of_lt_of_le (cycle_positive rcy) (Nat.le_add_right _ _), ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (bnd x t lcy (by omega))).trans cash
  · exact (Nat.mul_le_mul_left _ (bnd y (3*t) rcy le_rfl)).trans cash

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-- The original sparse price pays the perturbed tower comparison once
the available labels reach both bounded endpoints. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B s w₀ d e h a : ℕ} (wp : 0 < w₀) (ap : 0 < a)
    (left : OnPositiveCycle (shortcutStep^[d] (3^(s+2)*w₀-1)))
    (right : OnPositiveCycle (shortcutStep^[e] (3^(s+3)*w₀-1)))
    (deep : 2*(max d e+s)+54 ≤ h)
    (labels : ∀ n, 0 < n → 196609*n ≤ B → (P n ↔ P 1))
    (cap : 2*(2^s*(w₀+2^(max d e+2*h)*a)) ≤ B) :
    let w := w₀+2^(max d e+2*h)*a
    P (3^(s+2)*w-1) ↔ P (3^(s+3)*w-1) := by
  obtain ⟨lp,rp,lo,hi⟩ := endpoint_prices wp ap left right deep
  exact ((label_iterate inv (max d e+2*h) _).trans (labels _ lp (lo.trans cap))).trans
    (((label_iterate inv (max d e+2*h) _).trans (labels _ rp (hi.trans cap))).symm)

#print axioms iterate_at
#print axioms iterate_pair
#print axioms next_lap_dvd_iff
#print axioms endpoint_prices
#print axioms paid

end CollatzConjecture.PositiveCycleTowerPair

namespace CollatzConjecture.PositiveCycleTowerPair

/-- A progression with a chosen pair of certified cycle anchors supplies an
unmarked original-price comparison at every sufficiently large sparse cap.
The displacement has exactly the selected number of full laps, since its
cofactor is congruent to three modulo four. -/
theorem paid_in_each_large_window {s w₀ d e h B : ℕ} (grade : 1 ≤ s)
    (odd : Odd w₀) (unit : w₀%3 ≠ 0) (near : (3^s*w₀)%4 = 1)
    (left : OnPositiveCycle (shortcutStep^[d] (3^(s+2)*w₀-1)))
    (right : OnPositiveCycle (shortcutStep^[e] (3^(s+3)*w₀-1)))
    (deep : 2*(max d e+s)+54 ≤ h) (live : TriplingMersenneSupport.S B)
    (large : 4*(2^s*(w₀+15*2^(max d e+2*h))) ≤ B) :
    ∃ a w : ℕ, let u := 2^s*w
      0<a ∧ ¬4 ∣ a ∧ w=w₀+2^(max d e+2*h)*a ∧ Odd w ∧ w%3≠0 ∧ (3^s*w)%4=1 ∧
      B/4<u ∧ 2*u≤B ∧ ¬(196609*(8*u-1)≤B ∨ PhysicalBinaryRank.EarlierSparse B u) ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B → PhysicalBinaryRank.Tower P s w := by
  let stride := 2^(max d e+2*h)
  let period := 2^s*(12*stride)
  let base := 2^s*(w₀+3*stride)
  let k := B/4/period
  let a := 3*(4*(k+1)+1)
  let w := w₀+stride*a
  let u := 2^s*w
  have per : 0 < period := by dsimp [period,stride]; positivity
  have eqn : u=base+(k+1)*period := by dsimp [u,w,base,a,period]; ring
  have lim : 4*(base+period) ≤ B := by
    have eq : base+period=2^s*(w₀+15*stride) := by dsimp [base,period]; ring
    simpa only [eq,stride] using large
  have div : B/4%period + k*period = B/4 := by simpa only [k,Nat.mul_comm] using Nat.mod_add_div (B/4) period
  have remn := Nat.mod_lt (B/4) per
  have advance : (k+1)*period=k*period+period := by rw [Nat.add_mul,one_mul]
  have low : B/4<u := by omega
  have high : 2*u≤B := by omega
  have step4 : 4 ∣ stride := by
    change 2^2 ∣ (2:ℕ)^(max d e+2*h)
    apply pow_dvd_pow
    omega
  have dw4 : w ≡ w₀ [MOD 4] := by
    have dz : stride*a ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left step4 _)
    simpa only [Nat.add_zero] using dz.add_left w₀
  have dw3 : w ≡ w₀ [MOD 3] := by
    have da : 3 ∣ a := ⟨4*(k+1)+1,rfl⟩
    have dz : stride*a ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right da _)
    simpa only [Nat.add_zero] using dz.add_left w₀
  have ow : Odd w := by
    have odd₀ := Nat.odd_iff.mp odd
    change w₀ ≡ 1 [MOD 2] at odd₀
    exact Nat.odd_iff.mpr ((dw4.of_dvd (by decide : 2 ∣ 4)).trans odd₀)
  have phase : (3^s*w)%4=1 := by
    change 3^s*w₀ ≡ 1 [MOD 4] at near
    exact (dw4.mul_left (3^s)).trans near
  have original : ¬PhysicalBinaryRank.EarlierSparse B u := by
    intro early
    have shape := TriplingSparsePivotWallet.sparse_index early.1
    change 2*u=10+144*((2*u)/144) at shape
    have ps : (2:ℕ)^s=2*2^(s-1) := by rw [← pow_succ',show s-1+1=s by omega]
    have u2 : u=2*(2^(s-1)*w) := by dsimp only [u]; rw [ps]; ring
    omega
  have ap : 0<a := by dsimp [a]; omega
  have wp : 0<w₀ := by obtain ⟨j,hj⟩ := odd; omega
  refine ⟨a,w,ap,?_,rfl,ow,?_,phase,low,high,?_,?_⟩
  · dsimp [a]; omega
  · intro zero
    change w ≡ 0 [MOD 3] at zero
    exact unit (dw3.symm.trans zero)
  · rintro (cash|early)
    · omega
    · exact original early
  · intro P inv below
    exact paid (h:=h) (a:=a) inv wp ap left right deep
      (fun _ pos price => OneFamilyStepBridge.labels_of_sparse_below inv live below pos price) high

#print axioms paid_in_each_large_window
end CollatzConjecture.PositiveCycleTowerPair

namespace CollatzConjecture.PositiveCycleTowerExample

open Function

local notation "cutoff" => (4016777566042 : ℕ)
local notation "cofactor" => (268435475 : ℕ)

private theorem cutoff_live :
    TriplingMersenneSupport.S cutoff ∧ TriplingFullHorizonResidual.Residual4 cutoff := by
  have witness := OriginalRowZeroDistinctResidual.thirty_one
  have sparse := witness.1.parent_sparse
  change TriplingMersenneSupport.S cutoff at sparse
  exact ⟨sparse, witness.2.1⟩

private theorem anchor_left :
    shortcutStep^[24] 512 = 2 ∧ shortcutSlope 24 512 = 6561 := by decide

private theorem anchor_right :
    shortcutStep^[24] 1538 = 2 ∧ shortcutSlope 24 1538 = 19683 := by decide

/-- Both endpoints at clock (28) follow from the paired positive-cycle
formula at the common anchor clock (24). -/
theorem endpoint_values :
    shortcutStep^[28] (3^(1+2)*cofactor-1) = 1594325 ∧
      shortcutStep^[28] (3^(1+3)*cofactor-1) = 14348909 := by
  have pair := PositiveCycleTowerPair.iterate_pair (d:=24) (e:=24)
    (Or.inr anchor_left.1) (Or.inr anchor_right.1) 2 27
  change shortcutStep^[28] (512+2^28*27) =
      shortcutStep^[24] 512+3^2*(shortcutSlope 24 512*27) ∧
    shortcutStep^[28] (1538+3*2^28*27) =
      shortcutStep^[24] 1538+3^2*(shortcutSlope 24 1538*(3*27)) at pair
  rw [anchor_left.1, anchor_left.2, anchor_right.1, anchor_right.2] at pair
  exact pair

/-- A live original sparse unit query outside the earlier price and the
zero-centered fixed-point branch. Both new endpoints fit at its own cutoff. -/
theorem witness :
    TriplingMersenneSupport.S cutoff ∧ TriplingFullHorizonResidual.Residual4 cutoff ∧
      cofactor = 19+2^(24+2*2) ∧ Odd cofactor ∧ cofactor%3 ≠ 0 ∧
      (3^1*cofactor)%4=1 ∧ 2*(2^1*cofactor) ≤ cutoff ∧
      ¬(196609*(8*(2^1*cofactor)-1) ≤ cutoff ∨
        PhysicalBinaryRank.EarlierSparse cutoff (2^1*cofactor)) ∧
      ¬4^(2*1+54) ∣ (3^(1+2)*cofactor-1) ∧
      196609*1594325 ≤ cutoff ∧ 196609*14348909 ≤ cutoff := by
  have earlier : ¬ PhysicalBinaryRank.EarlierSparse cutoff (2^1*cofactor) := by
    intro claim
    have bad := TriplingSparsePivotWallet.sparse_index claim.1
    change (1073741900:ℕ) = 10+144*(1073741900/144) at bad
    exact (by decide : (1073741900:ℕ) ≠ 10+144*(1073741900/144)) bad
  have uncovered : ¬(196609*(8*(2^1*cofactor)-1) ≤ cutoff ∨
      PhysicalBinaryRank.EarlierSparse cutoff (2^1*cofactor)) := by
    intro claim
    exact claim.elim (by decide) earlier
  have outside : ¬4^(2*1+54) ∣ (3^(1+2)*cofactor-1) := by
    intro dvd
    have factor : (1024:ℕ) ∣ 4^(2*1+54) := by
      change (2:ℕ)^10 ∣ ((2:ℕ)^2)^56
      rw [← pow_mul]
      exact pow_dvd_pow 2 (by decide)
    exact (by decide : ¬ (1024:ℕ) ∣ 7247757824) (factor.trans dvd)
  exact ⟨cutoff_live.1, cutoff_live.2, rfl, Nat.odd_iff.mpr (by decide), by decide,
    by decide, by decide, uncovered, outside, by decide, by decide⟩

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-- The original sparse Below pays the example through its concrete
positive-cycle endpoints. -/
theorem paid_at {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P cutoff) :
    PhysicalBinaryRank.Tower P 1 cofactor := by
  have lo := OneFamilyStepBridge.labels_of_sparse_below inv cutoff_live.1 below
    (x:=1594325) (by decide) (by decide)
  have hi := OneFamilyStepBridge.labels_of_sparse_below inv cutoff_live.1 below
    (x:=14348909) (by decide) (by decide)
  unfold PhysicalBinaryRank.Tower
  have lp := label_iterate inv 28 (3^(1+2)*cofactor-1)
  have rp := label_iterate inv 28 (3^(1+3)*cofactor-1)
  rw [endpoint_values.1] at lp
  rw [endpoint_values.2] at rp
  exact (lp.trans lo).trans (rp.trans hi).symm

#print axioms endpoint_values
#print axioms witness
#print axioms paid_at

end CollatzConjecture.PositiveCycleTowerExample
