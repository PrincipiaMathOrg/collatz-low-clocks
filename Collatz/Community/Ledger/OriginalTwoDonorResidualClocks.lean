import Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
import Collatz.Community.Ledger.OriginalPairReturnCriterion

/-! # Clock separation in the comparison between two scalar donors

Two scalar returns serve the two original arms. Eliminating their shared
parent bounds the separation of their heights. The remaining upper arms
are near the same negative ternary center, with exact, separated orders.
-/
namespace CollatzConjecture.OriginalTwoDonorResidualClocks

open Function
open OriginalPositiveCenterTwoBlock (Return)
open OriginalSinglePairReduction (upper)
open OriginalPairReturnCriterion (Shape Holds)
open TriplingPhysicalBitHorizonWords (Route odds odds_le offset route_iff)
open private words offset_small order from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
local notation "T" => shortcutStep

/-- The positive integer remaining after eliminating the common parent
and cancelling the common power of two. -/
def clockDet (m h : ℕ) :=
  9*2^(h-min m h) + 2^(m-min m h)*(2^h-1)

theorem clockDet_scale (m h : ℕ) :
    2^(min m h)*clockDet m h = 9*2^h+2^m*(2^h-1) := by
  have scaled {u v : ℕ} (le : u ≤ v) : 2^u*2^(v-u) = 2^v := by
    rw [← pow_add, Nat.add_sub_of_le le]
  calc
    _ = 9*(2^(min m h)*2^(h-min m h))+
        (2^(min m h)*2^(m-min m h))*(2^h-1) := by unfold clockDet; ring
    _ = _ := by rw [scaled (min_le_right ..), scaled (min_le_left ..)]

private theorem eliminate {Y a b : ℕ} (yp : 0 < Y) (bp : 0 < b) :
    9*b*(a*Y+1) = a*(b*upper Y+1)+(9*b+a*(b-1)) := by
  have up : upper Y+1 = 9*Y := by unfold upper; omega
  obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  calc
    _ = a*((z+1)*(upper Y+1))+9*(z+1) := by rw [up, Nat.succ_eq_add_one]; ring
    _ = _ := by rw [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring

theorem clock_divisor {k m l h Y C D E F : ℕ}
    (first : Return k m Y C D) (second : Return l h (upper Y) E F) :
    3^(3*min k l) ∣ clockDet m h ∧ 0 < clockDet m h ∧ clockDet m h ≤ 10*2^max m h := by
  obtain ⟨v, _, one, _, _⟩ := first.cofactor
  obtain ⟨w, _, two, _, _⟩ := second.cofactor
  have d1 : 3^(3*min k l) ∣ 2^m*Y+1 := by
    rw [← one]
    exact (pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  have d2 : 3^(3*min k l) ∣ 2^h*upper Y+1 := by
    rw [← two]
    exact (pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  have yp : 0 < Y := (Nat.zero_le _).trans_lt first.lower_price
  have div := d1.mul_left (9*2^h)
  rw [eliminate yp (by positivity : 0 < 2^h), ← clockDet_scale] at div
  have full := (Nat.dvd_add_iff_right (d2.mul_left (2^m))).mpr div
  have cp : (3^(3*min k l)).Coprime (2^min m h) := (by decide : Nat.Coprime 3 2).pow _ _
  refine ⟨cp.dvd_of_dvd_mul_left full, Nat.add_pos_left (by positivity) _, ?_⟩
  have p : 2^(h-min m h) ≤ 2^max m h := Nat.pow_le_pow_right (by decide) (by omega)
  have q : 2^(m-min m h)*(2^h-1) ≤ 2^max m h := calc
    _ ≤ 2^(m-min m h)*2^h := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = _ := by rw [← pow_add, show m-min m h+h = max m h by omega]
  unfold clockDet
  omega

/-- With the scalar construction's height margin, one height must be
more than four times the other. -/
theorem height_separation {k m l h Y C D E F : ℕ}
    (first : Return k m Y C D) (second : Return l h (upper Y) E F)
    (long1 : m+21 ≤ k) (long2 : h+21 ≤ l) : 4*min k l < max k l := by
  obtain ⟨dvd, pos, bound⟩ := clock_divisor first second
  by_contra! short
  have impossible : 3^(3*min k l) < 3^(3*min k l) := calc
    _ ≤ clockDet m h := Nat.le_of_dvd pos dvd
    _ ≤ 10*2^max m h := bound
    _ < 2^(max m h+4) := by
      rw [pow_add, Nat.mul_comm (2^max m h) (2^4)]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ 2^(4*min k l) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 3^(3*min k l) := by rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  exact impossible.false

/-- The reduced upper arm has an exact ternary order at the center −10. -/
theorem residual_mass {k m X C D : ℕ} (donor : Return k m X C D) :
    ∃ w, ¬ 3 ∣ w ∧ upper D+10 = 3^(2*k+2)*w := by
  obtain ⟨w, wp, _, child, aux⟩ := donor.cofactor
  have cp : 0 < 2^(3*k)*w := by positivity
  have ad := donor.admitted
  rw [child] at ad
  have unit : ¬ 3 ∣ w := by
    intro dv
    have multiple := dv.mul_left (2^(3*k))
    omega
  have dp : 0 < 3^(2*k)*w := by positivity
  have phase := donor.auxiliary_phase
  have sum : D+1 = 3^(2*k)*w := by rw [aux, Nat.sub_add_cancel dp]
  refine ⟨w, unit, ?_⟩
  calc
    _ = 9*(D+1) := by unfold upper; omega
    _ = _ := by rw [sum, pow_add]; ring

private theorem shifted {i j a b c d l r e f X Y x y : ℕ}
    (low : i*x = a*X+c) (high : j*y = b*Y+d) (shape : l*x+e = r*y+f) :
    (l*j*a)*(X+10)+(l*j*c+i*j*e+10*(r*i*b)) =
      (r*i*b)*(Y+10)+(r*i*d+i*j*f+10*(l*j*a)) := by
  have middle : l*j*(a*X+c)+i*j*e = r*i*(b*Y+d)+i*j*f := by
    rw [← low, ← high]
    calc
      _ = i*j*(l*x+e) := by ring
      _ = i*j*(r*y+f) := by rw [shape]
      _ = _ := by ring
  calc
    _ = (l*j*(a*X+c)+i*j*e)+(10*(l*j*a)+10*(r*i*b)) := by ring
    _ = (r*i*(b*Y+d)+i*j*f)+(10*(l*j*a)+10*(r*i*b)) := by rw [middle]
    _ = _ := by ring

private theorem constant_cap {l r e P Q c b N : ℕ} (lp : l ≤ 9) (rp : r ≤ 9) (ep : e ≤ 1)
    (p : P ≤ 3^N) (q : Q ≤ 3^N) (small : c ≤ 3^N) (pow : b ≤ 3^N) :
    l*Q*c+P*Q*e+10*(r*P*b) ≤ 100*3^(2*N) := by
  calc
    _ ≤ 9*3^N*3^N+3^N*3^N*1+10*(9*3^N*3^N) := by gcongr
    _ = _ := by rw [show 2*N = N+N by omega, pow_add]; ring

private theorem bounds {N : ℕ} {w : List Bool} (within : w.length ≤ N) :
    2^w.length ≤ 3^N ∧ 3^(odds w) ≤ 3^N ∧ offset w ≤ 3^N :=
  ⟨(Nat.pow_le_pow_left (by decide : 2 ≤ 3) w.length).trans
      (Nat.pow_le_pow_right (by decide) within),
    Nat.pow_le_pow_right (by decide) ((odds_le w).trans within),
    (offset_small w).le.trans (Nat.pow_le_pow_right (by decide) within)⟩

private theorem cancel_center {M X Y A B a b : ℕ} (dx : M ∣ X) (dy : M ∣ Y)
    (sa : a < M) (sb : b < M) (eqn : A*X+a = B*Y+b) : A*X = B*Y := by
  have reduce {u c : ℕ} (mult : M ∣ u) (small : c < M) : (u+c)%M = c := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd mult, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt small]
  have same := (reduce (dx.mul_left A) sa).symm.trans
    ((congrArg (·%M) eqn).trans (reduce (dy.mul_left B) sb))
  rw [same] at eqn
  exact Nat.add_right_cancel eqn

private theorem shape_powers (s : Shape) :
    ∃ a b : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ s.left = 3^a ∧ s.right = 3^b := by
  cases s with
  | meeting => exact ⟨0, 0, by decide, by decide, rfl, rfl⟩
  | forward => exact ⟨2, 0, by decide, by decide, rfl, rfl⟩
  | reversed => exact ⟨0, 2, by decide, by decide, rfl, rfl⟩

private theorem weighted_orders {a b i j o p k l X Y : ℕ}
    (ux : ¬ 3 ∣ X) (uy : ¬ 3 ∣ Y)
    (eqn : (3^a*2^j*3^o)*(3^(2*k+2)*X) = (3^b*2^i*3^p)*(3^(2*l+2)*Y)) :
    a+o+2*k+2 = b+p+2*l+2 := by
  have unit {z : ℕ} (n : ℕ) (uz : ¬ 3 ∣ z) : ¬ 3 ∣ 2^n*z := by
    have prim : Nat.Prime 3 := by decide
    exact prim.coprime_iff_not_dvd.mp
      (((by decide : Nat.Coprime 3 2).pow_right n).mul_right (prim.coprime_iff_not_dvd.mpr uz))
  apply order (unit i uy) (unit j ux)
  calc
    _ = (3^a*2^j*3^o)*(3^(2*k+2)*X) := by simp only [pow_add]; ring
    _ = _ := eqn
    _ = _ := by simp only [pow_add]; ring

/-- Any individual ordinary comparison of the two residual upper arms
must spend a post-clock at least the smaller donor height minus two.
The comparison may be a meeting or either orientation of an original pair. -/
theorem residual_word_clock {k m l h Y C D E F x y : ℕ} {u v : List Bool} (s : Shape)
    (first : Return k m Y C D) (second : Return l h (upper Y) E F)
    (long1 : m+21 ≤ k) (long2 : h+21 ≤ l)
    (lo : Route u (upper D) x) (hi : Route v (upper F) y) (hit : Holds s x y) :
    min k l ≤ max u.length v.length+2 := by
  let N := max u.length v.length
  let M := 3^(2*min k l+2)
  have ul : u.length ≤ N := le_max_left ..
  have vl : v.length ≤ N := le_max_right ..
  change min k l ≤ N+2
  by_contra! short
  have cap : 100*3^(2*N) < M := calc
    _ < 3^5*3^(2*N) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 3^(2*N+5) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨w, wu, wm⟩ := residual_mass first
  obtain ⟨z, zu, zm⟩ := residual_mass second
  have dx : M ∣ upper D+10 := by
    rw [wm]
    exact (pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  have dy : M ∣ upper F+10 := by
    rw [zm]
    exact (pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  have mshape : s.left ≤ 9 ∧ s.right ≤ 9 ∧ s.addLeft ≤ 1 ∧ s.addRight ≤ 1 := by cases s <;> decide
  obtain ⟨ui, uo, uc⟩ := bounds ul
  obtain ⟨vi, vo, vc⟩ := bounds vl
  have low := (constant_cap mshape.1 mshape.2.1 mshape.2.2.1 ui vi uc vo).trans_lt cap
  have high := (constant_cap mshape.2.1 mshape.1 mshape.2.2.2 vi ui vc uo).trans_lt cap
  rw [Nat.mul_comm (2^v.length) (2^u.length)] at high
  have raw := shifted ((route_iff ..).mp lo) ((route_iff ..).mp hi) hit
  have exact := cancel_center dx dy low high raw
  obtain ⟨a, b, a2, b2, left, right⟩ := shape_powers s
  rw [wm, zm, left, right] at exact
  have equal := weighted_orders wu zu exact
  have far := height_separation first second long1 long2
  have ou := (odds_le u).trans ul
  have ov := (odds_le v).trans vl
  omega

theorem residual_clock {k m l h Y C D E F i j : ℕ} (s : Shape)
    (first : Return k m Y C D) (second : Return l h (upper Y) E F)
    (long1 : m+21 ≤ k) (long2 : h+21 ≤ l)
    (hit : Holds s (T^[i] (upper D)) (T^[j] (upper F))) :
    min k l ≤ max i j+2 := by
  obtain ⟨u, ul, lo⟩ := words i (upper D)
  obtain ⟨v, vl, hi⟩ := words j (upper F)
  simpa only [ul, vl] using residual_word_clock s first second long1 long2 lo hi hit

/-- At a bounded positive ternary center, the halving clock itself must
grow with the prescribed depth. The displayed divisibility retains the
full exponential constraint. -/
theorem center_depth {k m X C D H b : ℕ} (donor : Return k m X C D)
    (long : m+21 ≤ k) (near : X ≡ b [MOD 3^H]) (small : b ≤ 170) :
    3^H ∣ 2^m*b+1 ∧ H+14 ≤ k := by
  obtain ⟨v, _, mass, _, _⟩ := donor.cofactor
  have scale := (near.mul_left (2^m)).add_right 1
  have div {r : ℕ} (rh : r ≤ H) (rk : r ≤ 3*k) : 3^r ∣ 2^m*b+1 := by
    have physical : 3^r ∣ 2^m*X+1 := by
      rw [← mass]
      exact (pow_dvd_pow 3 rk).trans (dvd_mul_right _ _)
    exact Nat.modEq_zero_iff_dvd.mp
      ((scale.of_dvd (pow_dvd_pow 3 rh)).symm.trans (Nat.modEq_zero_iff_dvd.mpr physical))
  have cap : 2^m*b+1 < 3^(m+8) := calc
    _ ≤ 2^m*170+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _
    _ < 2^(m+8) := by
      rw [pow_add]
      have p : 0 < 2^m := by positivity
      omega
    _ ≤ 3^(m+8) := Nat.pow_le_pow_left (by decide) _
  have depth : H < m+8 := by
    by_contra! high
    exact cap.not_ge (Nat.le_of_dvd (by positivity) (div high (by omega)))
  exact ⟨div (le_refl _) (by omega), by omega⟩

/-- This bound applies at every parent in the stated ternary neighborhood.
Either an ordinary meeting or recognition of an original pair incurs a
post-clock at least twelve larger than the neighborhood depth. -/
theorem near_center_clock {k m l h Y C D E F H b i j : ℕ} (s : Shape)
    (first : Return k m Y C D) (second : Return l h (upper Y) E F)
    (long1 : m+21 ≤ k) (long2 : h+21 ≤ l) (sector : b = 1 ∨ b = 19)
    (near : Y ≡ b [MOD 3^H]) (hit : Holds s (T^[i] (upper D)) (T^[j] (upper F))) :
    H+12 ≤ max i j := by
  have yp : 0 < Y := (Nat.zero_le _).trans_lt first.lower_price
  have bp : 0 < b := by omega
  have upperNear : upper Y ≡ upper b [MOD 3^H] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [show upper Y+1 = 9*Y by unfold upper; omega, show upper b+1 = 9*b by unfold upper; omega]
    exact near.mul_left _
  have lower := (center_depth first long1 near (by omega)).2
  have higher := (center_depth second long2 upperNear (by unfold upper; omega)).2
  have cost := residual_clock s first second long1 long2 hit
  omega

/-- For an ordinary two-link comparison through any common label, only
the difference of its two clocks is charged when the links are aligned. -/
theorem intermediary_clock {k m l h Y C D E F i j a b Z : ℕ}
    (first : Return k m Y C D) (second : Return l h (upper Y) E F)
    (long1 : m+21 ≤ k) (long2 : h+21 ≤ l)
    (left : T^[i] (upper D) = T^[a] Z) (right : T^[b] Z = T^[j] (upper F)) :
    min k l ≤ max (i+(b-a)) (j+(a-b))+2 := by
  apply residual_clock Shape.meeting first second long1 long2
  simp only [Holds, Shape.left, Shape.right, Shape.addLeft, Shape.addRight, one_mul, add_zero]
  calc
    _ = T^[b-a] (T^[i] (upper D)) := by rw [← iterate_add_apply, Nat.add_comm]
    _ = T^[b-a] (T^[a] Z) := by rw [left]
    _ = T^[a-b] (T^[b] Z) := by
      rw [← iterate_add_apply, ← iterate_add_apply, show b-a+a = a-b+b by omega]
    _ = T^[a-b] (T^[j] (upper F)) := by rw [right]
    _ = _ := by rw [← iterate_add_apply, Nat.add_comm]

open OriginalPositiveCenterTwoDonors (Donors)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)

/-- Near either positive center, a single choice of donor clocks works on
cofinally many genuine terminals and rules out all three residual shapes
up to the prescribed independent post-clocks. -/
theorem cofinal (d k₀ r H b delay N : ℕ) (deep : 244 ≤ d) (sector : b = 1 ∨ b = 19) :
    ∃ k m l h : ℕ, ∀ L, ∃ w>L, Odd w ∧ ∃ B C₀ Z Y A D C E,
      L<B ∧ ExactChain d k₀ w B C₀ Z ∧ Apart B (delay+max (3*k+m) (3*l+h)+52) ∧
      TerminalRun r Z Y ∧ L<Y ∧ L<A ∧ L<C ∧ Y ≡ b [MOD 3^H] ∧
      Donors k m l h Y A D C E ∧
      ∀ i≤N, ∀ j≤N, ∀ s : Shape, ¬ Holds s (T^[i] (upper D)) (T^[j] (upper E)) := by
  obtain ⟨m, mb, pick⟩ := OriginalPositiveCenterTwoDonors.cofinal d k₀ r H b delay N (N+H) deep sector
  obtain ⟨h, hb, more⟩ := pick (m+21) (le_refl _)
  obtain ⟨a, _, near, build⟩ := more (h+24) (le_refl _)
  refine ⟨m+21, m, h+24, h, ?_⟩
  intro L
  obtain ⟨w, big, odd, B, C₀, Z, Y, A, D, C, E, large, _, _, start, late, run, ly, la, lc,
      phase, donors, _, _⟩ := build L
  have kept := (phase.of_dvd (pow_dvd_pow 3 (show H ≤ 3*(h+24) by omega))).trans near
  refine ⟨w, big, odd, B, C₀, Z, Y, A, D, C, E, large, start, late, run, ly, la, lc, kept,
    donors, ?_⟩
  intro i hi j hj s hit
  have bound := residual_clock s donors.lower donors.upper_donor (le_refl _) (by omega) hit
  omega

#print axioms clock_divisor
#print axioms height_separation
#print axioms residual_clock
#print axioms near_center_clock
#print axioms intermediary_clock
#print axioms cofinal
end CollatzConjecture.OriginalTwoDonorResidualClocks
