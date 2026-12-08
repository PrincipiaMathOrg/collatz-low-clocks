import Collatz.Community.Ledger.TriplingClockSeventeenDepthZero
import Collatz.Community.Ledger.TriplingClock17MiddleFivePhaseTwo
import Collatz.Community.Ledger.TriplingClockSeventeenPhaseThree
import Collatz.Community.Ledger.TriplingThirtyEightClockBands
import Collatz.Ledger.TriplingFiniteUpperComplement

/-!
# The complete comparison at upper clock 17
For positive depths, the phase d+2 uses ordinary interval donors through depth 14,
five fixed progressions through depth 19, and the signed donor above that.
The phase d+3 uses interval donors through depth nine, then funds the signed
donor with one comparison or one of two exceptional routes. Depth zero has
its own comparison on each full admitted progression.
-/
namespace CollatzConjecture.TriplingWholeClockSeventeen

open Function TriplingAffineRoute TriplingDescentWords

/- The following thirteen-word cover and physical depth-20 reduction reproduce
Anton Shakov's public `Collatz.Ledger.TriplingClockSeventeenInterval` proof,
using the original-parent budget checker on each leaf. -/
private def intervalWord (s : String) : Tree := .leaf (s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)

private def route1 := intervalWord "DIDIDGOHOHHORH"
private def route2 := intervalWord "DIDDDDGOOOOHHHHHHOHHIDIDDIRH"
private def route3 := intervalWord "DIDR"
private def route4 := intervalWord "DDDIIDGOHHIDIIGHOHOHHHOHHHHI"
private def route5 := intervalWord "DIDIIDIII"
private def route6 := intervalWord "DIDIII"
private def route7 := intervalWord "DDDIDGOHOOHHOHHHHHHI"
private def route8 := intervalWord "DIDIDDDDGOOOOHHHOOOHHHHOOOOHHIDIIIIDIDIDDDDIIDIRHOHHHOHH"
private def route9 := intervalWord "DIDDDIDGOHOOHHHOHHOOHHIDIDDIRH"
private def route10 := intervalWord "DIDDGOOHHHOOOOHODDIIIIDDIDROOHHHHHHI"
private def route11 := intervalWord "ODDIDDDDIIDDDIIDIRHOHHHOHOH"
private def route12 := intervalWord "OODDDDIDIDROOHODDIRHOOHHH"
private def route13 := intervalWord "DIDDDIDIDGOHOHHHHHHHH"

private def deepTransferTree : Tree :=
  .three
    (.three
      (.three
        route1
        route2
        (.three route1 route3 route1))
      (.three
        route2
        (.three route4 route5 route4)
        route2)
      route6)
    (.three
      route7
      (.three route7 route7 route8)
      (.three
        (.three route7 route7 route9)
        route7
        route7))
    (.three
      (.three
        (.three
          route10
          route10
          (.three
            route10
            route10
            (.three
              route10
              (.three
                route10
                route10
                (.three
                  (.three route10 route11 route11)
                  route11
                  route10))
              route10)))
        route10
        route10)
      route10
      (.three
        route10
        route10
        (.three route12 route13 route12)))

private def deepTransferCheck (a s _ : ℕ) (w : List ℕ) : Bool :=
  TriplingOriginalBudgetIntervalRoute.checkBudgetRoute a s 32 38 w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem deepTransferVerified :
    accepts deepTransferCheck 0 deepTransferTree 229375 294912 = true := by
  decide +kernel

/-- The given progression has a fixed light-route cover at budget 32 times
the site, letting the ranked interval apply under the original parent. -/
private theorem deepIntervalTransfer {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) {b j : ℕ}
    (hbelow : TriplingAgreementBelowWith W P b)
    (hbudget : 32 * (229375 + 294912 * j) ≤ W b) :
    P (229375 + 294912 * j) ↔ P 1 := by
  obtain ⟨a, s, k, w, hrepr, pass⟩ :=
    covers_tree deepTransferTree 229375 294912 j deepTransferVerified
  change TriplingOriginalBudgetIntervalRoute.checkBudgetRoute a s 32 38 w = true at pass
  rw [hrepr] at hbudget ⊢
  obtain ⟨y, hy, hprice, hlabels⟩ :=
    TriplingOriginalBudgetIntervalRoute.interval_route_sound_of_budget hp hW pass k hbudget hbelow
  exact hlabels.trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hy (hprice.trans_le hbudget))

private theorem deepIntervalLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Every admissible clock-17 base in phase d+2 at depth at least 20
has both labels in the original parent interval via the shared word. -/
private theorem deepPhaseTwo {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) {b d u v : ℕ} (hd : 20 ≤ d)
    (hb : b = 2 ^ d * u) (hb9 : b % 9 = 1) (hu : 0 < u) (hv : Odd v)
    (hshape : 3 ^ (d + 2) * u = 1 + 2 ^ 17 * v)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  let h := d - 5
  let n := 2 ^ h * u - 1
  have hpositive : 0 < 2 ^ h * u := Nat.mul_pos (by positivity) hu
  have hb32 : b = 32 * (n + 1) := by
    dsimp only [n]
    rw [Nat.sub_add_cancel hpositive, hb, show d = h + 5 by dsimp only [h]; omega, pow_add]
    norm_num
    ring
  have hraw : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hn9 : n % 9 = 1 := by rw [hb32] at hb9; omega
  have hdiv : 32768 ∣ n + 1 := by
    dsimp only [n]
    rw [Nat.sub_add_cancel hpositive]
    refine dvd_mul_of_dvd_left ?_ u
    exact pow_dvd_pow 2 (show 15 ≤ h by dsimp only [h]; omega)
  obtain ⟨j, hj⟩ := hdiv
  have hrepr : n = 229375 + 294912 * (j / 9) := by
    clear * - hj hn9
    omega
  have hc : P n ↔ P 1 := by
    rw [hrepr]
    exact deepIntervalTransfer hp hW hbelow
      ((show 32 * (229375 + 294912 * (j / 9)) ≤ b by omega).trans hraw)
  have hs : 3 ^ (h + 7) * u = 1 + 2 ^ 17 * v := by
    rw [show h + 7 = d + 2 by dsimp only [h]; omega]
    exact hshape
  have hv1 := (TriplingOriginalBudgetIntervalRoute.donor_label hp hu hv hs).symm.trans hc
  have hu1 : P u ↔ P 1 := by
    apply TriplingInitialInterval38.initial_interval hp hW hbelow hu
    apply lt_of_lt_of_le _ hraw
    rw [hb]
    apply Nat.mul_lt_mul_of_pos_right _ hu
    exact lt_of_lt_of_le (by decide : 38 < (2 : ℕ) ^ 20)
      (Nat.pow_le_pow_right (by decide) hd)
  have hleft : P b ↔ P u := by rw [hb]; exact deepIntervalLabel hp (shortcutFork_halvings d u)
  have hright : P (9 * b - 1) ↔ P v := by
    rw [hb]
    exact triplingUpperHalving_upperLabel hp hu (by decide) (Or.inl rfl) hshape
  exact hleft.trans (hu1.trans (hv1.symm.trans hright.symm))

/-- Every admitted parent at clock 17, both possible phases and every odd cofactor,
under the original lower-weight induction hypothesis. -/
theorem triplingAgreementEntireUpperClockSeventeen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : d≤39) (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^17*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  by_cases hzero : d=0
  · subst d
    simp only [pow_zero,one_mul,Nat.zero_add] at adm below phase ⊢
    exact TriplingClockSeventeenDepthZero.triplingClockSeventeenDepthZeroBothPhysicalPhases
      hp hw phase adm hv physical below
  have small (cap : 38*3^D≤2^(d+17)) := 
    TriplingThirtyEightClockBands.triplingThirtyEightIntervalAgreementAcrossUpperClockBands
      hp hw (by omega : 1≤d) (by decide : 2≤17) phase
      (Or.inr (Or.inr ⟨le_rfl, by decide⟩)) cap hv physical below
  rcases phase with phase|phase
  · subst D
    by_cases low : d≤14
    · have costs : ∀ i : Fin 15, 38*3^(i.val+2)≤2^(i.val+17) := by decide +kernel
      exact small (costs ⟨d,by omega⟩)
    by_cases middle : d≤19
    · exact TriplingClockSeventeenMiddlePhaseTwo.triplingClock17MiddleFiveDepths15To19PhaseTwoPhysicalAgreement
        hp hw (by omega) middle adm hv physical below
    have hu : 0<u := by
      by_contra! h
      rw [show u=0 by omega, mul_zero] at physical
      omega
    exact deepPhaseTwo hp hw (by omega) rfl adm hu hv physical below
  · subst D
    by_cases low : d≤9
    · have costs : ∀ i : Fin 10, 38*3^(i.val+3)≤2^(i.val+17) := by decide +kernel
      exact small (costs ⟨d,by omega⟩)
    exact TriplingClockSeventeenPhaseThree.triplingClockSeventeenEntirePhaseThreeAtDepthsTenThroughFortyFive
      hp hw (by omega) (by omega) rfl adm hv physical below

/-- Directly accepts the witness used by the joint-return induction. -/
theorem triplingFiniteUpperAgreementAtEntireClockSeventeen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b d u v : ℕ} (params : TriplingFiniteUpperParameters b d u 17 v)
    (admitted : b%9=1) (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  have phase : triplingFiniteUpperPhase d u = d+2 ∨ triplingFiniteUpperPhase d u = d+3 := by
    unfold triplingFiniteUpperPhase
    split <;> simp
  rw [params.base] at admitted below ⊢
  exact triplingAgreementEntireUpperClockSeventeen hp hw params.depth_le phase admitted
    params.odd_v params.upper below

#print axioms triplingAgreementEntireUpperClockSeventeen
#print axioms triplingFiniteUpperAgreementAtEntireClockSeventeen
end CollatzConjecture.TriplingWholeClockSeventeen
