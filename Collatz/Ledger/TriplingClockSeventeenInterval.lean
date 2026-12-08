import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function
open TriplingAffineRoute TriplingDescentWords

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
  checkIntervalRoute a s 32 38 w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem deepTransferVerified :
    accepts deepTransferCheck 0 deepTransferTree 229375 294912 = true := by
  decide +kernel

/-- The given progression has a fixed light-route cover at budget 32 times
the site, letting the ranked interval apply under the original parent. -/
theorem triplingDeepIntervalTransfer {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) {b j : ℕ}
    (hbelow : TriplingAgreementBelowWith W P b)
    (hbudget : 32 * (229375 + 294912 * j) ≤ W b) :
    P (229375 + 294912 * j) ↔ P 1 := by
  obtain ⟨a, s, k, w, hrepr, pass⟩ :=
    covers_tree deepTransferTree 229375 294912 j deepTransferVerified
  change checkIntervalRoute a s 32 38 w = true at pass
  rw [hrepr] at hbudget ⊢
  obtain ⟨y, hy, hprice, hlabels⟩ :=
    interval_route_sound_of_budget hp hW pass k hbudget hbelow
  exact hlabels.trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hy (hprice.trans_le hbudget))

private theorem deepIntervalLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

set_option maxHeartbeats 2000000 in
/-- The shared clock-17 word replays an 18-step affine lift from the
signed endpoint reached by the ordinary odd run. -/
theorem triplingClockSeventeen_donorLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {h u v : ℕ} (hu : 0 < u) (hv : Odd v)
    (hshape : 3 ^ (h + 7) * u = 1 + 2 ^ 17 * v) :
    P (2 ^ h * u - 1) ↔ P v := by
  let A := 3 ^ h * u
  let Y := A - 1
  let X := shortcutStep v
  have hA : 0 < A := Nat.mul_pos (by positivity) hu
  have hscale : 2187 * A = 1 + 131072 * v := by
    rw [show 2187 * A = 3 ^ (h + 7) * u by dsimp only [A]; rw [pow_add]; norm_num; ring]
    exact hshape
  have hv2 := Nat.odd_iff.mp hv
  have hX : 2 * X = 3 * v + 1 := by
    change 2 * shortcutStep v = 3 * v + 1
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    clear * - hv2
    omega
  have hYX : 262144 * X = 6561 * Y + 137630 := by
    dsimp only [Y]
    clear * - hA hX hscale
    omega
  have hm : Nat.ModEq 262144 (6561 * Y) (6561 * 7970) := by
    change (6561 * Y) % 262144 = (6561 * 7970) % 262144
    clear * - hYX
    omega
  have hmod : Y % 262144 = 7970 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 262144 6561) hm
  let j := Y / 262144
  have hy : Y = 7970 + 2 ^ 18 * j := by dsimp only [j]; clear * - hmod; omega
  have hx : X = 200 + 6561 * j := by clear * - hYX hy; omega
  have hstep : shortcutStep^[18] Y = X := by
    rw [hy, shortcutIterate_add_pow, show shortcutStep^[18] 7970 = 200 by decide,
      show shortcutSlope 18 7970 = 6561 by decide, hx]
  have hfirst : shortcutStep^[h] (2 ^ h * u - 1) = Y := adaptive_odd_shift h u hu
  exact (deepIntervalLabel hp hfirst).trans ((deepIntervalLabel hp hstep).trans (hp v).symm)

/-- Every admissible clock-17 base in phase d+2 at depth at least 20
has both labels in the original parent interval via the shared word. -/
theorem triplingAgreement_of_clockSeventeenDeepInterval {P : ℕ → Prop}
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
    exact triplingDeepIntervalTransfer hp hW hbelow
      ((show 32 * (229375 + 294912 * (j / 9)) ≤ b by omega).trans hraw)
  have hs : 3 ^ (h + 7) * u = 1 + 2 ^ 17 * v := by
    rw [show h + 7 = d + 2 by dsimp only [h]; omega]
    exact hshape
  have hv1 := (triplingClockSeventeen_donorLabel hp hu hv hs).symm.trans hc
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

#print axioms triplingDeepIntervalTransfer
#print axioms triplingClockSeventeen_donorLabel
#print axioms triplingAgreement_of_clockSeventeenDeepInterval

end CollatzConjecture
