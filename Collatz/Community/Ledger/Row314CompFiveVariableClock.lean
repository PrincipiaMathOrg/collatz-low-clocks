import Collatz.Community.Ledger.Row314CommonRank

/-! Row 314 companion five: the variable-clock physically smaller family of note n-1e8079b14a.
For `h = 679+2048*s` the caller `B = 82+288*h` meets the live row-314 helper
`C = 82+288*(143+432*s)` (`128*C = 27*B-70`, so `4*C < B`) on the lower arm at clocks 11/4
for every `s`. On the upper arm `T^16(9B-1) = 3Y+2` and `T^9(9C-1) = Y` with
`Y = 58756+177147*s`. If `Y+1 = 2^a*u` with `3^a*u ≡ 3 mod 4`, then after `a` odd steps the
twin orbits are `3x+2, x` with `x ≡ 2 mod 4`. They merge two steps later, so the upper
clocks are `a+18` and `a+11`. For every `a` a full residue class of `s` modulo `2^(a+2)`
satisfies the hypothesis. The `a = 1` instance is rajagopalnagarajan's fixed-clock case. -/

namespace CollatzConjecture.Row314CompFiveVariableClock

open Row314SmallerTransfers
open ThreeRow224Price (Live)
open private donorLive from Collatz.Community.Ledger.Row314SmallerTransfers
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left,right,head,rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3*n+1)/2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n/2 := by
  simp [shortcutStep, Nat.even_iff, h]

/-- `a` odd steps from `2^a*u-1`, run in parallel with the twin `3x+2`, using
`T(3x+2) = 3*T(x)+2` for odd `x`. -/
theorem twin : ∀ a u : ℕ, 0 < u →
    shortcutStep^[a] (2^a*u-1) = 3^a*u-1 ∧
    shortcutStep^[a] (3*(2^a*u-1)+2) = 3*(3^a*u-1)+2
  | 0, u, _ => by simp
  | a+1, u, hu => by
    obtain ⟨ih1, ih2⟩ := twin a (3*u) (by omega)
    have hm : 0 < 2^a*u := Nat.mul_pos (by positivity) hu
    have e2 : 2^(a+1)*u = 2*(2^a*u) := by ring
    have e3 : 3^(a+1)*u = 3^a*(3*u) := by ring
    have e4 : 2^a*(3*u) = 3*(2^a*u) := by ring
    rw [e4] at ih1 ih2
    rw [e2, e3, Function.iterate_succ_apply, Function.iterate_succ_apply]
    generalize 2^a*u = m at hm ih1 ih2 ⊢
    constructor
    · rw [step_odd (by omega), show (3*(2*m-1)+1)/2 = 3*m-1 by omega]; exact ih1
    · rw [step_odd (by omega), show (3*(3*(2*m-1)+2)+1)/2 = 3*(3*m-1)+2 by omega]; exact ih2

/-- The two-step merge of the twins at `x ≡ 2 mod 4`. -/
theorem merge {x : ℕ} (hx : x % 4 = 2) :
    shortcutStep^[2] (3*x+2) = shortcutStep^[2] x := by
  have a1 : shortcutStep (3*x+2) = (3*x+2)/2 := step_even (by omega)
  have a2 : shortcutStep ((3*x+2)/2) = (3*x+2)/4 := by rw [step_even (by omega)]; omega
  have b1 : shortcutStep x = x/2 := step_even (by omega)
  have b2 : shortcutStep (x/2) = (3*x+2)/4 := by rw [step_odd (by omega)]; omega
  show shortcutStep (shortcutStep (3*x+2)) = shortcutStep (shortcutStep x)
  rw [a1, a2, b1, b2]

theorem lower (s : ℕ) :
    shortcutStep^[11] (82+288*(679+2048*s)) = shortcutStep^[4] (82+288*(143+432*s)) := by
  let a : TriplingLowerAffineForm := ⟨195634,589824⟩
  let c : TriplingLowerAffineForm := ⟨41266,124416⟩
  have ea : 82+288*(679+2048*s) = a.value s := by
    dsimp [a,TriplingLowerAffineForm.value]; omega
  have ec : 82+288*(143+432*s) = c.value s := by
    dsimp [c,TriplingLowerAffineForm.value]; omega
  rw [ea, ec]
  exact joinEq (i:=11) (j:=4) (by decide +kernel) s

theorem upperB (s : ℕ) :
    shortcutStep^[16] (9*(82+288*(679+2048*s))-1) = 3*(58756+177147*s)+2 := by
  let a : TriplingLowerAffineForm := ⟨195634,589824⟩
  let y : TriplingLowerAffineForm := ⟨176270,531441⟩
  have ea : 82+288*(679+2048*s) = a.value s := by
    dsimp [a,TriplingLowerAffineForm.value]; omega
  have ey : 3*(58756+177147*s)+2 = y.value s := by
    dsimp [y,TriplingLowerAffineForm.value]; omega
  rw [ea, ey, ← upper_value (a:=a) (by decide) s]
  exact joinEq (i:=16) (j:=0) (by decide +kernel) s

theorem upperC (s : ℕ) :
    shortcutStep^[9] (9*(82+288*(143+432*s))-1) = 58756+177147*s := by
  let c : TriplingLowerAffineForm := ⟨41266,124416⟩
  let y : TriplingLowerAffineForm := ⟨58756,177147⟩
  have ec : 82+288*(143+432*s) = c.value s := by
    dsimp [c,TriplingLowerAffineForm.value]; omega
  have ey : 58756+177147*s = y.value s := rfl
  rw [ec, ey, ← upper_value (a:=c) (by decide) s]
  exact joinEq (i:=9) (j:=0) (by decide +kernel) s

/-- The variable-clock family: lower clocks 11/4, upper clocks `a+18`/`a+11`, and `4*C < B`. -/
theorem family (s a u : ℕ) (hu : 58756+177147*s+1 = 2^a*u) (h3 : (3^a*u) % 4 = 3) :
    shortcutStep^[11] (82+288*(679+2048*s)) = shortcutStep^[4] (82+288*(143+432*s)) ∧
    shortcutStep^[a+18] (9*(82+288*(679+2048*s))-1) =
      shortcutStep^[a+11] (9*(82+288*(143+432*s))-1) ∧
    4*(82+288*(143+432*s)) < 82+288*(679+2048*s) := by
  refine ⟨lower s, ?_, by omega⟩
  have u0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | p
    · rw [mul_zero] at hu; omega
    · exact p
  obtain ⟨t1, t2⟩ := twin a u u0
  have hY : 58756+177147*s = 2^a*u-1 := by omega
  have hx : (3^a*u-1) % 4 = 2 := by omega
  rw [show a+18 = (2+a)+16 by omega, show a+11 = (2+a)+9 by omega,
    Function.iterate_add_apply shortcutStep (2+a) 16,
    Function.iterate_add_apply shortcutStep (2+a) 9, upperB, upperC, hY,
    Function.iterate_add_apply shortcutStep 2 a, Function.iterate_add_apply shortcutStep 2 a,
    t1, t2]
  exact merge hx

/-- For every clock `a`, a full residue class of `s` modulo `2^(a+2)` meets the hypothesis
of `family` (177147 is odd, so it is a unit modulo every power of two). -/
theorem residue (a : ℕ) : ∃ r < 2^(a+2), ∀ s, s % 2^(a+2) = r →
    ∃ u, 58756+177147*s+1 = 2^a*u ∧ (3^a*u) % 4 = 3 := by
  obtain ⟨v, hv4, hv⟩ : ∃ v, v < 4 ∧ (3^a*v) % 4 = 3 := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' a
    · refine ⟨3, by norm_num, ?_⟩
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod]; norm_num
    · refine ⟨1, by norm_num, ?_⟩
      rw [mul_one, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have : NeZero (2^(a+2)) := ⟨by positivity⟩
  have hcop : Nat.Coprime 177147 (2^(a+2)) := Nat.Coprime.pow_right _ (by norm_num)
  let U := ZMod.unitOfCoprime 177147 hcop
  let Ui : ZMod (2^(a+2)) := ((U⁻¹ : (ZMod (2^(a+2)))ˣ) : ZMod (2^(a+2)))
  let X : ZMod (2^(a+2)) := ((2^a*v : ℕ) : ZMod (2^(a+2)))
  let z : ZMod (2^(a+2)) := (X - 58757) * Ui
  have hU : (177147 : ZMod (2^(a+2))) * Ui = 1 := by
    have h := U.mul_inv
    rw [ZMod.coe_unitOfCoprime] at h
    exact_mod_cast h
  have hz : (177147 : ZMod (2^(a+2))) * z = X - 58757 := by
    calc (177147 : ZMod (2^(a+2))) * z = (X - 58757) * (177147 * Ui) := by ring
      _ = X - 58757 := by rw [hU, mul_one]
  refine ⟨z.val, ZMod.val_lt z, fun s hs => ?_⟩
  have hs' : ((s : ℕ) : ZMod (2^(a+2))) = z := by
    rw [← ZMod.natCast_mod, hs, ZMod.natCast_zmod_val]
  have hcast : ((58756+177147*s+1 : ℕ) : ZMod (2^(a+2))) = X := by
    push_cast
    rw [hs', hz]
    ring
  have hlt : 2^a*v < 2^(a+2) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_eq hv4 (by norm_num)) (by positivity)
  have hmod : (58756+177147*s+1) % 2^(a+2) = 2^a*v := by
    have h := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h
    exact h
  have hm4 : 2^(a+2) = 2^a*4 := by rw [pow_add]; norm_num
  refine ⟨4*((58756+177147*s+1) / 2^(a+2)) + v, ?_, ?_⟩
  · have h := Nat.div_add_mod (58756+177147*s+1) (2^(a+2))
    rw [hmod] at h
    calc 58756+177147*s+1 = 2^(a+2) * ((58756+177147*s+1) / 2^(a+2)) + 2^a*v := h.symm
      _ = 2^a*(4*((58756+177147*s+1) / 2^(a+2)) + v) := by rw [hm4]; ring
  · rw [show 3^a*(4*((58756+177147*s+1) / 2^(a+2)) + v) =
        3^a*v + 4*(3^a*((58756+177147*s+1) / 2^(a+2))) by ring,
      Nat.add_mul_mod_self_left]
    exact hv

/-- Every clock `a` has a full residue class of `s` mod `2^(a+2)` on which the family holds. -/
theorem family_residue (a : ℕ) : ∃ r < 2^(a+2), ∀ s, s % 2^(a+2) = r →
    shortcutStep^[11] (82+288*(679+2048*s)) = shortcutStep^[4] (82+288*(143+432*s)) ∧
    shortcutStep^[a+18] (9*(82+288*(679+2048*s))-1) =
      shortcutStep^[a+11] (9*(82+288*(143+432*s))-1) ∧
    4*(82+288*(143+432*s)) < 82+288*(679+2048*s) := by
  obtain ⟨r, hr, hall⟩ := residue a
  refine ⟨r, hr, fun s hs => ?_⟩
  obtain ⟨u, hu, h3⟩ := hall s hs
  exact family s a u hu h3

/-- The helper is a live row-314 index (own height 2, companion 5, seed valuation 7). -/
theorem helper_live (s : ℕ) : Live (82+288*(143+432*s)) :=
  donorLive (143+432*s) (by omega) (by omega) (by omega)

theorem descends (s a u : ℕ) (hu : 58756+177147*s+1 = 2^a*u) (h3 : (3^a*u) % 4 = 3) :
    Descends (82+288*(679+2048*s)) := by
  obtain ⟨lo, hi, _⟩ := family s a u hu h3
  exact ⟨82+288*(143+432*s), by omega, by omega, by omega, helper_live s,
    ⟨11,4,lo⟩, ⟨a+18,a+11,hi⟩⟩

/-- `Row314CommonRank.Paid` clause 3 at the original caller, for any rank with `W C < W B`. -/
theorem paid {W : ℕ → ℕ} (s a u : ℕ) (hu : 58756+177147*s+1 = 2^a*u) (h3 : (3^a*u) % 4 = 3)
    (order : W (82+288*(143+432*s)) < W (82+288*(679+2048*s))) :
    Row314CommonRank.Paid W (679+2048*s) := by
  obtain ⟨lo, hi, _⟩ := family s a u hu h3
  exact Or.inr (Or.inr (Or.inl ⟨82+288*(143+432*s), by omega, by omega, order,
    ⟨11,4,lo⟩, ⟨a+18,a+11,hi⟩⟩))

/-- At any `ThreeRow314Price.weight` the order is the fee rule `fee(C)*C < fee(B)*B`. -/
theorem paid_fee {L mult : ℕ} {price : ℕ → ℕ} (s a u : ℕ)
    (hu : 58756+177147*s+1 = 2^a*u) (h3 : (3^a*u) % 4 = 3)
    (guard : Row314CommonRank.Guard (679+2048*s))
    (fee : price (82+288*(143+432*s)) * (82+288*(143+432*s)) <
      price (82+288*(679+2048*s)) * (82+288*(679+2048*s))) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (679+2048*s) := by
  have liveB : Live (82+288*(679+2048*s)) :=
    ⟨Or.inr (Or.inr ⟨679+2048*s, rfl, guard⟩), Or.inr (by omega)⟩
  apply paid s a u hu h3
  rw [ThreeRow314Price.at_open314 (helper_live s) (by omega),
    ThreeRow314Price.at_open314 liveB (by omega)]
  exact fee

/-- Companion five on both ends (equal positive fees, e.g. fee 1): the comparison is paid. -/
theorem paid_same_fee {L mult : ℕ} {price : ℕ → ℕ} (s a u : ℕ)
    (hu : 58756+177147*s+1 = 2^a*u) (h3 : (3^a*u) % 4 = 3)
    (guard : Row314CommonRank.Guard (679+2048*s))
    (le : price (82+288*(143+432*s)) ≤ price (82+288*(679+2048*s)))
    (pos : 0 < price (82+288*(679+2048*s))) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (679+2048*s) := by
  apply paid_fee s a u hu h3 guard
  calc price (82+288*(143+432*s)) * (82+288*(143+432*s))
      ≤ price (82+288*(679+2048*s)) * (82+288*(143+432*s)) := Nat.mul_le_mul_right _ le
    _ < price (82+288*(679+2048*s)) * (82+288*(679+2048*s)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) pos

#print axioms twin
#print axioms merge
#print axioms family
#print axioms residue
#print axioms family_residue
#print axioms descends
#print axioms paid
#print axioms paid_fee
#print axioms paid_same_fee
end CollatzConjecture.Row314CompFiveVariableClock
