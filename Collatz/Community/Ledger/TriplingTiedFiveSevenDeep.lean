import Collatz.Community.Ledger.TriplingTiedFiveSevenLink
import Collatz.Community.Ledger.TriplingTiedDepthZeroFrontier

/-!
# The blocked families of tied widths five and seven are deep dyadic classes

`TriplingTiedFiveSevenLink.common_link` reduces the tied comparison at the parent
`B = 3 + 32*a` to one right-arm label on the family `blocked B (1+9*a)`. For the
induction weight `shallowAdaptiveTriplingWeight` that family is explicit.

* Width five (`a` odd), `C = 1+9*a`: `C ≡ 0` or `C ≡ -8` modulo `2^40`.
* Width seven (`a = 4*t`, `t` odd), `D = 1+27*t = (3*C+1)/4`: `2^36 ∣ D` or `D ≡ -8`
  modulo `2^40`.

Outside these classes the gate `C` (or `D`) is uncharged and lies below `B`, so it is
never blocked. Admission (`B ≡ 1 mod 9`) forces `C ≡ 46 mod 81` (and `D ≡ 55 mod 81`),
which rules out both ternary charges. The theorems `widthStep_five_of_deep` and
`widthStep_seven_of_deep` restate `WidthStep 5` and `WidthStep 7` as the right-arm label on
these classes only, keeping every hypothesis of the width step.
-/

namespace CollatzConjecture.TriplingTiedFiveSevenDeep
open TriplingTiedFiveSevenLink

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m x y : ℕ} (e : shortcutStep^[m] x = y) : P x ↔ P y := by
  subst y
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; exact (hp x).trans ih

private theorem rawExt {c : ℕ} (h8192 : c % 8192 ≠ 2031) (h16 : c % 16 ≠ 1)
    (t1 : c % 4782969 ≠ 1) (t2 : c % 4782969 ≠ 4782952)
    (d1 : c % 1099511627776 ≠ 1099511627759) (d2 : c % 1099511627776 ≠ 1099511627768)
    (d3 : c % 1099511627776 ≠ 1099511627775) (d4 : c % 1099511627776 ≠ 0) :
    extendedTriplingWeight c = c := by
  simp [extendedTriplingWeight, h8192, h16, t1, t2, d1, d2, d3, d4]

/-- A residue modulo `M` is excluded by its residue modulo a divisor `d`. -/
private theorem avoid {c M r d : ℕ} (div : d ∣ M) (diff : c % d ≠ r % d) : c % M ≠ r :=
  fun e => diff ((Nat.mod_mod_of_dvd c div).symm.trans (congrArg (· % d) e))

private theorem rankB (B : ℕ) : B ≤ shallowAdaptiveTriplingWeight B :=
  (extendedTriplingWeight_ge B).trans (shallowAdaptiveTriplingWeight_compatible.1 B)

/-- An even gate that is `46` or `55` modulo `81` and neither `0` nor `-8` modulo `2^40` is light. -/
private theorem lightEven {c : ℕ} (even : c % 2 = 0) (tern : c % 81 = 46 ∨ c % 81 = 55)
    (h0 : c % 1099511627776 ≠ 0) (h8 : c % 1099511627776 ≠ 1099511627768) :
    shallowAdaptiveTriplingWeight c ≤ c := by
  have raw : extendedTriplingWeight c = c :=
    rawExt (avoid (d := 2) (by decide) (by rw [even]; decide))
      (avoid (d := 2) (by decide) (by rw [even]; decide))
      (avoid (d := 81) (by decide) (by rcases tern with h | h <;> rw [h] <;> decide))
      (avoid (d := 81) (by decide) (by rcases tern with h | h <;> rw [h] <;> decide))
      (avoid (d := 2) (by decide) (by rw [even]; decide)) h8
      (avoid (d := 2) (by decide) (by rw [even]; decide)) h0
  exact shallowAdaptiveTriplingWeight_compatible.2.2 c raw
    (.inl (avoid (d := 2) (by decide) (by rw [even]; decide)))
    (avoid (d := 2) (by decide) (by rw [even]; decide))

/-- An odd gate `5` or `13` modulo `16`, `46` modulo `81`, without the deep lower charge and
off the free phase, has weight equal to itself. -/
private theorem lightOdd {c : ℕ} (bin : c % 16 = 5 ∨ c % 16 = 13) (tern : c % 81 = 46)
    (short : ¬ 274877906944 ∣ 3*c+1) (phase : ¬ TriplingFreePhaseBase c) :
    shallowAdaptiveTriplingWeight c = c := by
  have b16 {r : ℕ} (hr : r % 16 ≠ 5 ∧ r % 16 ≠ 13) : c % 16 ≠ r % 16 := by
    rcases bin with h | h <;> rw [h] <;> omega
  have raw : extendedTriplingWeight c = c :=
    rawExt (avoid (d := 16) (by decide) (b16 (by decide)))
      (by rcases bin with h | h <;> rw [h] <;> decide)
      (avoid (d := 81) (by decide) (by rw [tern]; decide))
      (avoid (d := 81) (by decide) (by rw [tern]; decide))
      (avoid (d := 16) (by decide) (b16 (by decide)))
      (avoid (d := 16) (by decide) (b16 (by decide)))
      (avoid (d := 16) (by decide) (b16 (by decide)))
      (avoid (d := 16) (by decide) (b16 (by decide)))
  unfold shallowAdaptiveTriplingWeight deepAdaptiveTriplingWeight adaptiveTriplingWeight
  rw [if_neg (by rcases bin with h | h <;> rw [h] <;> decide), if_neg short,
    if_neg (by rintro (h | h); exact phase h; exact avoid (d := 16) (by decide) (b16 (by decide)) h),
    raw]

/-- Width five: a blocked gate `C = 1+9*a` is `0` or `-8` modulo `2^40`. -/
theorem five_deep (a : ℕ) (ha : Odd a) (adm : (3+32*a) % 9 = 1)
    (block : blocked (3+32*a) (1+9*a)) :
    (1+9*a) % 1099511627776 = 0 ∨ (1+9*a) % 1099511627776 = 1099511627768 := by
  by_contra h
  rw [not_or] at h
  obtain ⟨j, hj⟩ := ha
  have even : (1+9*a) % 2 = 0 := by omega
  have tern : (1+9*a) % 81 = 46 := by omega
  have light := lightEven even (.inl tern) h.1 h.2
  have pay := block.1
  have rB := rankB (3+32*a)
  have lt : 1+9*a < 3+32*a := by omega
  clear h block even tern adm
  omega

private theorem sevenFacts (t : ℕ) (ht : Odd t) (adm : (3+32*(4*t)) % 9 = 1) :
    ((1+9*(4*t)) % 16 = 5 ∨ (1+9*(4*t)) % 16 = 13) ∧ (1+9*(4*t)) % 81 = 46 ∧
    (1+27*t) % 2 = 0 ∧ (1+27*t) % 81 = 55 ∧
    1+27*t < 3+32*(4*t) ∧ 1+9*(4*t) < 3+32*(4*t) := by
  obtain ⟨j, hj⟩ := ht
  subst hj
  omega

/-- Width seven: a blocked parent has `D = 1+27*t` divisible by `2^36` or `-8` modulo `2^40`. -/
theorem seven_deep (t : ℕ) (ht : Odd t) (adm : (3+32*(4*t)) % 9 = 1)
    (block : blocked (3+32*(4*t)) (1+9*(4*t))) :
    (1+27*t) % 68719476736 = 0 ∨ (1+27*t) % 1099511627776 = 1099511627768 := by
  obtain ⟨bin, ternC, evenD, ternD, lt1, lt2⟩ := sevenFacts t ht adm
  have E : 3*(1+9*(4*t))+1 = 4*(1+27*t) := by ring
  have rB := rankB (3+32*(4*t))
  obtain ⟨payC, payD⟩ := block
  by_contra h
  rw [not_or] at h
  obtain ⟨h0, h8⟩ := h
  by_cases phase : TriplingFreePhaseBase (1+9*(4*t))
  · have fee := payD phase
    rw [E, Nat.mul_div_right _ (by decide)] at fee
    have z40 : (1+27*t) % 1099511627776 ≠ 0 :=
      avoid (d := 68719476736) (by decide) (by rw [Nat.zero_mod]; exact h0)
    have light := lightEven evenD (.inr ternD) z40 h8
    clear h0 h8 z40 payC payD E phase bin ternC evenD ternD adm ht
    omega
  · have short : ¬ 274877906944 ∣ 3*(1+9*(4*t))+1 := by
      rw [E, show (274877906944 : ℕ) = 4*68719476736 by norm_num,
        Nat.mul_dvd_mul_iff_left (by norm_num)]
      exact fun d => h0 (Nat.mod_eq_zero_of_dvd d)
    have wc := lightOdd bin ternC short phase
    clear h0 h8 short payD E phase bin ternC evenD ternD adm ht
    omega

/-- Width five reduced to the right-arm label on the two deep classes. -/
theorem five_of_deep {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a : ℕ) (ha : Odd a) (adm : (3+32*a) % 9 = 1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+32*a))
    (deep : ((1+9*a) % 1099511627776 = 0 ∨ (1+9*a) % 1099511627776 = 1099511627768) →
      (P (9*(1+9*a)-1) ↔ P 1)) :
    P (3+32*a) ↔ P (9*(3+32*a)-1) := by
  have link := common_link hp a (.inl ha) adm below
  dsimp only at link
  rw [show 2+9*a-1 = 1+9*a by omega, show 9*(2+9*a)-10 = 9*(1+9*a)-1 by omega] at link
  exact link.mpr fun block => deep (five_deep a ha adm block)

/-- Width seven reduced to the right-arm label `P (3*D-1)` on the two deep classes of `D`. -/
theorem seven_of_deep {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (ht : Odd t) (adm : (3+128*t) % 9 = 1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+128*t))
    (deep : ((1+27*t) % 68719476736 = 0 ∨ (1+27*t) % 1099511627776 = 1099511627768) →
      (P (3*(1+27*t)-1) ↔ P 1)) :
    P (3+128*t) ↔ P (9*(3+128*t)-1) := by
  have eB : 3+32*(4*t) = 3+128*t := by ring
  have link := common_link hp (4*t) (.inr ⟨t, rfl, ht⟩) (by rw [eB]; exact adm)
    (by rw [eB]; exact below)
  dsimp only at link
  have four : 9*(2+9*(4*t))-10 = 4*(3*(1+27*t)-1) := by omega
  rw [eB, four] at link
  have half : P (4*(3*(1+27*t)-1)) ↔ P (3*(1+27*t)-1) :=
    label hp (shortcutFork_halvings 2 (3*(1+27*t)-1))
  refine link.mpr fun block => half.trans (deep ?_)
  rw [show 2+9*(4*t)-1 = 1+9*(4*t) by omega] at block
  exact seven_deep t ht (by rw [eB]; exact adm) (by rw [eB]; exact block)

private theorem hpR (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

open TriplingTiedDepthZeroFrontier in
/-- `WidthStep 5` follows from the right-arm label on the two deep classes alone. -/
theorem widthStep_five_of_deep
    (deep : ∀ a : ℕ, Odd a → (3+32*a) % 9 = 1 → ¬ TriplingShallowAdaptiveCovered (3+32*a) →
      TriplingJointReturnRemaining (3+32*a) →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne (3+32*a) →
      ((1+9*a) % 1099511627776 = 0 ∨ (1+9*a) % 1099511627776 = 1099511627768) →
      (ReachesOne (9*(1+9*a)-1) ↔ ReachesOne 1)) :
    WidthStep 5 := by
  intro t ht _
  show (3+32*t) % 9 = 1 → ¬ TriplingShallowAdaptiveCovered (3+32*t) →
    TriplingJointReturnRemaining (3+32*t) →
    TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne (3+32*t) →
    (ReachesOne (3+32*t) ↔ ReachesOne (9*(3+32*t)-1))
  intro adm cov rem below
  exact five_of_deep hpR t ht adm below (deep t ht adm cov rem below)

open TriplingTiedDepthZeroFrontier in
/-- `WidthStep 7` follows from the right-arm label `R (3*D-1)` on the two deep classes alone. -/
theorem widthStep_seven_of_deep
    (deep : ∀ t : ℕ, Odd t → (3+128*t) % 9 = 1 → ¬ TriplingShallowAdaptiveCovered (3+128*t) →
      TriplingJointReturnRemaining (3+128*t) →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne (3+128*t) →
      ((1+27*t) % 68719476736 = 0 ∨ (1+27*t) % 1099511627776 = 1099511627768) →
      (ReachesOne (3*(1+27*t)-1) ↔ ReachesOne 1)) :
    WidthStep 7 := by
  intro t ht _
  show (3+128*t) % 9 = 1 → ¬ TriplingShallowAdaptiveCovered (3+128*t) →
    TriplingJointReturnRemaining (3+128*t) →
    TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne (3+128*t) →
    (ReachesOne (3+128*t) ↔ ReachesOne (9*(3+128*t)-1))
  intro adm cov rem below
  exact seven_of_deep hpR t ht adm below (deep t ht adm cov rem below)

#print axioms five_deep
#print axioms seven_deep
#print axioms five_of_deep
#print axioms seven_of_deep
#print axioms widthStep_five_of_deep
#print axioms widthStep_seven_of_deep

end CollatzConjecture.TriplingTiedFiveSevenDeep
