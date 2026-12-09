import Collatz.Ledger.ExitLowLanding
import Collatz.Ledger.ShortcutCriticalFork

/-! # Low bypasses through arbitrary first contacts with a ray -/

namespace CollatzConjecture

open Function

/-- The first clock on a source path that belongs to the prescribed ray,
with its corresponding clock on the ray. -/
def FirstShortcutContact (r n s t : ℕ) : Prop :=
  shortcutStep^[s] n = shortcutStep^[t] r ∧
    ∀ i < s, ¬ ∃ j, shortcutStep^[i] n = shortcutStep^[j] r

/-- A source that hits the ray has a first contact. -/
theorem exists_firstShortcutContact {r n : ℕ}
    (hj : ∃ i j, shortcutStep^[i] n = shortcutStep^[j] r) :
    ∃ s t, FirstShortcutContact r n s t := by
  classical
  obtain ⟨t, ht⟩ := Nat.find_spec hj
  exact ⟨Nat.find hj, t, ht, fun i hi h => (not_le_of_gt hi) (Nat.find_min' hj h)⟩

/-- The future minimum on a ray is attained at an actual clock. -/
theorem exists_shortcutFutureMinimum (r t : ℕ) :
    ∃ k ≥ t, ∀ d ≥ t, shortcutStep^[k] r ≤ shortcutStep^[d] r := by
  classical
  have he : ∃ y, ∃ j ≥ t, shortcutStep^[j] r = y := ⟨shortcutStep^[t] r, t, le_rfl, rfl⟩
  obtain ⟨k, hk, hy⟩ := Nat.find_spec he
  refine ⟨k, hk, fun d hd => ?_⟩
  rw [hy]
  exact Nat.find_min' he ⟨d, hd, rfl⟩

/-- The odd ray states met by the source are precisely those whose clocks
are at or after the source's first contact. -/
theorem FirstShortcutContact.reachesTarget_odd_iff {r n s t j : ℕ}
    (hc : FirstShortcutContact r n s t) (hu : HasUnboundedOrbit r)
    (ho : Odd (shortcutStep^[j] r)) :
    reachesTarget (shortcutStep^[j] r) n ↔ t ≤ j := by
  rw [← shortcutReachesTarget_iff_reachesTarget_of_odd ho]
  constructor
  · rintro ⟨i, hi⟩
    have hsi : s ≤ i := by
      by_contra! h
      exact hc.2 i h ⟨j, hi⟩
    have he : shortcutStep^[i - s + t] r = shortcutStep^[j] r := by
      rw [iterate_add_apply, ← hc.1, ← iterate_add_apply, Nat.sub_add_cancel hsi, hi]
    have ht := injective_shortcutIterates_of_hasUnboundedOrbit hu he
    omega
  · intro ht
    exact ⟨j - t + s, by rw [iterate_add_apply, hc.1, ← iterate_add_apply, Nat.sub_add_cancel ht]⟩

/-- A successful low landing is equivalent to a low odd state occurring at
some shortcut clock. -/
theorem firstOddLanding_some_iff_low_odd_shortcut {R n : ℕ} :
    (∃ a, firstOddLanding R n = some a) ↔
      ∃ j, Odd (shortcutStep^[j] n) ∧ shortcutStep^[j] n ≤ R := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨haR, haOdd, haReach⟩ := firstOddLanding_some_spec ha
    obtain ⟨j, hj⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd haOdd).2 haReach
    exact ⟨j, hj ▸ haOdd, hj ▸ haR⟩
  · rintro ⟨j, ho, hR⟩
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
    have h : ∃ k, collatzStep^[k] n ≤ R ∧ Odd (collatzStep^[k] n) :=
      ⟨i, hi ▸ hR, hi ▸ ho⟩
    exact ⟨collatzStep^[Nat.find h] n, by classical simp [firstOddLanding, h]⟩

/-- A source of arbitrary contact depth contributes to the low-landed
bypass exactly when it has a low odd state before contact and the minimum
height from contact lies between the cutoffs. -/
theorem FirstShortcutContact.low_landed_bypass_iff {r n s t i j k R U : ℕ}
    (hc : FirstShortcutContact r n s t) (hu : HasUnboundedOrbit r)
    (hi : Odd (shortcutStep^[i] r)) (hj : Odd (shortcutStep^[j] r))
    (hR : shortcutStep^[i] r ≤ R) (hRlast : ∀ d > i, R < shortcutStep^[d] r)
    (hU : shortcutStep^[j] r ≤ U) (hUlast : ∀ d > j, U < shortcutStep^[d] r)
    (htk : t ≤ k) (hmin : ∀ d ≥ t, shortcutStep^[k] r ≤ shortcutStep^[d] r) :
    ((∃ a, firstOddLanding R n = some a) ∧
      reachesTarget (shortcutStep^[j] r) n ∧ ¬reachesTarget (shortcutStep^[i] r) n) ↔
    ((∃ d < s, Odd (shortcutStep^[d] n) ∧ shortcutStep^[d] n ≤ R) ∧
      R < shortcutStep^[k] r ∧ shortcutStep^[k] r ≤ U) := by
  have hlower : ¬t ≤ i ↔ R < shortcutStep^[k] r := by
    constructor
    · intro h
      exact hRlast k (by omega)
    · intro hm h
      exact (not_lt_of_ge ((hmin i h).trans hR)) hm
  have hupper : t ≤ j ↔ shortcutStep^[k] r ≤ U := by
    constructor
    · intro h
      exact (hmin j h).trans hU
    · intro hm
      by_contra! h
      exact (not_lt_of_ge hm) (hUlast k (by omega))
  rw [firstOddLanding_some_iff_low_odd_shortcut, hc.reachesTarget_odd_iff hu hj,
    hc.reachesTarget_odd_iff hu hi, hlower, hupper]
  constructor
  · rintro ⟨⟨d, hdOdd, hdR⟩, hU', hR'⟩
    have hds : d < s := by
      by_contra! h
      have he : shortcutStep^[d] n = shortcutStep^[d - s + t] r := by
        rw [iterate_add_apply, ← hc.1, ← iterate_add_apply, Nat.sub_add_cancel h]
      have ht := hmin (d - s + t) (by omega)
      exact (not_lt_of_ge (ht.trans (he ▸ hdR))) hR'
    exact ⟨⟨d, hds, hdOdd, hdR⟩, hR', hU'⟩
  · rintro ⟨⟨d, _, hdOdd, hdR⟩, hR', hU'⟩
    exact ⟨⟨d, hdOdd, hdR⟩, hU', hR'⟩

/-- If the ray after contact is entirely above the lower landing cutoff,
restarting at a successful landing preserves the first ray contact. -/
theorem FirstShortcutContact.restart_at_low_landing {r n s t M a : ℕ}
    (hc : FirstShortcutContact r n s t) (ha : firstOddLanding M n = some a)
    (habove : ∀ j ≥ t, M < shortcutStep^[j] r) :
    ∃ p, FirstShortcutContact r a p t := by
  obtain ⟨haM, haOdd, haReach⟩ := firstOddLanding_some_spec ha
  obtain ⟨i, hi⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd haOdd).2 haReach
  have his : i < s := by
    by_contra! hh
    have he : a = shortcutStep^[i - s + t] r := by
      rw [iterate_add_apply, ← hc.1, ← iterate_add_apply, Nat.sub_add_cancel hh, hi]
    exact (not_lt_of_ge haM) (he ▸ habove (i - s + t) (by omega))
  refine ⟨s - i, ?_, ?_⟩
  · rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel his.le]
    exact hc.1
  · intro d hd
    rw [← hi, ← iterate_add_apply]
    exact hc.2 (d + i) (by omega)

/-- The contact test counts exactly the low-landed bypasses in each finite
source sample, including sources with no contact. -/
theorem positiveStartsFraction_low_landed_bypass_eq_contacts
    {r i j R U : ℕ} (hu : HasUnboundedOrbit r)
    (hi : Odd (shortcutStep^[i] r)) (hj : Odd (shortcutStep^[j] r))
    (hR : shortcutStep^[i] r ≤ R) (hRlast : ∀ d > i, R < shortcutStep^[d] r)
    (hU : shortcutStep^[j] r ≤ U) (hUlast : ∀ d > j, U < shortcutStep^[d] r)
    (N : ℕ) :
    positiveStartsFraction (fun n => (∃ a, firstOddLanding R n = some a) ∧
      reachesTarget (shortcutStep^[j] r) n ∧ ¬reachesTarget (shortcutStep^[i] r) n) N =
    positiveStartsFraction (fun n => ∃ s t k, FirstShortcutContact r n s t ∧ t ≤ k ∧
      (∀ d ≥ t, shortcutStep^[k] r ≤ shortcutStep^[d] r) ∧
      (∃ d < s, Odd (shortcutStep^[d] n) ∧ shortcutStep^[d] n ≤ R) ∧
      R < shortcutStep^[k] r ∧ shortcutStep^[k] r ≤ U) N := by
  apply congrArg (fun P => positiveStartsFraction P N)
  funext n
  apply propext
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hj).2 h.2.1
    obtain ⟨s, t, hc⟩ := exists_firstShortcutContact ⟨a, j, ha⟩
    obtain ⟨k, htk, hmin⟩ := exists_shortcutFutureMinimum r t
    exact ⟨s, t, k, hc, htk, hmin,
      (hc.low_landed_bypass_iff hu hi hj hR hRlast hU hUlast htk hmin).1 h⟩
  · rintro ⟨s, t, k, hc, htk, hmin, h⟩
    exact (hc.low_landed_bypass_iff hu hi hj hR hRlast hU hUlast htk hmin).2 h

#print axioms exists_firstShortcutContact
#print axioms exists_shortcutFutureMinimum
#print axioms FirstShortcutContact.reachesTarget_odd_iff
#print axioms firstOddLanding_some_iff_low_odd_shortcut
#print axioms FirstShortcutContact.low_landed_bypass_iff
#print axioms FirstShortcutContact.restart_at_low_landing
#print axioms positiveStartsFraction_low_landed_bypass_eq_contacts

end CollatzConjecture
