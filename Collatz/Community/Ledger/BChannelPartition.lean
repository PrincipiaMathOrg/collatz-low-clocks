import Collatz.Community.Ledger.BCommonSuffix

/-!
v3 / channel partition for appended `B` values.

Consumer: clock-to-Step bridge item (e) `m-f3191c395625`.  The channel
partition generates canonical `B` multiplicity from prefix collisions,
feeding the e = 0 join exclusion in the bridge chain toward
`noDivergentOrbit`.  Abstract arithmetic only; no Step/Q(B)/Gamma claim.
Canonical non-divisibility of `BOf u` by 3 is an explicit hypothesis.
-/

namespace CollatzConjecture.BAppendPrepend

/-- Appending `q` shifts `B` by exactly `2 ^ q` over `3 * BOf u`. -/
theorem BOf_append_sub_pow (u : List ℕ) (q : ℕ) :
    BOf (u ++ [q]) - 2 ^ q = 3 * BOf u := by
  rw [BOf_append]
  ring

/-- If `3 ∤ BOf u`, then `BOf (u ++ [q]) - 2 ^ q` has exactly one factor
of 3: divisible by 3 but not by 9 (the v3 = 1 channel statement). -/
theorem three_dvd_not_nine_dvd_BOf_append_sub_pow (u : List ℕ) (q : ℕ)
    (hu : ¬ (3 : ℤ) ∣ BOf u) :
    (3 : ℤ) ∣ BOf (u ++ [q]) - 2 ^ q ∧
      ¬ (9 : ℤ) ∣ BOf (u ++ [q]) - 2 ^ q := by
  rw [BOf_append_sub_pow]
  constructor
  · exact Dvd.intro _ rfl
  · rintro ⟨k, hk⟩
    apply hu
    use k
    linarith

/-- Channel form: equal appended values in the same channel `q` come
exactly from equal prefix values. -/
theorem BOf_append_channel_iff (u v : List ℕ) (q q' : ℕ) (hqq : q = q') :
    BOf (u ++ [q]) = BOf (v ++ [q']) ↔ BOf u = BOf v := by
  subst hqq
  exact BOf_append_singleton_inj u v q

end CollatzConjecture.BAppendPrepend
