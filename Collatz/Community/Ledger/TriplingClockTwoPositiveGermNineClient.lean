import Collatz.Community.Ledger.TriplingClockTwoPositiveGerm
import Collatz.Community.Ledger.TriplingClockTwoNineReduction

/-! Exact nine-profile clients. The global Certified premise stays explicit.
The 2^61 germ needs no certificate; the 2^27 germ uses the existing certificate.
No whole profile or global interval is asserted to close. -/
namespace CollatzConjecture.TriplingClockTwoPositiveGerm

def NineRemainingOutsidePositiveGerm (h : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D) ∈ TriplingClockTwoNine.profiles →
    TriplingClockTwoNine.Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith TriplingClockTwoNine.rank P (2^d*u) →
    ¬(g=2 ∧ d=1 ∧ D=4 ∧ 2^h ∣ (u-5)/72) → (P u ↔ P v)

theorem nine_remaining_of_positive_germ {h : ℕ} {P : ℕ → Prop}
    (positive : ∀ k : ℕ, 2^h ∣ k →
      TriplingAgreementBelowWith TriplingClockTwoNine.rank P (10+144*k) →
      (P (5+72*k) ↔ P (101+1458*k)))
    (low : NineRemainingOutsidePositiveGerm h P) :
    TriplingClockTwoNine.Remaining P := by
  intro d D g u v profile free adm ou ov shape below
  by_cases covered : g=2 ∧ d=1 ∧ D=4 ∧ 2^h ∣ (u-5)/72
  · obtain ⟨rfl, rfl, rfl, hk⟩ := covered
    have admit : (2*u)%9=1 := by simpa only [pow_one] using adm
    have shaped : 81*u=1+4*v := by
      simpa only [show (3:ℕ)^4=81 by decide, show (2:ℕ)^2=4 by decide] using shape
    obtain ⟨k, rfl, rfl⟩ := coordinates214 admit ov shaped
    have quotient : (5+72*k-5)/72=k := by omega
    rw [quotient] at hk
    have parent : 2^1*(5+72*k)=10+144*k := by ring
    rw [parent] at below
    exact positive k hk below
  · exact low d D g u v profile free adm ou ov shape below covered

theorem nine_remaining_of_outside_positive_germ {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : NineRemainingOutsidePositiveGerm 61 P) :
    TriplingClockTwoNine.Remaining P :=
  nine_remaining_of_positive_germ
    (fun _ hk below => positive_germ_any_class_rank_of_dvd
      TriplingClockTwoNine.marks hp hk below) low

theorem nine_remaining_of_outside_positive_germ_with_cover {P : ℕ → Prop}
    (cert : TriplingClockTwoNine.Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : NineRemainingOutsidePositiveGerm 27 P) :
    TriplingClockTwoNine.Remaining P := by
  obtain ⟨t, checked⟩ := cert
  apply nine_remaining_of_positive_germ (h:=27) ?_ low
  intro k hk below
  obtain ⟨j, rfl⟩ := hk
  exact positive_germ_m9_with_cover checked hp j below

theorem nine_collatz_of_outside_positive_germ
    (cert : TriplingClockTwoNine.Certified)
    (low : NineRemainingOutsidePositiveGerm 27 ReachesOne)
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact TriplingClockTwoNine.collatz cert
    (nine_remaining_of_outside_positive_germ_with_cover cert hp low) n pos

#print axioms nine_remaining_of_positive_germ
#print axioms nine_remaining_of_outside_positive_germ
#print axioms nine_remaining_of_outside_positive_germ_with_cover
#print axioms nine_collatz_of_outside_positive_germ
end CollatzConjecture.TriplingClockTwoPositiveGerm
