import Collatz.Community.Ledger.Row303Crest
import Collatz.Community.Ledger.ThreeHeightSixPositiveResidual

namespace CollatzConjecture.Row303Crest

open ThreeHeightSixPositiveResidual
open private iterate_label from Collatz.Community.Ledger.ThreeShallowMergeResidual

def Discharged303 (i : ℕ) : Prop :=
  ∃ k e m r : ℕ, i=11+16*k ∧ 0 < m ∧ 531+729*k=2^e*m ∧
    (3^e*m=3+4*r ∨ 3^e*m=185+256*r)

def Residual (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2^28 ∣ 56+72*k → ¬ Shallow k → k%16≠9 → Q P (244+288*k)) ∧
  (∀ i, ¬ 2^27 ∣ 272+432*i → ¬ Discharged303 i → Q P (91+144*i)) ∧
  (∀ z, ¬ 2^26 ∣ 46+162*z → Q P (82+288*z)) ∧
  (∀ t e u h w, Coordinates t e u h w → ¬ Shallow (9+16*t) → A P (min h 32) w)

theorem discharged_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i : ℕ} (ok : Discharged303 i) : Q P (91+144*i) := by
  obtain ⟨k,e,m,r,rfl,hm,hf,hr⟩ := ok
  have meet : ∃ h, shortcutStep^[h] (parent k) = shortcutStep^[h] (upper k) :=
    hr.elim (fun h => ⟨e+10, (first_meeting k e m r hm hf h).1⟩)
      (fun h => ⟨e+16, complementary_meeting k e m r hm hf h⟩)
  obtain ⟨h,eq⟩ := meet
  have a := iterate_label hp h (parent k)
  have b := iterate_label hp h (upper k)
  rw [eq] at a
  rw [show 91+144*(11+16*k) = parent k by dsimp [parent]; omega]
  exact a.trans b.symm

theorem residual_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    PositiveDefectResidual P ↔ Residual P :=
  ⟨fun h => ⟨h.1, fun i low _ => h.2.1 i low, h.2.2⟩,
   fun h => ⟨h.1, fun i low => by
     by_cases ok : Discharged303 i
     · exact discharged_label hp ok
     · exact h.2.1 i low ok, h.2.2⟩⟩

/-- Reinsert the discharged comparisons before invoking the published four-clause equivalence. -/
theorem collatz_iff_residual : (∀ n, 0 < n → ReachesOne n) ↔ Residual ReachesOne :=
  collatz_iff_positive.trans (residual_iff (fun n => by
    rw [reachesOne_iff_shortcut n, reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm))

/-- A deleted index satisfies the old low guard. -/
theorem strict_witness : (¬ 2^27 ∣ 272+432*11) ∧ Discharged303 11 :=
  ⟨by decide, ⟨0,0,531,132,by decide,by decide,by decide,Or.inl (by decide)⟩⟩

/-- The old low-height domain contains removed inputs beyond every fixed meeting clock. -/
theorem removed_at_each_clock (e : ℕ) :
    ∃ k : ℕ, (¬ 2^27 ∣ 272+432*(11+16*k)) ∧ Discharged303 (11+16*k) ∧
      ∀ n < e+10, shortcutStep^[n] (parent k) ≠ shortcutStep^[n] (upper k) := by
  obtain ⟨k,m,r,hm,hf,hr⟩ := every_clock_occurs e
  have low : ¬ 2^27 ∣ 272+432*(11+16*k) := fun high => by
    have bad : 64 ∣ 272+432*(11+16*k) := dvd_trans (by decide) high
    omega
  exact ⟨k,low,⟨k,e,m,r,rfl,hm,hf,Or.inl hr⟩,(first_meeting k e m r hm hf hr).2⟩

#print axioms collatz_iff_residual
#print axioms strict_witness
#print axioms removed_at_each_clock

end CollatzConjecture.Row303Crest
