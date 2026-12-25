import Collatz.Community.Ledger.Row314UpperRank

namespace CollatzConjecture.Row314UpperPhysicalTest

open Row314CriticalTransfer (Valid)
open Row314JointUnit (unit)
open Row314MinimumRank (Paid)
open Row314OrbitRank (single at_price at_root upper)
open Row314OrbitSource (Orbit)
open Row314UnitSingle (Root Early)
open Row314UpperAddress (HasTop)
open Row314UpperRank (cost)

variable {d : ℕ}

/-- On the complementary residues the upper rank can activate only the
selected gate of the ordinary component of the scanned unit. -/
theorem paid_iff (v : Valid d) (off : d % 72 ≠ 10) :
    Paid cost d ↔ ¬Root (unit d) ∨ HasTop (unit d) := by
  classical
  rw [Row314MinimumRank.paid_iff v]
  constructor
  · intro inactive
    by_cases r : Root (unit d)
    · apply Or.inr
      by_contra nt
      have u := r.2.1
      have cap := upper single d
      change unit d ≤ 6*d at cap
      have lt : unit d < 6*d := by omega
      exact inactive (Row314UpperRank.active_iff.mpr ⟨_,r,.inr ⟨nt,(at_price lt).2⟩⟩)
    · exact .inl r
  · rintro yes active
    obtain ⟨m,r,s⟩ := Row314UpperRank.active_iff.mp active
    rcases s with top | ⟨nt,pick⟩
    · have row := top.1
      omega
    · have e : unit d = m := (at_root r pick).1
      rw [e] at yes
      exact yes.elim (fun no => no r) nt

/-- The terminal scan value has a positive earlier ternary unit in its own orbit. -/
private theorem cap_contact (p : 0 < d) :
    ∃ z, Early (6*d) z ∧ Orbit (6*d) z := by
  have inv := Row314OrbitSource.invariant (6*d)
  have half : shortcutStep (6*d) = 3*d := by
    rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega))]
    omega
  have start := (inv (6*d)).mp (Row314OrbitSource.self _)
  rw [half] at start
  obtain ⟨z,pos,u,bound,eq⟩ := Row314UnitCore.lift_to_unit inv (show 0 < 3*d by omega)
  exact ⟨z,⟨pos,u,by omega⟩,eq.mp start⟩

/-- The physical formulation includes both an actual selected issuer and the scan cap. -/
theorem paid_iff_contact (v : Valid d) (off : d % 72 ≠ 10) :
    Paid cost d ↔ (∃ z, Early (unit d) z ∧ Orbit (unit d) z) ∨ HasTop (unit d) := by
  classical
  rw [paid_iff v off]
  apply or_congr_left
  constructor
  · intro no
    rcases (upper single d).eq_or_lt with cap | lt
    · change unit d = 6*d at cap
      rw [cap]
      exact cap_contact v.1
    · obtain ⟨u,pick⟩ := at_price lt
      obtain ⟨z,_,⟨pos,_,smaller⟩,_⟩ := (single.right pick).2
      have large : 1 < unit d := by change z < unit d at smaller; omega
      by_contra none
      exact no ⟨large,u,fun z p a l hit => none ⟨z,⟨p,a,l⟩,hit⟩⟩
  · rintro ⟨z,early,hit⟩ r
    exact r.2.2 z early.1 early.2.1 early.2.2 hit

theorem paid_at_cap (v : Valid d) (off : d % 72 ≠ 10) (cap : unit d = 6*d) :
    Paid cost d :=
  (paid_iff_contact v off).mpr (.inl (by simpa only [cap] using cap_contact v.1))

end CollatzConjecture.Row314UpperPhysicalTest
