import Collatz.Community.Ledger.PureFixedHelperNext

namespace CollatzConjecture.PureFixedHelperCharacterization
open Function MixedLateSquare TriplingNineStackedThree PureFixedHelperEarly
open private label from Collatz.Community.Ledger.HeightThreeCurrentWallet

def ReachesOne (x : ℕ) : Prop := ∃ n : ℕ, shortcutStep^[n] x = 1

private theorem reachesOne_step (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero =>
      change x = 1 at h
      subst x
      exact ⟨1, by decide +kernel⟩
    | succ k =>
      refine ⟨k, ?_⟩
      rw [iterate_add_apply, iterate_one] at h
      exact h
  · rintro ⟨n, h⟩
    refine ⟨n+1, ?_⟩
    rwa [iterate_add_apply, iterate_one]

theorem reachesOne_of_contact {x c l d : ℕ}
    (contact : shortcutStep^[l] x = shortcutStep^[d] c) (one : ReachesOne c) :
    ReachesOne x := by
  have hx := label reachesOne_step l x
  rw [contact] at hx
  exact hx.mpr ((label reachesOne_step d c).mp one)

/-- With donor 91, the existence of the two contacts is equivalent to
the two original parent orbits both reaching 1. -/
theorem contacts_iff_cycles (t : ℕ) :
    (∃ l u d e : ℕ, shortcutStep^[l] (source t) = shortcutStep^[d] 91 ∧
      shortcutStep^[u] (9*source t-1) = shortcutStep^[e] (9*91-1)) ↔ Cycles t := by
  have low : shortcutStep^[59] 91 = 1 := by decide +kernel
  have high : shortcutStep^[29] (9*91-1) = 1 := by decide +kernel
  constructor
  · rintro ⟨l,u,d,e,L,U⟩
    obtain ⟨v,hv⟩ := reachesOne_of_contact L ⟨59,low⟩
    obtain ⟨w,hw⟩ := reachesOne_of_contact U ⟨29,high⟩
    exact ⟨v,w,hv,hw⟩
  · rintro ⟨l,u,L,U⟩
    exact ⟨l,u,59,29,L.trans low.symm,U.trans high.symm⟩

/-- The fixed helper is the least possible donor in the normal pivot rows. -/
theorem least_normal_donor {c : ℕ} (hc : MersenneFiveWords.normal c) : 91 ≤ c := by
  rcases hc with ⟨row,_,_⟩ | ⟨row,_,_⟩
  · have le := Nat.mod_le c 288
    omega
  · have le := Nat.mod_le c 144
    omega

#print axioms reachesOne_of_contact
#print axioms contacts_iff_cycles
#print axioms least_normal_donor
end CollatzConjecture.PureFixedHelperCharacterization
