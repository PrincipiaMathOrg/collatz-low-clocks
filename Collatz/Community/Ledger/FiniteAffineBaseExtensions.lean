import Collatz.Community.Ledger.FiniteAffineDescent

/-! Extend an already proved convergence interval without replaying its
certificate. These are consumers of the existing ordinary-map induction
and strict-descent checker, with all earlier authors retaining credit. -/
namespace CollatzConjecture.FiniteAffineDescent
set_option autoImplicit false

/-- A certificate only has to cover the new tail above the proved base. -/
theorem converges_of_good_tail (B N : ℕ)
    (base : ∀ n, 0 < n → n ≤ B → ReachesOne n)
    (tail : Good ⟨1,0,1,0,B+1,N⟩) :
    ∀ n, 0 < n → n ≤ N → ReachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hN
    by_cases hB : n ≤ B
    · exact base n hn hB
    · obtain ⟨k,hk,hlt⟩ := tail n (by simpa using (by omega : B+1 ≤ n)) hN
        (by simpa [current] using hn)
      simp only [current,start,one_mul,add_zero] at hk hlt
      exact reaches_one_of_meeting (j:=0) (by rfl) (ih _ hlt hk (by omega))

theorem converges_of_checked_tail (B N : ℕ) (tree : Tree)
    (base : ∀ n, 0 < n → n ≤ B → ReachesOne n)
    (checked : check tree ⟨1,0,1,0,B+1,N⟩ = true) :
    ∀ n, 0 < n → n ≤ N → ReachesOne n :=
  converges_of_good_tail B N base (check_sound tree _ checked)

/-- A checked descent into any proved base gives actual convergence. -/
theorem reachesOne_of_checked_base (B clock n : ℕ)
    (base : ∀ k, 0 < k → k ≤ B → ReachesOne k)
    (checked : FiniteDescentCertificates.dropsWithin clock (B+1) n = true) :
    ReachesOne n := by
  obtain ⟨k,_,hk,hlt⟩ :=
    (FiniteDescentCertificates.dropsWithin_spec clock (B+1) n).1 checked
  exact reaches_one_of_meeting (j:=0) (by rfl) (base _ hk (by omega))

#print axioms converges_of_checked_tail
#print axioms reachesOne_of_checked_base
end CollatzConjecture.FiniteAffineDescent
