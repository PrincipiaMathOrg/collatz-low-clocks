import Collatz.Community.Ledger.TriplingThirtyFiveProfiles

namespace CollatzConjecture.TriplingThirtyFiveProfiles
open TriplingChargedClassRank

private theorem covered : ∀ c∈core, ∀ i : Fin 32,
    ∃ z∈relaxed, (c.1*32)%z.1=0 ∧ (c.2+c.1*i.val)%z.1=z.2 := by
  decide +kernel

/-- Every original M34-free input is also free in the admitted core. -/
theorem free_core_of_relaxed {n : ℕ} (free : Free relaxed n) : Free core n := by
  intro c hc eqc
  let k := n/c.1
  let i : Fin 32 := ⟨k%32,Nat.mod_lt _ (by decide)⟩
  obtain ⟨z,hz,div,same⟩ := covered c hc i
  apply free z hz
  have eqn : n = c.2+c.1*k := by
    have h := Nat.mod_add_div n c.1
    rw [eqc] at h
    exact h.symm
  have expand : n = (c.2+c.1*(k%32))+(c.1*32)*(k/32) := by
    calc n = c.2+c.1*k := eqn
         _ = c.2+c.1*(k%32+32*(k/32)) := by rw [Nat.mod_add_div]
         _ = _ := by ring
  have zero : ((c.1*32)*(k/32))%z.1=0 := by
    rw [Nat.mul_mod,div,zero_mul,Nat.zero_mod]
  rw [expand,Nat.add_mod,zero,Nat.add_zero,Nat.mod_mod]
  exact same

/-- The global charged-set inclusion permits reuse of every M35 helper. -/
theorem free_core_of_original {n : ℕ}
    (free : Free TriplingThirtyFiveAffineShift.marks n) : Free core n :=
  free_core_of_relaxed (fun c hc => free c (List.mem_filter.mp hc).1)

/-- Existing M35 certificates can be used at the core rank, under their
original parent hypothesis. This changes no induction parent or budget. -/
theorem original_prices_at_core :
    Prices TriplingThirtyFiveAffineShift.marks (rank core) := by
  intro x k permitted
  exact (rank_free (free_core_of_original (permit_free permitted k))).le

/-- Deleting the rare partial charge retains exactly the same possible indices. -/
theorem profile_of_relaxed_free {d D g u v : ℕ}
    (free : Free relaxed (2^d*u))
    (adm : (2^d*u)%9=1) (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) : (g,d,D)∈profiles :=
  profile_of_core_free (free_core_of_relaxed free) adm ou ov hg phase shape

theorem profile_of_original_free {d D g u v : ℕ}
    (free : Free TriplingThirtyFiveAffineShift.marks (2^d*u))
    (adm : (2^d*u)%9=1) (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) : (g,d,D)∈profiles :=
  profile_of_core_free (free_core_of_original free) adm ou ov hg phase shape

#print axioms free_core_of_relaxed
#print axioms free_core_of_original
#print axioms original_prices_at_core
#print axioms profile_of_relaxed_free
#print axioms profile_of_original_free
end CollatzConjecture.TriplingThirtyFiveProfiles
