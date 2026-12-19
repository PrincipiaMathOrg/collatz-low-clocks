import Collatz.Community.Ledger.Row314M331FourSeals

namespace CollatzConjecture.Row314BoardT31RootPrefix
open Row314M331MiddleDonor (owner issuer stock parent_issuer owner_budget)
open Row314M331FourSeals (donor)
open Row314CommonRank (Paid)
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

abbrev HitsRoot (x : ℕ) := ∃ h : ℕ, shortcutStep^[h] x = 1

theorem paid_of_roots (s : ℕ) (lower : HitsRoot (owner s)) (upper : HitsRoot (9*owner s-1)) :
    Paid stock (issuer s) := by
  obtain ⟨h,lo⟩ := lower
  obtain ⟨j,hi⟩ := upper
  apply Or.inr; apply Or.inr; apply Or.inl
  rw [parent_issuer]
  refine ⟨donor .h57725074 0,by decide +kernel,by decide +kernel,?_,⟨h,306,?_⟩,⟨j,268,?_⟩⟩
  · rw [Row314M331FourSeals.actual_stock]
    apply lt_of_lt_of_le _ (owner_budget s)
    change 2^30*1699850402975890 < 2^65*(23186861362+36691771392*s)
    omega
  · rw [lo]; decide +kernel
  · rw [hi]; decide +kernel

private theorem segment (k a s d b e n : ℕ) (hs : s=2^k*d)
    (ha : shortcutStep^[k] a=b) (hd : shortcutSlope k a*d=e) :
    shortcutStep^[k] (a+s*n) = b+e*n := by
  rw [hs,Nat.mul_assoc,shortcutIterate_add_pow,ha,←Nat.mul_assoc,hd]


abbrev warm (s : ℕ) := 4126763167+6530347008*s
abbrev cold (s : ℕ) := 326433415+516560652*s

theorem lower_clock (s : ℕ) : shortcutStep^[22] (owner s) = cold s := by
  exact segment 22 23186861362 36691771392 8748 326433415 516560652 s
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem upper_clock (s : ℕ) : shortcutStep^[13] (9*owner s-1) = shortcutStep (warm s) := by
  have input : 9*owner s-1 = 208681752257+330225942528*s := by unfold owner; omega
  rw [input, segment 13 208681752257 330225942528 40310784 6190144751 9795520512 s
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have odd : ¬Even (warm s) := by rw [Nat.even_iff]; unfold warm; omega
  unfold shortcutStep
  rw [if_neg odd]
  unfold warm
  omega

/-- The two smaller physical inputs suffice at the original stock. -/
theorem paid (s : ℕ) (lo : HitsRoot (cold s)) (hi : HitsRoot (warm s)) :
    Paid stock (issuer s) := by
  apply paid_of_roots s
  · obtain ⟨h,hit⟩ := lo
    exact ⟨h+22,by rw [Function.iterate_add_apply,lower_clock,hit]⟩
  · obtain ⟨j,hit⟩ := hi
    cases j with
    | zero => change warm s=1 at hit; unfold warm at hit; omega
    | succ j =>
      refine ⟨j+13,?_⟩
      rw [Function.iterate_add_apply,upper_clock]
      simpa only [Function.iterate_succ_apply] using hit

theorem bad_smaller (s : ℕ) (live : ¬Paid stock (issuer s)) :
    ∃ n, 0<n ∧ n≤warm s ∧ ¬HitsRoot n := by
  by_cases lo : HitsRoot (cold s)
  · exact ⟨warm s,by unfold warm; omega,le_rfl,fun hi => live (paid s lo hi)⟩
  · exact ⟨cold s,by unfold cold; omega,by unfold cold warm; omega,lo⟩

theorem prefix71 (roots : ∀ x : ℕ, 0<x → x<2^71 → HitsRoot x) {s : ℕ}
    (hs : s ≤ 361570868827) : Paid stock (issuer s) :=
  paid s (roots _ (by unfold cold; omega) (by unfold cold; omega))
    (roots _ (by unfold warm; omega) (by unfold warm; omega))

#print axioms paid_of_roots
#print axioms paid
#print axioms prefix71
end CollatzConjecture.Row314BoardT31RootPrefix
