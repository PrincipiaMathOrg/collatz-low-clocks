import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.Row314RelaySpan

namespace CollatzConjecture.Row314MarkedIssuerSparseCut

open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Base Mark)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

abbrev owner (v : ℕ) := 2098 + 2304*v
abbrev small (v : ℕ) := 295 + 324*v

private theorem shortcutStep_add_double (r t : ℕ) :
    shortcutStep (r + 2 * t) = shortcutStep r + (if Even r then 1 else 3) * t := by
  have he : Even (r + 2 * t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

private theorem iter_add (k r t : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * t) =
      shortcutStep^[k] r + shortcutSlope k r * t := by
  induction k generalizing r t with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ,
      show r + 2 ^ k * 2 * t = r + 2 * (2 ^ k * t) by ring,
      shortcutStep_add_double]
    rw [show (if Even r then 1 else 3) * (2 ^ k * t) =
      2 ^ k * ((if Even r then 1 else 3) * t) by ring]
    rw [ih, shortcutSlope, Function.iterate_succ_apply]
    ring

private theorem segment (k a s d b e n : ℕ) (hs : s=2^k*d)
    (ha : shortcutStep^[k] a=b) (hd : shortcutSlope k a*d=e) :
    shortcutStep^[k] (a+s*n) = b+e*n := by
  rw [hs,Nat.mul_assoc,iter_add,ha,←Nat.mul_assoc,hd]

private theorem labels (k n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n).trans (ih _)

theorem lower_clock (v : ℕ) :
    shortcutStep^[8] (owner v) = shortcutStep^[2] (small v) := by
  exact (segment 8 2098 2304 9 665 729 v (by decide) (by decide) (by decide)).trans
    (segment 2 295 324 81 665 729 v (by decide) (by decide) (by decide)).symm

theorem upper_clock (v : ℕ) :
    shortcutStep^[8] (9*owner v-1) = shortcutStep^[2] (9*small v) := by
  have a : 9*owner v-1=18881+20736*v := by unfold owner; omega
  have b : 9*small v=2655+2916*v := by unfold small; omega
  rw [a,b]
  exact (segment 8 18881 20736 81 5975 6561 v (by decide) (by decide) (by decide)).trans
    (segment 2 2655 2916 729 5975 6561 v (by decide) (by decide) (by decide)).symm

private theorem lift {a b : ℕ} (eqn : shortcutStep^[8] a=shortcutStep^[2] b)
    (hit : ReachesOne b) : ReachesOne a :=
  (labels 8 a).mpr (eqn.symm ▸ (labels 2 b).mp hit)

/-- The two smaller physical inputs are the same for every selector at
this issuer. The hypothesis uses the original crossed residual. -/
theorem issuer_nonreach {h : ℕ} (gd : Guard h) (res : Base Extra h) (phase : h%8=7) :
    ¬ReachesOne (small (h/8)) ∨ ¬ReachesOne (9*small (h/8)) := by
  have eqn : parent h=owner (h/8) := by unfold parent owner; omega
  by_cases lo : ReachesOne (small (h/8))
  · right
    intro hi
    apply Row314RelayCrown.block gd res phase
    · rw [eqn]; exact lift (lower_clock _) lo
    · rw [eqn]; exact lift (upper_clock _) hi
  · exact Or.inl lo

/-- The literal one- and two-clock transfer to the parent's half and fourfold minus one. -/
theorem coarse_nonreach {h : ℕ} (gd : Guard h) (res : Base Extra h) (phase : h%8=7) :
    ¬ReachesOne (parent h/2) ∨ ¬ReachesOne (4*parent h-1) := by
  have even : Even (parent h) := by rw [Nat.even_iff]; unfold parent; omega
  have lower : shortcutStep (parent h)=parent h/2 := by simp [shortcutStep,even]
  have eqn : parent h=owner (h/8) := by unfold parent owner; omega
  have upper : shortcutStep^[2] (4*parent h-1)=9*parent h-1 := by
    rw [eqn]
    have high : 4*owner (h/8)-1=8391+9216*(h/8) := by unfold owner; omega
    rw [high,segment 2 8391 9216 2304 18881 20736 (h/8) (by decide) (by decide) (by decide)]
    unfold owner; omega
  by_cases lo : ReachesOne (parent h/2)
  · right
    intro hi
    apply Row314RelayCrown.block gd res phase
    · exact (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant _).mpr (lower.symm ▸ lo)
    · exact upper ▸ (labels 2 _).mp hi
  · exact Or.inl lo

/-- Retain the original issuer and selected terminal in the conclusion. -/
theorem marked_witness {b : ℕ} (marked : Mark Extra b) :
    ∃ h, Guard h ∧ Base Extra h ∧ h%8=7 ∧ Row314CostedPointed.terminal h b ∧
      parent h=owner (h/8) ∧
      (¬ReachesOne (small (h/8)) ∨ ¬ReachesOne (9*small (h/8))) := by
  obtain ⟨_,h,gd,res,phase,terminal,_⟩ := marked
  exact ⟨h,gd,res,phase,terminal,by unfold parent owner; omega,issuer_nonreach gd res phase⟩

theorem actual_nonreach {h : ℕ} (gd : Guard h) (res : Base Extra h) (phase : h%8=7) :
    ∃ m, 0 < m ∧ m≤9*small (h/8) ∧ ¬ReachesOne m := by
  rcases issuer_nonreach gd res phase with lo | hi
  · refine ⟨small (h/8),?_,?_,lo⟩ <;> unfold small <;> omega
  · exact ⟨9*small (h/8), by unfold small; omega, le_rfl, hi⟩

#print axioms lower_clock
#print axioms upper_clock
#print axioms coarse_nonreach
#print axioms marked_witness
#print axioms actual_nonreach
end CollatzConjecture.Row314MarkedIssuerSparseCut
