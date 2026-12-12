-- Community port of Collatz/Ledger/Row314SimultaneousBudgets.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314AllProgressions

namespace CollatzConjecture.Row314SimultaneousBudgets
open Function
open ThreeHeightSixGateCertificates (Form value)
open Row314ExternalFrontier (intervalCost)
open Row314ExternalBudget (previous rank External)
open Row314BudgetBasin (Inside)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

private theorem enlarge {x i j : ℕ} (inside : Inside x i) (room : i≤j) : Inside x j := by
  obtain ⟨a,b,lo,hi,ap,bp,fee⟩ := inside
  exact ⟨a,b,lo,hi,ap,bp,fee.trans room⟩

/-- Both contracted arms fit the index t itself, independent of the
    intercept or the slope of the helper being priced. -/
private theorem single {a s : ℕ} (ap : 0<a) (sp : 0<s) :
    ∃ m r : ℕ, 0<r ∧ ∀ z, let t := r+2^m*z; Inside (a+s*t) t := by
  obtain ⟨m,r,i,j,rp,all⟩ := Row314BinaryProgressions.pair ap sp ((a+s)*intervalCost)
  refine ⟨m,r,rp,?_⟩
  intro z
  let t := r+2^m*z
  let x := a+s*t
  let l := shortcutStep^[i] x
  let u := shortcutStep^[j] (9*x-1)
  have tp : 0<t := Nat.add_pos_left rp _
  have bound : x≤(a+s)*t := by
    rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right a tp) _
  obtain ⟨⟨lp,low⟩,up,high⟩ := all z
  have small {v : ℕ} (fit : ((a+s)*intervalCost)*v<x) : intervalCost*v<t := by
    rw [Nat.mul_assoc] at fit
    exact Nat.lt_of_mul_lt_mul_left (fit.trans_le bound)
  have both : intervalCost*max l u < t := by
    rcases le_total l u with h|h
    · rw [max_eq_right h]; exact small high
    · rw [max_eq_left h]; exact small low
  exact ⟨l,u,⟨i,0,rfl⟩,⟨j,0,rfl⟩,lp,up,(Nat.mul_assoc ..).symm.le.trans both.le⟩

/-- All helpers in a finite menu fit one parameter budget simultaneously.
    Refinement for a new helper retains every preceding price certificate. -/
theorem common (fs : List Form) (ok : ∀ f ∈ fs, 0<f.constant ∧ 0<f.slope) :
    ∃ m r : ℕ, 0<r ∧ ∀ z f, f∈fs → let t := r+2^m*z; Inside (value f t) t := by
  induction fs with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons f fs ih =>
    obtain ⟨fp,fspos⟩ := ok f (.head _)
    obtain ⟨m,r,rp,rest⟩ := ih (fun g mem => ok g (.tail _ mem))
    obtain ⟨n,s,sp,first⟩ := single (Nat.add_pos_left fp (f.slope*r)) (Nat.mul_pos fspos (Nat.two_pow_pos m))
    refine ⟨m+n,r+2^m*s,Nat.add_pos_left rp _,?_⟩
    intro z g mem
    let v := s+2^n*z
    have eq : r+2^m*s+2^(m+n)*z=r+2^m*v := by dsimp only [v]; rw [pow_add]; ring
    dsimp only
    rw [eq]
    rcases List.mem_cons.mp mem with h|tail
    · subst g
      have xeq : value f (r+2^m*v)=(f.constant+f.slope*r)+(f.slope*2^m)*v := by unfold value; ring
      rw [xeq]
      exact enlarge (first z) ((Nat.le_mul_of_pos_left v (Nat.two_pow_pos m)).trans (Nat.le_add_left ..))
    · exact rest v g tail

/-- Every external helper in a finite affine book can actually be purchased
    by the same height-one caller on an entire common parameter progression. -/
theorem purchases {a s : ℕ} (sp : 0<s) (one : ∀ t,(a+s*t)%576=82) (fs : List Form)
    (ok : ∀ f ∈ fs, 0<f.constant ∧ 0<f.slope) :
    ∃ m r : ℕ, 0<r ∧ ∀ z f, f∈fs → let t := r+2^m*z; let x := a+s*t
      Row314CertifiedBudgetRank.Supports previous (value f t) (previous x) ∧
      (External (value f t) → rank (value f t)<rank x) := by
  obtain ⟨m,r,rp,all⟩ := common fs ok
  refine ⟨m,r,rp,?_⟩
  intro z f mem
  let t := r+2^m*z
  let b := a+s*t
  have h1 : b%576=82 := one _
  have phys : b≤previous b := Row314PrepaidRank.physical (Row314BatchMixedPrice.physical Extra h1)
  have tb : t≤b := (Nat.le_mul_of_pos_left t sp).trans (Nat.le_add_left ..)
  have cert := Row314BudgetBasin.support Row314GlobalLinearPrice.rank_price (enlarge (all z f mem) (tb.trans phys))
  refine ⟨cert,?_⟩
  intro ext
  by_cases cheap : previous (value f t)<previous b
  · exact Row314ExternalBudget.retained h1 cheap
  exact (Row314CertifiedBudgetRank.purchase_iff (fun no => no h1) ext cheap).mpr cert

#print axioms common
#print axioms purchases
end CollatzConjecture.Row314SimultaneousBudgets
