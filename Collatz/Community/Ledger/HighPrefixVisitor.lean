import Collatz.Community.Ledger.FourShortTransfer

/-!
# Exact first contact with any smaller positive start

For each target z, compute first returns below the owner's start M,
checking avoidance of z until that return. A shortest visit could not
return early, so this certifies a negative result with no time bound on
the smaller orbit. We give exact dates for two actual high prefixes.
Neither example rules out a visit later in the orbit.
-/
namespace CollatzConjecture.HighPrefixVisitor
open Function
open FourShortTransfer (Entrance)
open PairedRunTransfer (Run)
local notation "T" => shortcutStep
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- A local certificate. Return below the cut before seeing z.
    The fuel bounds this excursion alone. -/
def returns (M z : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < M)
  | n+1, x => if x < M then true else
      if x = z then false else returns M z n (T x)

private theorem returns_reduce {M z x k : ℕ} (p : M ≤ z)
    (c : returns M z k x = true) (i : ℕ) (hit : T^[i] x = z) :
    ∃ j y : ℕ, j ≤ i ∧ y < M ∧ T^[j] y = z := by
  induction k generalizing x i with
  | zero =>
    exact ⟨i,x,le_rfl,of_decide_eq_true c,hit⟩
  | succ k ih =>
    by_cases h : x < M
    · exact ⟨i,x,le_rfl,h,hit⟩
    have ne : x ≠ z := by
      intro e
      simp [returns,e,p.not_gt] at c
    rw [returns,ite_eq_right h,ite_eq_right ne] at c
    cases i with
    | zero => exact (ne hit).elim
    | succ i =>
      rw [iterate_succ_apply] at hit
      obtain ⟨j,y,hj,hy,hyz⟩ := ih c i hit
      exact ⟨j,y,by omega,hy,hyz⟩

/-- A shortest visit from below M could not return below M first.
    Hence the finite excursion certificates rule out all visitor times. -/
theorem no_entry {M z k : ℕ} (p : M ≤ z)
    (c : ∀ x : Fin M, returns M z k (T x) = true) :
    ∀ (i x : ℕ), x < M → T^[i] x ≠ z := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro x hx hit
    cases i with
    | zero =>
      change x = z at hit
      omega
    | succ i =>
      rw [iterate_succ_apply] at hit
      obtain ⟨j,y,hj,hy,hyz⟩ := returns_reduce p (c ⟨x,hx⟩) i hit
      exact ih j (by omega) y hy hyz

/-- Only the odd starts whose first image exceeds the cut need testing. -/
theorem reduced_check {M z k l size : ℕ} (p : M ≤ z) (lo : 3*l ≤ M)
    (hi : M ≤ 2*(l+size)+1)
    (c : ∀ a : Fin size, returns M z (k+1) (3*(l+(a:ℕ))+2) = true) :
    ∀ (i x : ℕ), x < M → T^[i] x ≠ z := by
  apply no_entry (k:=k+1) p
  rintro ⟨x,hx⟩
  change returns M z (k+1) (T x) = true
  by_cases h : T x < M
  · rw [returns,ite_eq_left h]
  have odd : T x = 3*(x/2)+2 ∧ x%2=1 := by
    unfold shortcutStep at h ⊢
    simp only [Nat.even_iff] at h ⊢
    split_ifs at * <;> omega
  let a : Fin size := ⟨x/2-l,by omega⟩
  have eq : T x = 3*(l+(a:ℕ))+2 := by
    change T x = 3*(l+(x/2-l))+2
    omega
  rw [eq]
  exact c a

private theorem check4591 :
    ∀ a : Fin 765, returns 4591 14350 69 (3*(1530+(a:ℕ))+2) = true := by
  decide +kernel

private theorem check27367 :
    ∀ a : Fin 4561, returns 27367 72154 72 (3*(9122+(a:ℕ))+2) = true := by
  decide +kernel

theorem first_entry {M z j : ℕ} (endpt : T^[j] M = z)
    (no : ∀ (i x : ℕ), x < M → T^[i] x ≠ z)
    (yes : Entrance M (T^[j+1] M)) (n : ℕ) :
    Entrance M (T^[n] M) ↔ j+1 ≤ n := by
  constructor
  · rintro ⟨x,i,_,hx,hit⟩
    by_contra! early
    have eq : T^[j-n+i] x = z := by
      rw [iterate_add_apply,hit,← iterate_add_apply,Nat.sub_add_cancel (by omega : n ≤ j),endpt]
    exact no _ _ hx eq
  · intro h
    obtain ⟨x,i,p,hx,hit⟩ := yes
    refine ⟨x,n-(j+1)+i,p,hx,?_⟩
    rw [iterate_add_apply,hit,← iterate_add_apply,Nat.sub_add_cancel h]

/-- Literal count h in each O^h E, using the ledger's Run (h-2). -/
def Follows : List ℕ → ℕ → ℕ → Prop
  | [], x, z => x = z
  | h :: t, x, z => 2 ≤ h ∧ ∃ y, Run (h-2) x y ∧ Follows t y z

private theorem mkRun {d x y : ℕ} (odd : ∀ j : Fin (d+2), (T^[(j:ℕ)] x)%2=1)
    (ev : Even (T^[d+2] x)) (hit : T^[d+3] x = y) : Run d x y := by
  refine ⟨?_,ev,hit⟩
  intro j hj
  have p : (T^[j] x)%2=1 := odd ⟨j,hj⟩
  rw [Nat.even_iff]
  omega

theorem prefix4591 :
    Follows [4,3,5,4,4,2,5] 4591 2038405 ∧ T^[34] 4591 = 2038405 ∧ ¬Even 2038405 := by
  refine ⟨?_,by decide +kernel,by decide⟩
  refine ⟨by decide,11623,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,19615,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,74479,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,188527,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,477211,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,536863,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,2038405,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  rfl

/-- Exact first date on the owner. The smaller start's time is unrestricted. -/
theorem first4591 (n : ℕ) :
    Entrance 4591 (T^[n] 4591) ↔ 58 ≤ n := by
  have no := reduced_check (k:=68) (M:=4591) (z:=14350)
    (l:=1530) (size:=765) (by decide) (by decide) (by decide) check4591
  exact first_entry (z:=14350) (j:=57) (by decide +kernel) no
    ⟨4251,4,by decide,by decide,by decide +kernel⟩ n

theorem prefix27367 :
    Follows [3,3,4,2,4,4,2] 27367 1599745 ∧ T^[29] 27367 = 1599745 ∧ ¬Even 1599745 := by
  refine ⟨?_,by decide +kernel,by decide⟩
  refine ⟨by decide,46183,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,77935,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,197275,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,221935,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,561775,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,1421995,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  refine ⟨by decide,1599745,mkRun (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  rfl

/-- Exact first date on the owner. The smaller start's time is unrestricted. -/
theorem first27367 (n : ℕ) :
    Entrance 27367 (T^[n] 27367) ↔ 63 ≤ n := by
  have no := reduced_check (k:=71) (M:=27367) (z:=72154)
    (l:=9122) (size:=4561) (by decide) (by decide) (by decide) check27367
  exact first_entry (z:=72154) (j:=62) (by decide +kernel) no
    ⟨24051,1,by decide,by decide,by decide +kernel⟩ n

/-- A counterexample within the free alphabet 2,3,4. Even a complete
    prefix occupying all but one bit of twice the input bit length does
    not guarantee any smaller visitor, at any visitor time. -/
theorem mixed_obstruction :
    ∃ m z : ℕ, 2^14 ≤ m ∧ m < 2^15 ∧
      Follows [3,3,4,2,4,4,2] m z ∧ T^[29] m = z ∧ ¬Even z ∧
      (∀ j : ℕ, j ≤ 62 → ¬ Entrance m (T^[j] m)) ∧
      Entrance m (T^[63] m) := by
  obtain ⟨w,e,p⟩ := prefix27367
  refine ⟨27367,1599745,by decide,by decide,w,e,p,?_,(first27367 63).mpr le_rfl⟩
  intro j hj h
  exact (Nat.not_succ_le_self 62) ((first27367 j).mp h |>.trans hj)

#print axioms no_entry
#print axioms prefix4591
#print axioms first4591
#print axioms mixed_obstruction
end CollatzConjecture.HighPrefixVisitor
