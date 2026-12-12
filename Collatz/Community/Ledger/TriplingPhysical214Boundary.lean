import Collatz.Community.Ledger.TriplingPhysicalHigh25
import Collatz.Community.Ledger.OneFamilyReduction

namespace CollatzConjecture.TernaryHeightReset
open TriplingAffineRoute TriplingTowerForkRoute
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
set_option maxHeartbeats 4000000

def Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)
def B (k : ℕ) : ℕ := 10+144*k
def A : ℕ := 1073741824
def R : ℕ := 59049
def D : ℕ := 1073682775
def seed : ℕ := 73220760

def F (t : ℕ) : ℕ := 1240+A*t
private theorem words :
    follow (fun _ => false) (178570,154618822656)
      (digits "HOHHHOHHHOOHHHOOHHOHOHHHHOOHHH") = some (10,8503056) ∧
    follow (fun _ => false) (1607129,1391569403904)
      (digits "OHOOHHHHHOOOOHHHHHHHHHHOOHHHHO") = some (89,76527504) := by
  decide +kernel

theorem transfer {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (B (R*t)) ↔ Q P (B (F t)) := by
  have a := plain hp _ _ _ words.1 t
  have b := plain hp _ _ _ words.2 t
  simp only [value] at a b
  unfold Q B F R A
  have e1 : 10+144*(59049*t)=10+8503056*t := by ring
  have e2 : 10+144*(1240+1073741824*t)=178570+154618822656*t := by ring
  have e3 : 9*(10+8503056*t)-1=89+76527504*t := by omega
  have e4 : 9*(178570+154618822656*t)-1=1607129+1391569403904*t := by omega
  rw [e1,e2,e3,e4]
  tauto

theorem target_even (t : ℕ) : F t%2=0 := by unfold F A; omega

theorem transport (t : ℕ) :
    R*(D*F t+seed)=A*(D*(R*t)+seed) := by
  unfold R D F A seed
  ring

private theorem factor_three (n : ℕ) (hn : 0<n) :
    ∃ r u, 0<u ∧ u%3≠0 ∧ n=3^r*u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases unit : n%3≠0
    · exact ⟨0,n,hn,unit,by simp⟩
    · have div : n%3=0 := by omega
      have hm : 0<n/3 := by omega
      have hl : n/3<n := by omega
      obtain ⟨r,u,hu,un,eq⟩ := ih (n/3) hl hm
      refine ⟨r+1,u,hu,un,?_⟩
      have en : n=3*(n/3) := by omega
      rw [en,eq,pow_succ]
      ring

private theorem budget_at_least_ten (r t u : ℕ)
    (unit : u%3≠0) (eq : D*(R*t)+seed=3^r*u) : 10≤r := by
  by_contra h
  have small : r<10 := by omega
  unfold D R seed at eq
  interval_cases r <;> norm_num at eq <;> omega

private theorem budget_step (s t u : ℕ)
    (eq : D*(R*t)+seed=3^(s+10)*u) :
    D*F t+seed=3^s*(A*u) := by
  have tr := transport t
  have p : 3^(s+10)=R*3^s := by unfold R; simp only [pow_add]; norm_num; ring
  rw [p] at eq
  rw [eq] at tr
  unfold R at tr
  nlinarith

theorem normalize_budget {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r k u : ℕ)
    (hu : 0<u) (unit : u%3≠0) (eq : D*k+seed=3^r*u) :
    ∃ j, j%R≠0 ∧ (j%2=0 ∨ j=k) ∧ (Q P (B k) ↔ Q P (B j)) := by
  induction r using Nat.strong_induction_on generalizing k u with
  | ind r ih =>
    by_cases done : k%R≠0
    · exact ⟨k,done,Or.inr rfl,Iff.rfl⟩
    · have div : k%R=0 := by omega
      have ek : k=R*(k/R) := by unfold R at *; omega
      have er := eq
      rw [ek] at er
      have high := budget_at_least_ten r (k/R) u unit er
      obtain ⟨s,es⟩ := Nat.exists_eq_add_of_le high
      have er' : D*(R*(k/R))+seed=3^(s+10)*u := by
        rw [es] at er
        simpa [Nat.add_comm] using er
      have next := budget_step s (k/R) u er'
      have ap : 0<A*u := by unfold A; positivity
      have au : (A*u)%3≠0 := by unfold A; omega
      have sr : s<r := by omega
      obtain ⟨j,hj,je,jq⟩ := ih s sr (F (k/R)) (A*u) ap au next
      refine ⟨j,hj,?_,?_⟩
      · left
        rcases je with he | he
        · exact he
        · rw [he]
          exact target_even (k/R)
      · have tr := transfer hp (k/R)
        rw [←ek] at tr
        exact tr.trans jq

theorem normalize {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    ∃ j, j%59049≠0 ∧ (j%2=0 ∨ j=k) ∧ (Q P (B k) ↔ Q P (B j)) := by
  have pos : 0<D*k+seed := by unfold D seed; omega
  obtain ⟨r,u,hu,unit,eq⟩ := factor_three (D*k+seed) pos
  exact normalize_budget hp r k u hu unit eq

#print axioms transfer
#print axioms target_even
#print axioms transport
#print axioms normalize_budget
#print axioms normalize
end CollatzConjecture.TernaryHeightReset

namespace CollatzConjecture.HeightTernaryBoundary
open TernaryHeightReset

def Low (k : ℕ) : Prop :=
  (17+243*k)%2=1 ∨ (17+243*k)%8=4

def Boundary (k : ℕ) : Prop :=
  (17+243*k)%33554432≠0 ∧ k%59049≠0

private theorem even_low (k : ℕ) (h : k%2=0) :
    (17+243*k)%33554432≠0 := by omega

private theorem low_not_high (k : ℕ) (h : Low k) :
    (17+243*k)%33554432≠0 := by
  unfold Low at h
  rcases h with h | h <;> omega

theorem low_of_boundary {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (boundary : ∀ k, Boundary k → Q P (B k)) :
    ∀ k, Low k → Q P (B k) := by
  intro k hk
  obtain ⟨j,hj,je,labels⟩ := normalize hp k
  apply labels.mpr
  apply boundary j
  refine ⟨?_,hj⟩
  rcases je with he | he
  · exact even_low j he
  · subst j
    exact low_not_high k hk

/- Reusable boundary bookkeeping. The complete physical theorem below
   supplies its high-height premise from the imported native ladder. -/
theorem all_of_boundary {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (high : (∀ k, Low k → Q P (B k)) →
      ∀ k, (17+243*k)%33554432=0 → Q P (B k))
    (boundary : ∀ k, Boundary k → Q P (B k)) :
    ∀ k, Q P (B k) := by
  intro k
  by_cases hk : (17+243*k)%33554432=0
  · exact high (low_of_boundary hp boundary) k hk
  · obtain ⟨j,hj,je,labels⟩ := normalize hp k
    apply labels.mpr
    apply boundary j
    refine ⟨?_,hj⟩
    rcases je with he | he
    · exact even_low j he
    · subst j
      exact hk

#print axioms low_of_boundary
#print axioms all_of_boundary
end CollatzConjecture.HeightTernaryBoundary


namespace CollatzConjecture.Physical214Boundary
open TernaryHeightReset HeightTernaryBoundary

/-- Complete height ladder and terminating ternary reset. -/
theorem all_comparisons {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (boundary : ∀ k, Boundary k → Q P (B k)) : ∀ k, Q P (B k) := by
  apply all_of_boundary hp
  · intro low k hk
    have low02 : PhysicalHigh25.Low02 P := by
      intro c hc hh
      have ec : c = 10 + 144 * (c / 144) := by omega
      have hl : Low (c / 144) := by
        unfold Low
        rcases hh with hh | hh <;> omega
      have a := low (c / 144) hl
      simpa [Q, B, PhysicalHigh25.Q, PositiveCycleGrowth881.Q, ← ec] using a
    have hd : 2^25 ∣ 17 + 243*k := by
      have h := Nat.dvd_of_mod_eq_zero hk
      norm_num at h ⊢
      exact h
    exact PhysicalHigh25.high25 hp low02 k hd
  · exact boundary

theorem invariant_of_boundary {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (boundary : ∀ k, Boundary k → Q P (B k))
    (n : ℕ) (positive : 0 < n) : P n ↔ P 1 :=
  OneFamilyReduction.invariant_of_profile214 hp
    (all_comparisons hp boundary) n positive

/-- A reduction to an infinite boundary, not a proof of that boundary. -/
theorem collatz_iff_boundary :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ k, Boundary k → Q ReachesOne (B k) := by
  constructor
  · intro h k hk
    unfold Q B
    exact ⟨fun _ => h _ (by omega), fun _ => h _ (by omega)⟩
  · intro boundary
    have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
      rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
      exact (shortcutReachesOne_step_iff x).symm
    exact OneFamilyReduction.collatz_of_profile214 (all_comparisons hp boundary)

#print axioms all_comparisons
#print axioms invariant_of_boundary
#print axioms collatz_iff_boundary
end CollatzConjecture.Physical214Boundary
