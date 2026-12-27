import Collatz.Community.Ledger.TriplingOneFamilyInlineReturns
import Collatz.Community.Ledger.TriplingSurvivingSourceTransfer

/-! A two-helper replacement of the largest purchase in original TSV row 3837.
The source is 4*(53499+124416)+3+4*124416*t at t=4+8*j.
The global requester incidences are explicit hypotheses; the literal row's
three gate positions and the replacement word are independently checked here.
The generic adapters permit recursively discharged helpers at the same Below.
-/
namespace CollatzConjecture.TriplingOneFamilyMultiPurchase
open Function TriplingAffineRoute TriplingOneFamilySourceExcision
open TriplingOneFamilyInlineReturns TriplingBinarySurvivalRays
open TriplingSurvivingSourceTransfer TriplingOneFamilyEvenMergers
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private on_ray from Collatz.Community.Ledger.TriplingSurvivingSourceTransfer

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Recursively expand discharged helpers; only terminal S\D labels remain. -/
theorem recursive_support {Q S D : ℕ → Prop}
    (rule : ∀ d, D d → (∀ c, S c → c < d → Q c) → Q d)
    (d : ℕ) (discharged : D d)
    (terminal : ∀ c, S c → ¬D c → c < d → Q c) : Q d := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    apply rule d discharged
    intro c original smaller
    by_cases more : D c
    · exact ih c smaller more (fun e he last lt =>
        terminal e he last (lt.trans smaller))
    · exact terminal c original more smaller

/-- An actual source witness may supply a different finite helper list for every d. -/
theorem recursive_support_of_witnesses {Q S D : ℕ → Prop}
    {actual : ℕ → ℕ → Prop}
    (witness : ∀ d, D d → ∃ n, actual n d ∧ ∃ helpers : Finset ℕ,
      (∀ c ∈ helpers, S c ∧ c < d) ∧ ((∀ c ∈ helpers, Q c) → Q d))
    (d : ℕ) (discharged : D d)
    (terminal : ∀ c, S c → ¬D c → c < d → Q c) : Q d := by
  apply recursive_support (d := d) (D := D) (S := S) (Q := Q) ?_ discharged terminal
  intro e he available
  obtain ⟨n, _, helpers, legal, close⟩ := witness e he
  exact close (fun c member => available c (legal c member).1 (legal c member).2)

/-- All recursive expansion occurs at raw physical prices, before applying original Below. -/
theorem recursive_raw_return {P : ℕ → Prop} {S D : ℕ → Prop}
    (legal : ∀ c, S c → 0 < c ∧ c % 9 = 1)
    (rule : ∀ d, D d → (∀ c, S c → c < d → Comparison P c) → Comparison P d)
    {d : ℕ} (discharged : D d) : RawReturn (fun c => S c ∧ ¬D c) P d := by
  intro available
  apply recursive_support rule d discharged
  intro c original terminal smaller
  have inside : S c ∧ ¬D c := ⟨original, terminal⟩
  apply available c (legal c original).1 (legal c original).2
  simpa only [supportRank, ite_eq_left inside] using smaller

/-- This is precisely the accounted input of the already existing agreement theorem. -/
theorem recursive_accounted {P : ℕ → Prop} {S D : ℕ → Prop}
    {useAt : ℕ → ℕ → Prop} {replaced : ℕ → Prop}
    (contains : ∀ c, Needed useAt replaced c → S c)
    (legal : ∀ c, S c → 0 < c ∧ c % 9 = 1)
    (rule : ∀ d, D d → (∀ c, S c → c < d → Comparison P c) → Comparison P d) :
    ∀ c, Needed useAt replaced c →
      (S c ∧ ¬D c) ∨ RawReturn (fun c => S c ∧ ¬D c) P c := by
  classical
  intro c needed
  by_cases discharged : D c
  · exact Or.inr (recursive_raw_return legal rule discharged)
  · exact Or.inl ⟨contains c needed, discharged⟩


def parent : Form := (1383587578,2038431744)
def firstFee : Form := (1229855626,1811939328)
def secondFee : Form := (328331818,483729408)
def source : Form := (2702319,3981312)
def upper : Form := (12452288201,18345885696)
def buys (c : Form) : Bool := decide (c=firstFee ∨ c=secondFee)
def allBuys (c : Form) : Bool := decide (c=parent ∨ c=firstFee ∨ c=secondFee)

def originalWord : List ℕ := [2, 2, 2, 2, 1, 2, 0, 0, 3, 3, 3, 3, 3, 0, 3, 2, 0, 0, 3, 2, 0, 0, 3, 0, 3, 2, 0, 0, 3, 0, 4, 2, 1, 2, 2, 1, 1, 3, 2, 1, 1, 3, 2, 1, 1, 3, 2, 2, 1, 2, 0, 0, 3, 3, 3, 3, 3, 2, 0, 0, 3, 0, 4, 2, 1, 2, 2, 2, 1, 1, 3, 2, 1, 1, 3, 2, 2, 5, 1, 2, 1, 1, 3, 2, 1, 1, 3, 2, 1, 2, 1, 1, 3]

def comparisonWord : List ℕ := [1, 2, 1, 1, 3, 2, 2, 2, 2, 2, 1, 1, 3, 0, 3, 3, 2, 0, 0, 3, 2, 0, 0, 3, 2, 0, 0, 3, 3, 0, 3, 5, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 4, 3, 3, 2, 0, 0, 3, 2, 0, 0, 3, 3, 3, 0, 3]

/-- Exactly two smaller purchases; no target purchase is admitted by buys. -/
theorem checked_word : follow buys parent comparisonWord = some upper := by decide +kernel

theorem index_formulas (j : ℕ) :
    value parent j = 10+144*(9608247+14155776*j) ∧
    value firstFee j = 10+144*(8540664+12582912*j) ∧
    value secondFee j = 10+144*(2280082+3359232*j) ∧
    value source j = 711663+497664*(4+8*j) := by
  simp only [value,parent,firstFee,secondFee,source]
  constructor; omega
  constructor; omega
  constructor <;> omega

theorem original_records :
    originalWord[30]? = some 4 ∧
    follow allBuys source (originalWord.take 30) = some firstFee ∧
    originalWord[62]? = some 4 ∧
    follow allBuys source (originalWord.take 62) = some parent ∧
    originalWord[77]? = some 5 ∧
    follow allBuys source (originalWord.take 77) = some (2954986361,4353564672) ∧
    follow allBuys source (originalWord.take 78) = some secondFee := by decide +kernel

theorem strict_helpers (j : ℕ) :
    0 < value firstFee j ∧ value firstFee j % 9 = 1 ∧ value firstFee j < value parent j ∧
    0 < value secondFee j ∧ value secondFee j % 9 = 1 ∧ value secondFee j < value parent j := by
  simp only [value,parent,firstFee,secondFee]
  omega

theorem two_helpers {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (first : Comparison P (value firstFee j)) (second : Comparison P (value secondFee j)) :
    Comparison P (value parent j) := by
  have gate : ∀ c : Form, 0 < value c j → value c j % 9 = 1 → buys c = true →
      (P (value c j) ↔ P (9*value c j-1)) := by
    intro c _ _ allowed
    have choices : c=firstFee ∨ c=secondFee := of_decide_eq_true allowed
    rcases choices with rfl | rfl
    · exact first
    · exact second
  have high : value upper j = 9*value parent j-1 := by
    simp only [value,parent,upper];omega
  unfold Comparison
  rw [←high]
  exact walk_label hp gate comparisonWord parent upper checked_word

/-- The sole alternative requesting source falls within its binary horizon. -/
theorem row13_falls (j : ℕ) : ¬Survives (4*value parent j-1) := by
  intro live
  have bits : 10 ≤ (5534350311+8153726976*j).size := by
    by_contra bad
    have small := Nat.size_le.mp (show (5534350311+8153726976*j).size ≤ 9 by omega)
    change 5534350311+8153726976*j < 512 at small
    omega
  have eq : 4*value parent j-1=5534350311+8153726976*j := by
    simp only [value,parent];omega
  rw [eq] at live
  have h := live 10 bits
  rw [on_ray 10 5534350311 8153726976 j (by decide)] at h
  change 5534350311+8153726976*j ≤ 3939981814+5804752896*j at h
  omega

abbrev OriginalSupport (useAt : ℕ → ℕ → Prop) : ℕ → Prop :=
  Needed useAt (fun n => ¬Survives n)

/-- A surviving target requester must be row 3837, which requests both helpers. -/
theorem helper_membership {useAt : ℕ → ℕ → Prop} (j : ℕ)
    (candidates : ∀ n, useAt n (value parent j) →
      n=4*value parent j-1 ∨ n=value source j)
    (same_source : useAt (value source j) (value parent j) →
      useAt (value source j) (value firstFee j) ∧ useAt (value source j) (value secondFee j))
    (active : OriginalSupport useAt (value parent j)) :
    OriginalSupport useAt (value firstFee j) ∧ OriginalSupport useAt (value secondFee j) := by
  classical
  obtain ⟨n,hn,used,live⟩ := active
  have survives : Survives n := not_not.mp live
  rcases candidates n used with eq | eq
  · subst n
    exact False.elim (row13_falls j survives)
  · subst n
    obtain ⟨first,second⟩ := same_source used
    exact ⟨⟨_,hn,first,fun bad => bad survives⟩,⟨_,hn,second,fun bad => bad survives⟩⟩

/-- The exact certificate contract consumed by recursive_support for any chosen D. -/
theorem lower_support_rule {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (candidates : ∀ n, useAt n (value parent j) →
      n=4*value parent j-1 ∨ n=value source j)
    (same_source : useAt (value source j) (value parent j) →
      useAt (value source j) (value firstFee j) ∧ useAt (value source j) (value secondFee j))
    (active : OriginalSupport useAt (value parent j))
    (available : ∀ c, OriginalSupport useAt c → c < value parent j → Comparison P c) :
    Comparison P (value parent j) := by
  obtain ⟨first,second⟩ := helper_membership j candidates same_source active
  obtain ⟨_,_,small1,_,_,small2⟩ := strict_helpers j
  exact two_helpers hp j (available _ first small1) (available _ second small2)

/-- Both fees are funded at the original parent; neither use changes Below's parent. -/
theorem whole_original {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (candidates : ∀ n, useAt n (value parent j) →
      n=4*value parent j-1 ∨ n=value source j)
    (same_source : useAt (value source j) (value parent j) →
      useAt (value source j) (value firstFee j) ∧ useAt (value source j) (value secondFee j))
    (active : OriginalSupport useAt (value parent j))
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt)) P (value parent j)) :
    Comparison P (value parent j) := by
  obtain ⟨first,second⟩ := helper_membership j candidates same_source active
  obtain ⟨pos1,adm1,small1,pos2,adm2,small2⟩ := strict_helpers j
  apply two_helpers hp j
  · apply below _ pos1 adm1
    simpa only [supportRank,ite_eq_left first,ite_eq_left active] using small1
  · apply below _ pos2 adm2
    simpa only [supportRank,ite_eq_left second,ite_eq_left active] using small2

private theorem three_power_period (h : ℕ) :
    ∃ p z : ℕ, 0 < p ∧ 2^p = 1+3^(h+1)*z := by
  induction h with
  | zero => exact ⟨2,1,by decide,by decide⟩
  | succ h ih =>
    obtain ⟨p,z,pos,period⟩ := ih
    refine ⟨p*3,z+3^(h+1)*z^2+3^(2*h+1)*z^3,by omega,?_⟩
    rw [pow_mul,period]
    have sq : 3^(2*h+1)=(3^h)^2*3 := by
      rw [pow_add,pow_one,show 2*h=h*2 by omega,pow_mul]
    rw [sq]
    simp only [pow_succ]
    ring

/-- Arbitrarily large members of the actual row-3837 source band survive the binary horizon. -/
theorem infinitely_many_sources : ∀ N, ∃ j, N ≤ j ∧ Survives (value source j) := by
  obtain ⟨p,z,pos,period⟩ := three_power_period 13
  change 2^p=1+4782969*z at period
  apply infinitely_many (a:=2702319) (b:=3981312) (m:=14) (u:=3246446)
    (v:=4782969) (p:=p) (z:=z) (start:=0) (by decide) pos period
  · intro j
    rw [on_ray 14 2702319 3981312 j (by decide)]
    rfl
  · intro j _
    exact ray_safe _ _ 14 (by decide +kernel) j


/-- With the original row incidence, the family has arbitrarily large active parameters. -/
theorem infinitely_many_active {useAt : ℕ → ℕ → Prop}
    (uses : ∀ j, useAt (value source j) (value parent j)) :
    ∀ N, ∃ j, N ≤ j ∧ OriginalSupport useAt (value parent j) := by
  intro N
  obtain ⟨j,bound,live⟩ := infinitely_many_sources N
  refine ⟨j,bound,value source j,?_,uses j,fun bad => bad live⟩
  simp only [value,source]
  omega

#print axioms recursive_support
#print axioms recursive_support_of_witnesses
#print axioms recursive_raw_return
#print axioms recursive_accounted
#print axioms checked_word
#print axioms original_records
#print axioms two_helpers
#print axioms helper_membership
#print axioms lower_support_rule
#print axioms whole_original
#print axioms infinitely_many_sources
#print axioms infinitely_many_active
end CollatzConjecture.TriplingOneFamilyMultiPurchase
