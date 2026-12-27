import Collatz.Ledger.PowerPairedList7
import Collatz.Ledger.PowerPairedList15
import Collatz.Ledger.PowerPairedList27
import Collatz.Ledger.PowerPairedList91

/-!
# A second high price off the first ray

Both tests use the same label. One has the choice of two concrete,
piecewise affine pairs of paid premises and failed conclusions.
The extra cutoff can skip the entire ray through the first one.
-/
namespace CollatzConjecture.PowerPairedLists
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerPairedHigh (Band Large Offer offer_missing)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65000

def Choices : Family := fun m a b =>
  choices7 m a b ∨ choices15 m a b ∨ choices27 m a b ∨ choices91 m a b

variable {P : ℕ → Prop} {m a b w v r c : ℕ}

/-- On one of the four progressions, choose two separated failures.
    The particular affine functions used by the two witnesses are
    given by the finite, transparent relation Choices. -/
theorem pick (i : Inv P) (h : First P m) :
    ∃ a b, Choices m a b ∧ Good P m a b := by
  have s:=PowerTriplingBand.at_first i h
  have t:=s.trit
  have g:=s.bits
  have k : m%24=7 ∨ m%24=15 ∨ m%96=27 ∨ m%96=91 := by omega
  rcases k with k|k|k|k
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+7 := ⟨m/24,by omega⟩
    obtain ⟨a,b,u,q⟩:=row7 j P i h
    exact ⟨a,b,Or.inl u,q⟩
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+15 := ⟨m/24,by omega⟩
    obtain ⟨a,b,u,q⟩:=row15 j P i h
    exact ⟨a,b,Or.inr (Or.inl u),q⟩
  · obtain ⟨j,rfl⟩:∃ j, m=96*j+27 := ⟨m/96,by omega⟩
    obtain ⟨a,b,u,q⟩:=row27 j P i h
    exact ⟨a,b,Or.inr (Or.inr (Or.inl u)),q⟩
  obtain ⟨j,rfl⟩:∃ j, m=96*j+91 := ⟨m/96,by omega⟩
  obtain ⟨a,b,u,q⟩:=row91 j P i h
  exact ⟨a,b,Or.inr (Or.inr (Or.inr u)),q⟩

def Off (v r : ℕ) := ∀ k : ℕ, 3^k*v ≠ r

theorem dodge (h : Apart a b) (v : ℕ) : Off v a ∨ Off v b := by
  by_contra e
  have ea : ¬ Off v a := fun p => e (.inl p)
  have eb : ¬ Off v b := fun p => e (.inr p)
  unfold Off at ea eb
  obtain ⟨i,hi⟩:=not_forall.mp ea
  obtain ⟨j,hj⟩:=not_forall.mp eb
  rw [not_not] at hi hj
  rcases le_total i j with u|u
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le u
    apply (h k).1
    rw [← hi,← hj,← Nat.mul_assoc,← pow_add,add_comm k i]
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le u
  apply (h k).2
  rw [← hi,← hj,← Nat.mul_assoc,← pow_add,add_comm k j]

def Window (P : ℕ → Prop) (m v c : ℕ) :=
  ∀ r, r%2=1 → m ≤ r → Off v r → r < c → P r → P (3*r) → P (6*r+1)

structure Range (m v c a b : ℕ) : Prop where
  choices : Choices m a b
  left : v ≤ a ∧ a ≤ 144*m ∧ a%2=1
  right : v ≤ b ∧ b ≤ 144*m ∧ b%2=1
  separate : Apart a b
  odd : c%2=1
  higher : v < c
  upper : c ≤ 144*m
  off : Off v c
  bound₁ : Off v a → c ≤ a
  bound₂ : Off v b → c ≤ b
  price : ∀ r, m ≤ r → Off v r → Offer m r → c ≤ r

theorem Range.bound (h : Range m v c a b) : c ≤ max a b := by
  rcases dodge h.separate v with p|p
  · exact (h.bound₁ p).trans (le_max_left _ _)
  exact (h.bound₂ p).trans (le_max_right _ _)

theorem boundary (i : Inv P) (h : First P m) (l : Band P m v) :
    ∃ c a b, Range m v c a b ∧ Missing P a ∧ Missing P b ∧ Missing P c ∧ Window P m v c := by
  classical
  obtain ⟨a,b,menu,g⟩:=pick i h
  have cheap (r) (low : m ≤ r) (s : Missing P r) : v ≤ r :=
    le_of_not_gt fun u => s.middle (l r s.odd low u s.start s.last)
  have x:=cheap a g.low₁.le g.miss₁
  have y:=cheap b g.low₂.le g.miss₂
  have ex : ∃ r, m ≤ r ∧ Off v r ∧ Missing P r := by
    rcases dodge g.separate v with p|p
    · exact ⟨a,g.low₁.le,p,g.miss₁⟩
    exact ⟨b,g.low₂.le,p,g.miss₂⟩
  let c:=Nat.find ex
  have hs : m ≤ c ∧ Off v c ∧ Missing P c:=Nat.find_spec ex
  obtain ⟨lc,oc,sc⟩:=hs
  have first (r) (low : m ≤ r) (off : Off v r) (s : Missing P r) : c ≤ r :=
    Nat.find_min' ex ⟨low,off,s⟩
  have p (e : Off v a) := first a g.low₁.le e g.miss₁
  have q (e : Off v b) := first b g.low₂.le e g.miss₂
  have high : c ≤ 144*m := by
    rcases dodge g.separate v with t|t
    · exact (p t).trans g.high₁
    exact (q t).trans g.high₂
  have lt : v < c := lt_of_le_of_ne (cheap c lc sc) (by simpa using oc 0)
  refine ⟨c,a,b,⟨menu,⟨x,g.high₁,g.miss₁.odd⟩,⟨y,g.high₂,g.miss₂.odd⟩,g.separate,
    sc.odd,lt,high,oc,p,q,?_⟩,g.miss₁,g.miss₂,sc,?_⟩
  · exact fun r low off u => first r low off (offer_missing i h u)
  intro r odd low off u start last
  by_contra bad
  exact (not_le.mpr u) (first r low off ⟨odd,start,bad,last⟩)

#print axioms pick
#print axioms dodge
#print axioms Range.bound
#print axioms boundary
end CollatzConjecture.PowerPairedLists
