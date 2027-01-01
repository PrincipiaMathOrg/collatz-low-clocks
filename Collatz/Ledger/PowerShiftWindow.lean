import Collatz.Ledger.PowerShiftFamily

/-!
# The first missing height among the last nine

The first missing positive height excludes *every* shortening to
a positive earlier height via the signed contact, including steps
of size one. A nonzero first height has a forced partner directly
above it. The original trit index need not be that first height.
-/
namespace CollatzConjecture.PowerShiftWindow
open PowerPairTransfer (Inv)
open PowerShiftContact (Contact Family actual)
open PowerShiftPrefix (Start)
open PowerSixBand (First)
open Row314TowerZero (minus_line)
open WalletBottomFork (adjacent)
set_option maxHeartbeats 4400000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {x h r a k d : ℕ}

def Free (h r k : ℕ) :=
  ∀ d, k ≤ d → d ≤ h → 1 < 2^(h-d)*r → ¬Contact h r d

def Ordinary (m : ℕ) :=
  ∀ h r, 0 < r → 2^h*r=m+1 → Free h r 1

theorem ordinary (i : Inv P) (f : First P x) : Ordinary x := by
  intro h r p e d u b q g
  exact g.smaller i p u b q (by rwa [e,Nat.add_sub_cancel])

theorem Ordinary.family (o : Ordinary x) : ¬Family x := by
  rintro ⟨h,r,z,u,p,g,e,b⟩
  exact o h r p g 9 (by decide) (by omega) (PowerShiftContact.room u p) (actual e b)

theorem scale (k : ℕ) (p : 0 < r) : 1 < 2^k*r ↔ 1 < 3^k*r := by
  cases k with
  | zero => simp
  | succ k =>
    have w:=Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : 0 < k+1)
    have y:=Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) (by omega : 0 < k+1)
    have u:=Nat.mul_le_mul_left (2^(k+1)) p
    have v:=Nat.mul_le_mul_left (3^(k+1)) p
    omega

def Prior (P : ℕ → Prop) (r a : ℕ) :=
  ∀ t, t < a → 1 < 2^t*r → P (3^t*r-1)

def Patch (P : ℕ → Prop) (r a : ℕ) :=
  P (3^a*r-1) ∨ ((3^a*r)%4=3 ∧ P (3^(a+1)*r-1))

theorem patch (i : Inv P) : Patch P r a ↔ P (3^a*r-1) := by
  refine ⟨?_,.inl⟩
  rintro (p|⟨g,p⟩)
  · exact p
  rw [pow_succ',mul_assoc] at p
  exact (adjacent i g).mpr p

structure Window (x h r a : ℕ) : Prop where
  odd : r%2=1
  base : 2^h*r=27*x+1
  below : a ≤ h
  near : h < a+9
  valid : 1 < 2^a*r
  phase : a=0 ∨ (3^a*r)%4=3
  outer : Free h r 9
  inner : Free a r 1

theorem Free.from_prior (i : Inv P) (p : 0 < r) (b : ¬P (3^a*r-1))
    (g : ∀ d, k ≤ d → d ≤ a → 1 < 2^(a-d)*r → P (3^(a-d)*r-1)) : Free a r k := by
  intro d l m u c
  apply b
  rw [←minus_line i a r p,c.agree i m p,minus_line i _ _ p]
  exact g d l m u

theorem phase (i : Inv P) (o : r%2=1) (b : ¬P (3^a*r-1)) (f : Prior P r a) :
    a=0 ∨ (3^a*r)%4=3 := by
  cases a with
  | zero => exact .inl rfl
  | succ a =>
    right
    rw [pow_succ',mul_assoc] at b ⊢
    by_contra w
    have e:=PowerRayUnit.odd r a o
    have c : (3^a*r)%4=3 := by omega
    have u : 1 < 2^a*r := (scale a (by omega : 0 < r)).mpr (by omega)
    exact b ((adjacent i c).mp (f a (by omega) u))

theorem first (s : Start P x) (no : ¬P (27*x)) :
    ∃ h r a, Window x h r a ∧ Prior P r a ∧ ¬Patch P r a := by
  classical
  obtain ⟨h,r,o,e⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : 27*x+1≠0)
  have l:=Nat.odd_iff.mp o
  have p : 0 < r := by omega
  have v:=s.odd
  have w : ¬P (3^h*r-1) := by rwa [←minus_line s.inv h r p,←e,Nat.add_sub_cancel]
  have y : ∃ a, 1 < 2^a*r ∧ ¬P (3^a*r-1) := ⟨h,by omega,w⟩
  let a:=Nat.find y
  have c : a ≤ h := Nat.find_min' y ⟨by omega,w⟩
  have b : 1 < 2^a*r ∧ ¬P (3^a*r-1) := Nat.find_spec y
  have j : Prior P r a := by
    intro t m u
    by_contra z
    exact Nat.find_min y m ⟨u,z⟩
  have n : h < a+9 := lt_of_not_ge (fun z => b.2 (s.tower e.symm p z b.1))
  exact ⟨h,r,a,⟨l,e.symm,c,n,b.1,phase s.inv l b.2 j,
    Free.from_prior s.inv p w (fun _ m u g => s.tower e.symm p (by omega) g),
    Free.from_prior s.inv p b.2 (fun _ m u g => j _ (by omega) g)⟩,
    j,fun q => b.2 ((patch s.inv).mp q)⟩

#print axioms ordinary
#print axioms Ordinary.family
#print axioms scale
#print axioms patch
#print axioms Free.from_prior
#print axioms phase
#print axioms first
end CollatzConjecture.PowerShiftWindow
