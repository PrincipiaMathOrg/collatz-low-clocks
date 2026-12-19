import Collatz.Ledger.PowerPairedExchange

/-!
# Both clock matches and the strict fee

The three constants give whole trit progressions at every s.
An earlier paired rule suffices. There is no upper bound on the
number of halving steps at the caller.
-/
namespace CollatzConjecture.PowerPairedExchange
open PowerPairTransfer (Inv)
open PowerPairedLists (Cross Chosen Earlier Prices)
open PowerPairedThird (Tree inv)
open PowerAdjacentRules (Slot)
open PowerShortWitness (Missing)
open PowerLeftRay (iterate)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open CatalanMiddle (Gap Prior)
set_option maxHeartbeats 5400000
set_option maxRecDepth 64000

variable {P : ℕ → Prop} {C i j s r n w u c e f d b a x y z m : ℕ}
  {t : Slot → ℕ}

theorem price (g : Key C) (h : Price s C i j) : i<j := by
  have r := Nat.mul_le_mul_right (4782969*i+3720087)
    (Nat.pow_le_pow_left (show 2≤3 by decide) s)
  rw [←h] at r
  have q := Nat.le_of_mul_le_mul_left r (by positivity)
  unfold Key at g
  omega

theorem discount (g : Key C) (h : Price s C i j) (p : 0<s) :
    3*(32*i+23)<2*(32*j+23) := by
  have t:=price g h
  cases s with
  | zero => omega
  | succ s =>
    have r := Nat.mul_le_mul_right (3*(4782969*i+3720087))
      (Nat.pow_le_pow_left (show 2≤3 by decide) s)
    unfold Price at h
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc (3^s)] at h
    rw [←h] at r
    have q:=Nat.le_of_mul_le_mul_left r (by positivity)
    unfold Key at g
    omega

theorem labels (h : Inv P) (k : ℕ) :
    Gap P k ↔ P (27*k+20) ∧ ¬P (81*k+59) := by
  have a:=halves h (27*k+20)
  have b:=turn h (x:=54*k+39) (y:=81*k+59) (by omega) (by omega)
  unfold Gap
  rw [show 54*k+40=2*(27*k+20) by omega,a,b]

theorem shift (h : Inv P) (p : Return s i j) : Gap P i ↔ Gap P j := by
  rw [labels h,labels h,iterate h (s+22) (27*i+20),
    iterate h (s+22) (81*i+59),p.1,p.2]

theorem exclude (h : Inv P) (l : Prior P j) (g : Key C)
    (q : Price s C i j) : ¬Gap P j := by
  intro n
  have a:=(shift h (returns g q)).mpr n
  exact a.2 (l _ (price g q) a.1)

/-- Applies at *any* of the three licences. -/
theorem cross (g : Key C) (h : Price s C i j)
    (r : Chosen w u c e f (32*j+23)) (l : Earlier m w u c (32*i+23)) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have p : Missing (Tree d b a x z m t w u c e f) (32*j+23) :=
    ⟨by omega,.start r,fun n => no ⟨_,.inr (.inr ⟨_,r,rfl⟩),n⟩,.last r⟩
  have q:=(CatalanMiddle.gap_iff inv j).mpr p
  have s:=(shift inv (returns g h)).mpr q
  have v:=(CatalanMiddle.gap_iff inv i).mp s
  exact v.middle (.join v.odd l v.start v.last)

theorem first (g : Key C) (h : Price s C i j) (p : w=32*j+23) :
    Cross d b a y x z m t w u c e f := by
  have a:=price g h
  exact cross g h (.inl p.symm) (.inl (by omega))

theorem second (hi : 1 < m) (v : Prices m x t w u c e f) (r : (w+7)%81=0)
    (g : Key C) (h : Price s C i j) (a₀ : 0<s) (p : c=32*j+23) :
    Cross d b a y x z m t w u c e f := by
  by_cases l : 3*w≤2*c
  · exact PowerPairedStripe.cross hi v r l
  have z₀:=discount g h a₀
  exact cross g h (.inr (.inr (.inl p.symm))) (.inl (by omega))

/-- The least positive parameter in the three initial progressions. -/
theorem family (p : w=32*(4782969*n+330447)+23) :
    Cross d b a y x z m t w u c e f :=
  first (C:=2954112) (.inr (.inl rfl)) (s:=0) (i:=4194304*n+289777)
    (by unfold Price;ring) p

#print axioms price
#print axioms discount
#print axioms labels
#print axioms shift
#print axioms exclude
#print axioms cross
#print axioms first
#print axioms second
#print axioms family
end CollatzConjecture.PowerPairedExchange
