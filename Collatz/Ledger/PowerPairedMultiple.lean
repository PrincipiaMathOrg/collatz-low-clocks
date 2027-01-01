import Collatz.Ledger.PowerPairedTerminal

/-!
# Paying 3s with the strict right to join at a different r

The input to a false-side call looks like 2s+1. At height zero
the physical r is already below the first failure. At all positive
heights s is divisible by three, so this label is a small unit.
The result is available for any join licence, including the two
high intervals on a common proof tree.
-/
namespace CollatzConjecture.PowerPairedThird
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerPairedHeight (Early Index side labels)
open PowerPairedUnit (one_mod)
open PowerAdjacentRules (Slot)
open PowerAdjacentWalk (In Zone)
open PowerPairedLists (Prove Cross Earlier)
set_option maxHeartbeats 5500000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m w s r k v d b a x z u c e f y : ℕ}
  {t : Slot → ℕ} {L : ℕ → Prop}

def Join (P L : ℕ → Prop) := ∀ r, r%2=1 → L r → P r → P (3*r) → P (6*r+1)

def Call (L : ℕ → Prop) (s : ℕ) :=
  ∃ flag : Bool, ∃ k v r, v%2=1 ∧ s=3^k*v ∧ Index flag k v r ∧ L r

structure Small (m w s : ℕ) : Prop where
  odd : s%2=1
  small : s < m
  low : s < 3*w

theorem Small.halfpaid (q : Small m w s) (i : Inv P) (h : First P m) (j : Early P w) :
    P ((3*s-1)/2) := by
  obtain ⟨o,l,y⟩:=q
  exact one_mod i h j (by omega) (by unfold PowerPairedUnit.edge;omega)

theorem Small.last (q : Small m w s) (i : Inv P) (h : First P m) (j : Early P w)
    (o : s%8=5) : P (9*s) := by
  rw [show 9*s=3*(3*s) by omega]
  apply (PowerTriplingBand.seven i (by omega)).mpr
  exact (turn i (by omega) (by omega)).mp (q.halfpaid i h j)

theorem Small.buy (q : Small m w s) (i : Inv P) (h : First P m) (j : Early P w)
    (l : Join P L) (p : Call L s) : P (3*s) := by
  obtain ⟨flag,k,v,r,o,z,g,lr⟩:=p
  obtain ⟨a₁,a₂,a₃⟩:=labels i o g
  have a:=q.odd
  have b:=q.small
  have u:=q.low
  have y : v ≤ s := z.symm ▸ Nat.le_mul_of_pos_left v (by positivity : 0<3^k)
  have paid:=a₁.mpr (h.earlier _ (by omega) (by omega))
  have or₁:=g.mod_four
  rw [pow_succ',Nat.mul_assoc,← z] at a₃
  rw [← z] at a₂
  have src : P r := by
    cases flag
    · by_cases t₀ : k=0
      · subst k
        simp only [pow_zero,one_mul] at z
        change 9*r+1=4*(2*v) at g
        exact h.earlier _ (by omega) (by omega)
      apply a₂.mpr
      have d : s%3=0 := by
        obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero t₀
        rw [z,pow_succ',Nat.mul_assoc]
        omega
      change P (2*s+1)
      exact one_mod i h j (by omega) (by unfold PowerPairedUnit.edge;omega)
    exact a₂.mpr (h.earlier s (by omega) b)
  have dst:=a₃.mp (l _ (by omega) lr src paid)
  cases flag
  · rcases PowerSixTriple.triple i (m:=3*s) (by omega) with p|p
    · apply p.mpr
      rw [show 3*s/2=(3*s-1)/2 by omega]
      exact q.halfpaid i h j
    exact p.mpr dst
  exact dst

abbrev Tree (d b a x z m : ℕ) (t : Slot → ℕ) (w u c e f : ℕ) :=
  Prove d b a x z m t w u c e f

theorem inv : Inv (Tree d b a x z m t w u c e f) :=
  fun _ => ⟨fun v => .walk v (.base (.hop .seed)),fun v => .walk v (.base (.back .seed))⟩

theorem minfail (hi : 1 < m) (no : ¬Cross d b a y x z m t w u c e f) :
    First (Tree d b a x z m t w u c e f) m :=
  ⟨hi,fun v => no ⟨m,.inl (.inr (.inr (.inl rfl))),v⟩,fun _ a b => .input (.inl ⟨a,b⟩)⟩

theorem early : Early (Tree d b a x z m t w u c e f) w :=
  fun _ o l p q => .join o (.inl l) p q

theorem prior : Join (Tree d b a x z m t w u c e f) (Earlier m w u c) :=
  fun _ o l p q => .join o l p q

def Contract (m w u c x z : ℕ) (t : Slot → ℕ) (s : ℕ) :=
  Call (Earlier m w u c) s ∨
  (∃ v, s=9*v ∧ v<x) ∨
  (s%8=5 ∧ ((∃ v, s=3*v ∧ v<z) ∨
    ∃ zone : Zone, In zone ((27*s+1)/4) ∧ (27*s+1)/4<t (zone,false)))

theorem purchase (h : First (Tree d b a x z m t w u c e f) m)
    (q : Small m w s) (k : Contract m w u c x z t s) :
    Tree d b a x z m t w u c e f (3*s) := by
  have o:=q.odd
  have b₀:=q.small
  rcases k with p|⟨v,g,l⟩|⟨o₀,t₀⟩
  · exact q.buy inv h early prior p
  · rw [show 3*s=27*v by omega]
    exact .walk (h.earlier (9*v) (by omega) (by omega)) (.base (.up (by omega) (by omega) .seed))
  have pay:=q.last inv h early o₀
  rcases t₀ with ⟨v,g,l⟩|⟨zone,ok,l⟩
  · rw [show 9*s=27*v by omega] at pay
    rw [show 3*s=9*v by omega]
    exact .walk pay (.base (.down (by omega) (by omega) .seed))
  have eq : PowerAdjacentRules.core ((27*s+1)/4)=3*s := by
    unfold PowerAdjacentRules.core
    omega
  have i : Inv (Tree d b a x z m t w u c e f) := inv
  obtain ⟨a₁,a₂⟩:=PowerAdjacentRules.adjacent i (PowerAdjacentRules.nine ok)
  rw [eq] at a₁ a₂
  rw [show 9*s=3*(3*s) by omega] at pay
  exact a₁.mp (.walk (a₂.mpr pay) (.step (r:=(zone,false)) l ok (.base .seed) .seed))

#print axioms Small.halfpaid
#print axioms Small.last
#print axioms Small.buy
#print axioms inv
#print axioms minfail
#print axioms early
#print axioms prior
#print axioms purchase
end CollatzConjecture.PowerPairedThird
