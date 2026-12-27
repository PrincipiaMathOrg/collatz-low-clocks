import Collatz.Ledger.PowerPairedFiveNeighbours

/-!
# Pricing the three possible rejections against a single minimum

A missing value at a folded endpoint gives a lower bound at that endpoint
even if the first failed tripling occurs partway up the ladder.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}

structure FiveFold (s : Data) (v h z : ℕ) : Prop where
  high : (h%2=0 ∧ ¬s.P (6*(3^(h/2)*v)+1)) ∨ (h%2=1 ∧ ¬s.P (3*(3^(h/2)*v)))
  terminal : z ≤ weight (3^(h/2)*v)
  cost : s.m ≤ 6*(3^(h/2)*v)+1
  trit : ∃ i a, i ≤ h/2 ∧ Break s a ∧ (a=3^i*v ∨ (i=h/2 ∧ a=4*(3^i*v)+1)) ∧
          weight a=weight (3^i*v) ∧ z ≤ weight a ∧ 2*weight a ≤ 3*(3^(h/2)*v)+1

theorem Loss.five_fold (g : Loss s.P x) (d : U s) (f : Lowest s t) (o : v%2=1)
    (e : x=2^h*v) : FiveFold s v h (toll t) := by
  have l : x=4^(h/2)*v ∨ x=2*4^(h/2)*v := by
    rcases show h=2*(h/2) ∨ h=2*(h/2)+1 by omega with a|a
    · exact .inl (e.trans (by nth_rw 1 [a];rw [pow_mul];rfl))
    exact .inr (e.trans (by nth_rw 1 [a];rw [pow_succ',pow_mul];rfl))
  obtain ⟨i,a,b,c,w,y,k₀⟩ := g.direct o l
  have act := f.bound d c
  obtain ⟨_,j,u⟩ := weight_spec (3^(h/2)*v)
  have p := odd_three o (h/2)
  have high : (h%2=0 ∧ ¬s.P (6*(3^(h/2)*v)+1)) ∨ (h%2=1 ∧ ¬s.P (3*(3^(h/2)*v))) := by
    rcases show h=2*(h/2) ∨ h=2*(h/2)+1 by omega with l₁|l₁
    · have eq : x=4^(h/2)*v := by rw [e];nth_rw 1 [l₁];rw [pow_mul];rfl
      exact .inl ⟨by omega,(show Loss s.P (4^(h/2)*v) from eq ▸ g).one d.frame.inv⟩
    have eq : x=2*4^(h/2)*v := by rw [e];nth_rw 1 [l₁];rw [pow_succ',pow_mul];rfl
    exact .inr ⟨by omega,(show Loss s.P (2*4^(h/2)*v) from eq ▸ g).two d.frame.inv o⟩
  refine ⟨high,?_,?_,i,a,b,c,w,y,act,k₀⟩
  · rcases high with ⟨_,no⟩|⟨_,no⟩
    · refine f.twos (k:=j+1) d (by omega) no ?_
      rw [pow_succ',mul_assoc,←u]
      omega
    exact f.twos d (by omega) no u
  by_contra! small
  rcases high with ⟨_,no⟩|⟨_,no⟩ <;> exact no (d.frame.first.earlier _ (by omega) (by omega))

structure FiveInitial (s : Data) (X v z : ℕ) : Prop where
  price : z ≤ v
  cost : s.m ≤ 4*(X-1)-1
  loss : Loss s.P (2*(X/3)-1)
  label : s.P (3*(2*(X/3)-1)) ↔ Exit (X-1)
  gate : (Break s (2*(X/3)-1) ∧ ∃ y, Restart s (2*(X/3)-1) y) ∨
    (Missing s.P (2*(X/3)-1) ∧ ¬Earlier s.m s.w s.u s.c (2*(X/3)-1) ∧
      Break s (4*(2*(X/3)-1)+1))
  blocked : ∃ a, Break s a ∧ weight a=v

theorem FiveRow.initial_price (g : FiveRow s.P X) (d : U s) (f : Lowest s t)
    (o : v%2=1) (e : X-1=2^h*v) (b : Loss s.P (2*(X/3)-1)) :
    FiveInitial s X v (toll t) := by
  let a := 2*(X/3)-1
  change Loss s.P a at b
  have z := g.size
  have p := g.div
  have c : 3*a+1=2*(X-1) := by unfold a;omega
  have u : a%2=1 := by omega
  have w : 3*a+1=2^(h+1)*v := by rw [pow_succ',mul_assoc,←e,c]
  have eq := weight_eq o w
  have l := b.high
  have earlier : s.P (3*a/2) := by rw [show 3*a/2=X-2 by omega];exact g.adjacent
  refine ⟨f.upper d b w,?_,b,?_,?_,?_⟩
  · by_contra! small
    exact l (d.frame.first.earlier _ (by omega) (by omega))
  · change s.P (3*a) ↔ Exit (X-1)
    constructor
    · intro ok
      have no : ¬Exit (2*(X-1)) := by
        intro ex
        have t₀ := ex.free d.frame.inv
        rw [show 2*(2*(X-1))-1=6*a+1 by omega,show 2*(X-1)-1=3*a by omega] at t₀
        exact l (t₀.mpr ok)
      have o₁ := odd_three o h
      refine ⟨h,v,e,?_⟩
      by_contra! r₀
      exact no ⟨h+1,v,by rw [e,pow_succ',mul_assoc],by rw [pow_succ',mul_assoc];omega⟩
    intro ex
    have t₀ := ex.free d.frame.inv
    rw [show 2*(X-1)-1=3*a by omega,show X-1-1=X-2 by omega] at t₀
    exact t₀.mpr g.adjacent
  · rcases b.single u with k₀|⟨k₀,k₁⟩
    · exact .inl ⟨k₀,restart d u k₀.high earlier⟩
    exact .inr ⟨k₀,fun j => l (.join u j b.low k₀.last),k₁⟩
  rcases b.single u with k₀|⟨_,k₁⟩
  · exact ⟨_,k₀,eq⟩
  exact ⟨_,k₁,(weight_four a).trans eq⟩

theorem FiveRow.prices (g : FiveRow s.P X) (d : U s) (f : Lowest s t)
    (o : v%2=1) (e : X-1=2^h*v) :
    FiveInitial s X v (toll t) ∨ FiveFold s v h (toll t) ∨ FiveFold s v (h-1) (toll t) := by
  rcases g.losses d.frame.inv with b|b|b
  · exact .inl (g.initial_price d f o e b)
  · exact .inr (.inl (b.five_fold d f o e))
  have p := g.odd
  have z := g.size
  cases h with
  | zero => rw [pow_zero,one_mul] at e;omega
  | succ h =>
    rw [pow_succ',mul_assoc] at e
    exact .inr (.inr (b.five_fold d f o (by simp only [Nat.succ_sub_one];omega)))

theorem FiveRow.exclude (g : FiveRow s.P X) (d : U s) (f : Lowest s t)
    (o : v%2=1) (e : X-1=2^h*v)
    (a : v < toll t ∨ (Exit (X-1) ∧ Earlier s.m s.w s.u s.c (2*(X/3)-1)))
    (b : 6*(3^(h/2)*v)+1 < s.m ∨
      (weight (3^(h/2)*v) < toll t ∧ weight (3^((h-1)/2)*v) < toll t)) : False := by
  rcases g.prices d f o e with j₀|j₀|j₀
  · rcases a with a|⟨a,c⟩
    · exact Nat.not_le_of_lt a j₀.price
    exact j₀.loss.high (.join (by have := g.size;omega) c j₀.loss.low (j₀.label.mpr a))
  · rcases b with b|b
    · exact Nat.not_le_of_lt b j₀.cost
    exact Nat.not_le_of_lt b.1 j₀.terminal
  rcases b with b|b
  · have u := Nat.mul_le_mul_right v
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega : (h-1)/2 ≤ h/2))
    have c:=j₀.cost
    omega
  exact Nat.not_le_of_lt b.2 j₀.terminal

#print axioms Loss.five_fold
#print axioms FiveRow.initial_price
#print axioms FiveRow.prices
#print axioms FiveRow.exclude
end CollatzConjecture.PowerPairedPropagation
