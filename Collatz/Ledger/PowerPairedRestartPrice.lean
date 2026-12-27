import Collatz.Ledger.PowerPairedRestartRank

/-!
# Pricing a loss against the caller of a failed tripling

The argument never assumes that the minimum by charge is the first
omission. At every high valuation it forces a loss inside budget
even if the immediate neighbour was unpaid.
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

set_option maxHeartbeats 5800000
set_option maxRecDepth 64000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


theorem high_pair (o : x%2=1) (p : s.P (3*x)) (n : ¬s.P (3*(4*x+1))) :
    ∃ c, 0<c ∧ s.P c ∧ ¬s.P (9*c+4) ∧ charge (4*x+1)=3*(2*c+1) := by
  obtain ⟨k,z,w,g,u⟩:=account x
  have r:=odd_three w k
  have b:=Nat.mul_le_mul_right z (Nat.pow_le_pow_left (by decide : 2≤3) k)
  let c:=3^(k+1)*z/2
  have e : 3^(k+1)*z=2*c+1 := by
    unfold c
    rw [pow_succ',mul_assoc]
    omega
  have f : 0<c := by rw [pow_succ',mul_assoc] at e;omega
  have z₀ : 0<z:=by omega
  have a:=TriplingSparseWitness.tower (k+1) z z₀
  have d:=TriplingSparseWitness.tower (2+(k+1)) z z₀
  have l : 2^(k+1)*z-1=3*x := by rw [pow_succ',mul_assoc];omega
  rw [l,e] at a
  rw [pow_add 2 2,pow_add 3 2,mul_assoc,mul_assoc (3^2),e] at d
  norm_num at d
  rw [show 4*(2^(k+1)*z)-1=3*(4*x+1) by omega,
     show 9*(2*c+1)-1=2*(9*c+4) by omega] at d
  have i : Inv s.P:=inv
  rw [iterate i (k+1),a,Nat.add_sub_cancel,halves i] at p
  rw [iterate i (2+(k+1)),d,halves i] at n
  refine ⟨c,f,p,n,?_⟩
  rw [charge_four o,← u,← e,pow_succ',mul_assoc]
  ring

theorem high_loss (p : 0<x) (h₀ : s.P x) (g : ¬s.P (9*x+4)) :
    Loss s.P (shortcutStep x) := by
  have e : Inv s.P:=inv
  refine ⟨Monks.shortcut_iterate_pos p 1,(e _).mp h₀,?_⟩
  rw [e (9*x+4),compare_clocks,← e _] at g
  exact g

theorem Cheapest.high_loss (f : Cheapest s (4*x+1)) (o : x%2=1) :
    ∃ v, Loss s.P v ∧ (charge (4*x+1)=4*v+1 ∨ charge (4*x+1)=3*(4*v+1)) := by
  obtain ⟨c,p,h,g,w⟩:=high_pair o (f.quarter o).2 f.high
  refine ⟨_,PowerPairedPropagation.high_loss p h g,?_⟩
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem Cheapest.loss (f : Cheapest s a) (d : U s) :
    (∃ v, Loss s.P v ∧ 4*v+1≤charge a) ∨
    (3*a/2≥PowerPairedUnit.edge s.m s.w ∧ (a%4=3 ∨ a%8=1) ∧ Smaller s a) := by
  by_cases b : a%8=5
  · obtain ⟨x,rfl⟩ : ∃ x, a=4*x+1:=⟨a/4,by omega⟩
    obtain ⟨v,e,h⟩:=f.high_loss (by omega)
    exact .inl ⟨v,e,by omega⟩
  have h:=f.odd
  rcases f.toBreak.next d with ⟨v,r⟩|⟨g,e⟩
  · exact .inl ⟨v,r.loss,r.value.ge⟩
  exact .inr ⟨g,by omega,e⟩

theorem trit_le (e : t=4^l*u ∨ t=2*4^l*u) (j₀ : i≤l) : 3^i*u≤t := by
  have h:=(Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<3) j₀)).trans
    (small_power l u)
  rcases e with e|e
  · omega
  rw [e,mul_assoc]
  omega

theorem unblocked (p : u%8=1 ∨ u%8=3) (i : ℕ) :
    3^i*u%8=1 ∨ 3^i*u%8=3 := by
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ',mul_assoc]; omega

theorem price_trit (p : 4*t+1≤charge a) (e : t=4^l*u ∨ t=2*4^l*u)
    (j₀ : i≤l) (o : u%2=1) (h : 3^i*u%16≠5) : charge (3^i*u)<charge a := by
  have g:=(charge_lt (odd_three o i)).mpr h
  have z₀:=trit_le e j₀
  omega

theorem price_all (p : 4*t+1≤charge a) (e : t=4^l*u ∨ t=2*4^l*u)
    (g : u%8=1 ∨ u%8=3) (j₀ : i≤l) : charge (3^i*u)<charge a :=
  price_trit p e j₀ (by omega) (by have :=unblocked g i;omega)

theorem Cheapest.fund (f : Cheapest s a) (d : U s)
    (g : ∀ i, i≤l → Grant s (3^i*u) ∨ charge (3^i*u)<charge a ∨ s.P (3*(3^i*u)))
    (o : u%2=1) (b : s.P u) : s.P (3^l*u) ∧ s.P (3*(3^l*u)) := by
  have h : ∀ i, i≤l → ¬Break s (3^i*u) := by
    intro i j₀ k₀
    rcases g i j₀ with x|x|x
    · exact k₀.block d x
    · exact Nat.not_le_of_lt x (f.least _ k₀)
    exact k₀.high x
  have y:=lift_all b o h
  have w:=y (l+1) le_rfl
  rw [pow_succ',mul_assoc] at w
  exact ⟨y l (by omega),w⟩

theorem Cheapest.continue_of_low (f : Cheapest s a)
    (h₀ : Loss s.P t) (p : 4*t+1≤charge a)
    (e : t=4^l*u ∨ t=2*4^l*u) (g : u%8=1 ∨ u%8=3) :
    t=4^l*u ∧ ∃ v, Transfer s t v := by
  have o : u%2=1:=by omega
  have h:=lift_all (l:=l) (h₀.input inv e) o
    (fun i y r => Nat.not_le_of_lt (price_all p e g y) (f.least _ r))
  have w:=h (l+1) le_rfl
  rw [pow_succ',mul_assoc] at w
  rcases e with rfl|rfl
  · exact ⟨rfl,forward ⟨odd_three o l,h l (by omega),h₀.one inv,w⟩ o⟩
  exact False.elim (h₀.two inv o w)

theorem Cheapest.spike (f : Cheapest s a)
    (p : 4*t+1≤charge a) (b : Stuck s t) :
    ∃ l u i k z : ℕ, u%2=1 ∧ (t=4^l*u ∨ t=2*4^l*u) ∧ i≤l ∧
      Break s (3^i*u) ∧ 3^i*u%16=5 ∧ z%2=1 ∧ 3*(3^i*u)/2+1=2^k*z ∧
      2^(k+1)*charge a ≤ 3^k*(3*(3^i*u)+1) := by
  obtain ⟨l,u,i,o,e,j₀,g,_⟩:=b.witness
  obtain ⟨k,z,w,c,_⟩:=account (3^i*u)
  have q:=f.least _ g
  refine ⟨l,u,i,k,z,o,e,j₀,g,?_,w,c,?_⟩
  · exact Classical.byContradiction fun x => Nat.not_le_of_lt (price_trit p e j₀ o x) q
  rw [← charge_scale g.odd c w]
  exact Nat.mul_le_mul_left _ q

#print axioms high_pair
#print axioms high_loss
#print axioms Cheapest.high_loss
#print axioms Cheapest.loss
#print axioms trit_le
#print axioms unblocked
#print axioms price_trit
#print axioms price_all
#print axioms Cheapest.fund
#print axioms Cheapest.continue_of_low
#print axioms Cheapest.spike
end CollatzConjecture.PowerPairedPropagation
