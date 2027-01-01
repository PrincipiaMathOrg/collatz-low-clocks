import Collatz.Community.Ledger.MixedPopulationGains
namespace CollatzConjecture.MixedPopulationCount
open Finset MixedPopulationEndpoints
open ExactEvenGateCriterion (accepts)

def gains (m r X : ℕ) : Finset ℕ := (Ico 1 X).filter fun b =>
  b%m=r ∧ SeparateWalletCriterion.passes b=false ∧ accepts b=true

theorem monotone {X Y : ℕ} (h : X≤Y) (m r : ℕ) : (gains m r X).card≤(gains m r Y).card := by
  apply card_le_card;intro b hb
  obtain ⟨i,g⟩:=mem_filter.mp hb
  obtain ⟨p,q⟩:=mem_Ico.mp i
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨p,by omega⟩,g⟩

private theorem inject {a d : ℕ} (f : ℕ→ℕ)
    (shape : ∀ i,f i+d=2^a*(1+9*i)) : Function.Injective f := by
  intro i j eq
  have L:=shape i;have R:=shape j;rw [eq] at L
  have same:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) (L.symm.trans R)
  omega

private theorem census {m r X L : ℕ} {f : ℕ→ℕ} (inj : Function.Injective f)
    (ok : ∀ i,1+9*i≤L → 0 < f i ∧ f i<X ∧ f i%m=r ∧
      SeparateWalletCriterion.passes (f i)=false ∧ accepts (f i)=true) :
    L≤9*(gains m r X).card := by
  let n:=(L+8)/9
  have bound : (range n).card≤(gains m r X).card := by
    apply card_le_card_of_injOn f
    · intro i h
      have small:=mem_range.mp h
      obtain ⟨pos,top,row,g⟩:=ok i (by dsimp [n] at small;omega)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,top⟩,row,g⟩
    exact fun _ _ _ _ eq=>inj eq
  rw [card_range] at bound
  dsimp [n] at bound;omega

theorem height_four (t : ℕ) : 2^(24*t)≤9*(gains 1152 1108 (2^(1843+90*t))).card := by
  apply census (f:=fun i=>b97 t (1+9*i)) (inject _ (fun i=>(MixedPopulationGains.size97 t _ (by omega : 0<1+9*i)).2))
  intro i h
  obtain ⟨bound,row,_,no,yes⟩:=MixedPopulationGains.gain97 t i h
  have big:=(MixedPopulationGains.size97 t _ (by omega : 0<1+9*i)).1
  exact ⟨by omega,bound,row,no,yes⟩

theorem height_three (t : ℕ) : 2^(2*t)≤9*(gains 576 244 (2^(779+8*t))).card := by
  apply census (f:=fun i=>b3 t (1+9*i)) (inject _ (fun i=>(MixedPopulationGains.size3 t _ (by omega : 0<1+9*i)).2))
  intro i h
  obtain ⟨bound,row,_,no,yes⟩:=MixedPopulationGains.gain3 t i h
  have big:=(MixedPopulationGains.size3 t _ (by omega : 0<1+9*i)).1
  exact ⟨by omega,bound,row,no,yes⟩

private theorem between {X a s : ℕ} (ss : 0 < s) (start : 2^a≤X) :
    ∃ t,(2:ℕ)^(a+s*t)≤X ∧ X<2^(a+s*(t+1)) := by
  have pos : X≠0 := by have:=Nat.two_pow_pos a;omega
  have le : a≤X.log2 := by
    by_contra! h;exact (Nat.not_lt_of_ge start) ((Nat.log2_lt pos).mp h)
  let t:=(X.log2-a)/s
  have low:=Nat.div_mul_le_self (X.log2-a) s
  have high:=Nat.lt_mul_div_succ (X.log2-a) ss
  rw [Nat.mul_comm _ s] at low
  change X.log2-a<s*(t+1) at high
  change s*t≤X.log2-a at low
  refine ⟨t,?_,(Nat.log2_lt pos).mp (by omega)⟩
  by_contra! h
  have:=(Nat.log2_lt pos).mpr h
  omega

/-- All integer cutoffs in this range, including those between consecutive scales. -/
theorem uniform_four {X : ℕ} (start : 2^1843≤X) :
    X^4≤2^7732*(9*(gains 1152 1108 X).card)^15 := by
  obtain ⟨t,lo,hi⟩:=between (s:=90) (by decide) start
  have card:=(height_four t).trans (Nat.mul_le_mul_left 9 (monotone lo 1152 1108))
  have size:=Nat.pow_le_pow_left hi.le 4
  have pw : ((2:ℕ)^(1843+90*(t+1)))^4=2^7732*(2^(24*t))^15 := by
    rw [←pow_mul,←pow_mul,←pow_add];congr 1;omega
  exact (size.trans_eq pw).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card 15))

theorem uniform_three {X : ℕ} (start : 2^779≤X) : X≤2^787*(9*(gains 576 244 X).card)^4 := by
  obtain ⟨t,lo,hi⟩:=between (s:=8) (by decide) start
  have card:=(height_three t).trans (Nat.mul_le_mul_left 9 (monotone lo 576 244))
  have pw : (2:ℕ)^(779+8*(t+1))=2^787*(2^(2*t))^4 := by
    rw [←pow_mul,←pow_add];congr 1;omega
  exact (hi.le.trans_eq pw).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card 4))

#print axioms height_four
#print axioms height_three
#print axioms uniform_four
#print axioms uniform_three
end CollatzConjecture.MixedPopulationCount
