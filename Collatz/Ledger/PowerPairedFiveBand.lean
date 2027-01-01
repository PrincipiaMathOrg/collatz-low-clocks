import Collatz.Ledger.PowerPairedFiveChain

/-!
# Two actual upper prices at the first crossing

No upper price is estimated from below here. Instead the first two
indices in the high region must already fund both price thresholds.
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

/-- A stronger form retains the actual index used in the price test. -/
theorem FiveChain.crossing (g : FiveChain s l b) (a : 8^l*b ≤ s.m)
    (h : j+1 < l) (z₀ : s.m < fiveAt l b j) :
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ s.m < fiveAt l b i ∧ 8*fiveAt l b i ≤ 9*s.m ∧
      s.u+1 ≤ fiveAt l b i ∧ 8*(s.c+1) ≤ 9*fiveAt l b i := by
  classical
  have e : ∃ i, s.m < fiveAt l b i := ⟨j,z₀⟩
  let i := Nat.find e
  have le : i ≤ j := Nat.find_min' e z₀
  have v : s.m < fiveAt l b i := Nat.find_spec e
  have op : 1 ≤ i := by
    by_contra! lo
    rw [show i=0 by omega,at_zero] at v
    omega
  have t₀ : fiveAt l b (i-1) ≤ s.m :=
    le_of_not_gt (Nat.find_min e (show i-1 < i by omega))
  obtain ⟨x,p,c,y⟩:=at_step g.pos (show i-1 < l by omega)
  rw [show i-1+1=i by omega] at y
  obtain ⟨u,w,b₀⟩:=g.pair (show i+1 < l by omega) v
  exact ⟨i,op,le,v,by omega,u,by omega⟩

def NarrowBand (s : Data) := 8*(s.u+1) ≤ 9*s.m ∧ 64*(s.c+1) ≤ 81*s.m

theorem FiveChain.band (g : FiveChain s l b) (a : 8^l*b ≤ s.m)
    (h : j+1 < l) (z₀ : s.m < fiveAt l b j) : NarrowBand s := by
  obtain ⟨_,_,_,_,_,_,_⟩:=g.crossing a h z₀
  unfold NarrowBand
  omega

theorem FiveChain.of_size (d : U s) (p : 0<b) (a : 1 ≤ l) (c : 8^l*b ≤ s.m)
    (no : ¬s.P (6*(8^l*b)-5)) : FiveChain s l b := by
  refine ⟨p,?_,no⟩
  intro i h
  have low : 2≤2^(3*l-i)*b := (show 2≤2^(3*l-i) by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤3*l-i by omega)).trans
      (Nat.le_mul_of_pos_right _ p)
  have up := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide : 0<2) (show 3*l-i ≤ 3*l by omega))
  rw [pow_mul 2 3] at up
  change 2^(3*l-i)*b ≤ 8^l*b at up
  exact d.frame.first.earlier _ (by omega) (by omega)

theorem b_first (d : U s) (p : 0<q) (e : ¬s.P (B q)) :
    ¬s.P (6*(8^19*(12*q))-5) := by
  have a := shortcut_signedFive_periods_of_positive (by decide : 0<1)
    (by positivity : 0<2^60*q)
  have z : B q=2^(3*1)*(2^60*q)-5 := by unfold B;omega
  rw [z,iterate d.frame.inv (3*1) _,a,
    show 3^(2*1)*(2^60*q)=6*(8^19*(12*q)) by omega] at e
  exact e

theorem b_chain (d : U s) (p : 0<q) (e : ¬s.P (B q))
    (c : 2^60*q ≤ s.m) : FiveChain s 19 (12*q) := by
  refine ⟨by omega,?_,b_first d p e⟩
  intro i l
  have u : 0<2^(3*19-i)*(4*q) := by positivity
  have a := minus_line d.frame.inv 1 _ u
  rw [show 3^1*(2^(3*19-i)*(4*q))=2^(3*19-i)*(12*q) by ring] at a
  apply a.mp
  have v := Nat.mul_le_mul_right (4*q) (Nat.pow_le_pow_right (by decide : 0<2)
    (show 3*19-i ≤ 57 by omega))
  exact d.frame.first.earlier _ (by omega) (by omega)

theorem b_band (d : U s) (p : 0<q) (e : ¬s.P (B q))
    (c : 3*2^59*q ≤ s.m) : NarrowBand s := by
  have f := b_chain d p e (by omega)
  have low : s.m ≤ B q := le_of_not_gt (fun g => e
    (d.frame.first.earlier _ (by unfold B;omega) g))
  unfold B at low
  exact f.band (by omega) (j:=17) (by decide) (by unfold fiveAt;omega)

theorem b_lower_band (d : U s) (p : 0<q) (e : ¬s.P (B q))
    (c : 2^60*q ≤ s.m) (u : s.m < 3*2^59*q) :
    s.u+1 ≤ 3*2^59*q ∧ s.c+1 ≤ 27*2^56*q := by
  have f := b_chain d p e c
  obtain ⟨a,b,_⟩:=f.pair (i:=0) (by decide) (by rw [at_zero];omega)
  unfold fiveAt at a b
  constructor <;> omega

theorem reverse_band (d : U s) (g : Reverse s q) :
    s.m < 2^60*q ∨
      (s.m < 3*2^59*q ∧ s.u+1 ≤ 3*2^59*q ∧ s.c+1 ≤ 27*2^56*q) ∨
      (3*2^59*q ≤ s.m ∧ NarrowBand s) := by
  have p:=g.price.pos
  have e:=(d.pin g).located.bad
  rcases lt_or_ge s.m (2^60*q) with c|c
  · exact .inl c
  rcases lt_or_ge s.m (3*2^59*q) with a|a
  · exact .inr (.inl ⟨a,b_lower_band d p e c a⟩)
  exact .inr (.inr ⟨a,b_band d p e a⟩)

#print axioms FiveChain.crossing
#print axioms FiveChain.band
#print axioms FiveChain.of_size
#print axioms b_first
#print axioms b_chain
#print axioms b_band
#print axioms b_lower_band
#print axioms reverse_band
end CollatzConjecture.PowerPairedPropagation
