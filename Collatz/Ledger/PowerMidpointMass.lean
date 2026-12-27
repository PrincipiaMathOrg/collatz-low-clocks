import Collatz.Ledger.PowerBoundarySummable

/-!
# Isolated odd misses suffice for the harmonic criterion

A tile [i,i+1] is full if both ends succeed. Splitting every tile
in two loses two full children at an isolated miss and gains one at
a mixed tile with successful midpoint. Odd starts supply a full
left child or grandchild whenever the left end succeeds.
-/
namespace CollatzConjecture.PowerMidpointMass
open Finset
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (total mark halves)
open PowerBoundaryVariation (mono)
open PowerBoundaryCollect (tally as_card absorb)
open PowerBoundaryMeans (Small mass scaled mass_nonneg nonneg scaled_sum)
open PowerBoundaryReciprocal (reciprocal)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
noncomputable section
open scoped Classical
set_option maxHeartbeats 64000000
set_option maxRecDepth 58000

variable {P : ℕ → Prop}

def Full (P : ℕ → Prop) (i : ℕ) := P i ∧ P (i+1)
def Miss (P : ℕ → Prop) (i : ℕ) := Full P i ∧ ¬P (2*i+1)
def Gain (P : ℕ → Prop) (i : ℕ) := ¬(P i ↔ P (i+1)) ∧ P (2*i+1)
def Down (P : ℕ → Prop) (i : ℕ) := P i ∧ ¬P (i+1)

abbrev Q (P : ℕ → Prop) := tally (Full P)
abbrev L (P : ℕ → Prop) := tally (Miss P)
abbrev A (P : ℕ → Prop) := tally (Gain P)
abbrev U (P : ℕ → Prop) := tally (Down P)

theorem add (p : ℕ → Prop) (n : ℕ) : tally p (n+1)=tally p n+mark (p n) := rfl

theorem bound (p : ℕ → Prop) (n : ℕ) : tally p n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [add]
    unfold mark
    split <;> omega

theorem block (inv : Inv P) (n : ℕ) :
    mark (Full P (2*n)) + mark (Full P (2*n+1)) + 2*mark (Miss P n) =
      2*mark (Full P n) + mark (Gain P n) := by
  unfold Miss Full Gain
  rw [show 2*n+1+1=2*(n+1) by omega, propext (halves inv n),
    propext (halves inv (n+1))]
  by_cases a : P n <;> by_cases b : P (n+1) <;> by_cases c : P (2*n+1) <;>
    simp [mark,a,b,c]

theorem balance (inv : Inv P) (n : ℕ) :
    Q P (2*n) + 2*L P n = 2*Q P n + A P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h:=block inv n
    simp only [Q,L,A,Nat.mul_succ,add] at ih ⊢
    omega

theorem gains (inv : Inv P) (n : ℕ) :
    4*Q P n + 2*A P n ≤ Q P (4*n) + 6*L P (2*n) := by
  have e:=balance inv n
  have f:=balance inv (2*n)
  rw [show 2*(2*n)=4*n by omega] at f
  have b : L P n ≤ L P (2*n) := mono _ (by omega)
  omega

theorem anchor (inv : Inv P) {n : ℕ} (odd : n%2=1) : P (4*n+1) ↔ P n := by
  have s : shortcutStep (4*n+1) = 2*(2*shortcutStep n) := by
    have e : ¬Even n := by rintro ⟨u,r⟩;omega
    have f : ¬Even (4*n+1) := by rintro ⟨u,r⟩;omega
    simp only [shortcutStep,ite_eq_right e,ite_eq_right f]
    omega
  exact (inv _).trans (s ▸ ((halves inv _).trans ((halves inv _).trans (inv n).symm)))

theorem odd_charge (inv : Inv P) {n : ℕ} (odd : n%2=1) :
    mark (Down P n) ≤ mark (Gain P n) + mark (Gain P (2*n)) := by
  unfold Down Gain
  rw [show 2*(2*n)+1=4*n+1 by omega,propext (anchor inv odd),propext (halves inv n)]
  by_cases a : P n <;> by_cases b : P (n+1) <;> by_cases c : P (2*n+1) <;>
    simp [mark,a,b,c]

theorem even_charge (inv : Inv P) (n : ℕ) :
    mark (Down P (2*n)) ≤ mark (Down P n) + mark (Miss P n) := by
  unfold Down Miss Full
  rw [propext (halves inv n)]
  by_cases a : P n <;> by_cases b : P (n+1) <;> by_cases c : P (2*n+1) <;>
    simp [mark,a,b,c]

theorem half (inv : Inv P) (n : ℕ) :
    U P (2*n) ≤ U P n + L P n + A P (2*n) + A P (4*n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have p:=odd_charge inv (n:=2*n+1) (by omega)
    rw [show 2*(2*n+1)=4*n+2 by omega] at p
    have q:=even_charge inv n
    simp only [U,A,L,Nat.mul_succ,add] at ih ⊢
    omega

theorem rate (inv : Inv P) (n : ℕ) :
    U P (4*n) ≤ U P n + 2*L P (2*n) + 4*A P (8*n) := by
  have h:=half inv n
  have s:=half inv (2*n)
  rw [show 4*(2*n)=8*n by omega,show 2*(2*n)=4*n by omega] at s
  have a : A P (2*n) ≤ A P (8*n) := mono _ (by omega)
  have b : A P (4*n) ≤ A P (8*n) := mono _ (by omega)
  have c : L P n ≤ L P (2*n) := mono _ (by omega)
  omega

theorem gain_rate (inv : Inv P) (j : ℕ) :
    mass (A P) j ≤ 2 * (mass (Q P) (j+1)-mass (Q P) j) + 3*scaled (L P) 2 j := by
  have h : 4*(Q P (4^j):ℝ) + 2*(A P (4^j):ℝ) ≤
      Q P (4*4^j) + 6*(L P (2*4^j):ℝ) := by exact_mod_cast gains inv (4^j)
  unfold mass scaled
  rw [pow_succ',pow_succ']
  field_simp
  linarith

theorem gain_small (inv : Inv P) (s : Small (L P)) : Small (A P) := by
  have t:=scaled_sum (show Monotone (L P) from mono _) s 2
  apply summable_of_sum_range_le (mass_nonneg _) (c:=2+3*∑' i,scaled (L P) 2 i)
  intro n
  have z:=sum_le_sum (s:=range n) (fun j _ => gain_rate inv j)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_range_sub] at z
  have h : mass (Q P) n ≤ 1 := by
    unfold mass
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast bound (Full P) (4^n)
  have w:=t.sum_le_tsum (range n) (fun j _ => nonneg _ _ j)
  linarith [mass_nonneg (Q P) 0]

theorem down_small (inv : Inv P) (s : Small (L P)) : Small (U P) := by
  have g:=gain_small inv s
  let p (j : ℕ) := scaled (L P) 2 (j-1) + scaled (A P) 8 (j-1)
  have sp : Summable p := by
    rw [←summable_nat_add_iff 1]
    simpa [p] using (scaled_sum (show Monotone (L P) from mono _) s 2).add
      (scaled_sum (show Monotone (A P) from mono _) g 8)
  apply absorb (mass_nonneg _) (fun j => add_nonneg (nonneg _ _ _) (nonneg _ _ _)) sp
  intro j
  have h : (U P (4*4^j):ℝ) ≤ U P (4^j)+2*(L P (2*4^j):ℝ)+4*(A P (8*4^j):ℝ) := by
    exact_mod_cast rate inv (4^j)
  change mass (U P) (j+1) ≤ mass (U P) j / 4 + 2*(scaled (L P) 2 j+scaled (A P) 8 j)
  unfold mass scaled
  rw [pow_succ',pow_succ']
  field_simp
  linarith [show 0 ≤ (L P (2*4^j):ℝ) by positivity,show 0 ≤ (A P (8*4^j):ℝ) by positivity]

theorem project (n : ℕ) :
    PowerBoundaryCollect.losses ReachesOne n ≤ U ReachesOne (729*n) := by
  unfold PowerBoundaryCollect.losses U
  rw [as_card,as_card]
  apply card_le_card_of_injOn (fun u => 1+729*u)
  · intro u h
    obtain ⟨a,b⟩:=mem_filter.mp h
    have v:=mem_range.mp a
    change PowerBoundarySummable.fails false u at b
    rw [PowerBoundarySummable.forward] at b
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),b.2.1,
      by rw [show 1+729*u+1=2+729*u by omega];exact b.2.2⟩
  intro a _ b _ e
  dsimp at e
  omega

theorem scaled_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Small (L ReachesOne) := by
  constructor
  · intro h
    have e : L ReachesOne=0 := by
      funext n
      have empty : ∀ i, ¬Miss ReachesOne i :=
        fun i d => d.2 (collatz_of_open_steps h.1 h.2 (2*i+1) (by omega))
      simp [L,as_card,empty]
    rw [e]
    have z : mass 0 = 0 := by funext i; simp [mass]
    unfold PowerBoundaryMeans.Small
    rw [z]
    exact summable_zero
  intro h
  apply (PowerBoundarySummable.scaled_iff false).mpr
  have s:=down_small invariant h
  apply Summable.of_nonneg_of_le (mass_nonneg _) _ (scaled_sum (show Monotone (U ReachesOne) from mono _) s 729)
  intro j
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (project (4^j))) (by positivity)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Summable (reciprocal (Miss ReachesOne)) := by
  constructor
  · intro h
    have empty : ∀ i, ¬Miss ReachesOne i :=
      fun i d => d.2 (collatz_of_open_steps h.1 h.2 (2*i+1) (by omega))
    have z : reciprocal (Miss ReachesOne) = 0 := by
      funext i
      simp [reciprocal,mark,empty]
    rw [z]
    exact summable_zero
  exact fun s => scaled_iff.mpr (PowerBoundaryReciprocal.small s)

#print axioms block
#print axioms balance
#print axioms gains
#print axioms anchor
#print axioms odd_charge
#print axioms even_charge
#print axioms half
#print axioms rate
#print axioms gain_rate
#print axioms gain_small
#print axioms down_small
#print axioms project
#print axioms scaled_iff
#print axioms open_steps_iff
end
end CollatzConjecture.PowerMidpointMass
