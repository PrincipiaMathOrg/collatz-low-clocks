import Collatz.Ledger.PowerSquareData

/-!
# A diagonal threshold at most 40/9 of the first failure

The two coordinate limits come from the same predicate. At least
one of the directions fails within the new interval. This statement
does not assert that both directions fail within that interval.
-/
namespace CollatzConjecture.PowerSquareFirst
open PowerSquareWalk (License license)
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerTwinPrice (Reach closed Label)
open Row314TowerZero (zero_line)
set_option maxHeartbeats 4400000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m x z n t k j d b a : ℕ}

theorem eliminate (i : Inv P) (h : First P m) (l : License 120 P m) : False := by
  have f:=(PowerTriplingBand.at_first i h)
  have r:=f.trit
  have e:=f.bits
  have a : m%24=7 ∨ m%24=15 ∨ m%96=27 ∨ m%96=91 := by omega
  rcases a with a|a|a|a
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+7 := ⟨m/24,by omega⟩
    exact PowerSquareData.Row7.solved P i j h l
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+15 := ⟨m/24,by omega⟩
    exact PowerSquareData.Row15.solved P i j h l
  · obtain ⟨j,rfl⟩:∃ j, m=96*j+27 := ⟨m/96,by omega⟩
    exact PowerSquareData.Row27.solved P i j h l
  obtain ⟨j,rfl⟩:∃ j, m=96*j+91 := ⟨m/96,by omega⟩
  exact PowerSquareData.Row91.solved P i j h l

def Prior (P : ℕ → Prop) (k : ℕ) :=
  ∀ t, t<k → t%2=1 → (P (9*t) ↔ P (27*t))

theorem both (u : PowerTritFirst.Prior P x) (v : PowerReverseFirst.Prior P z) :
    Prior P (min x z) :=
  fun t l o => ⟨u t (by omega) o,v t (by omega) o⟩

theorem bound (i : Inv P) (f : First P m) (p : Prior P k) : 9*k ≤ 40*m := by
  by_contra! h
  exact eliminate i f (license i (fun t o r => p t (by omega) o))

theorem interval (i : Inv P) (o : P 1) (p : Prior P k)
    (v : 0<n) (g : 40*n<9*k) : P n := by
  by_contra e
  obtain ⟨m,w,f⟩:=PowerSixBand.first o v e
  have u:=bound i f p
  omega

theorem square (d b a x z : ℕ) : Prior (Label d b a x z) (min x z) :=
  fun _ g o => ⟨.up o (by omega),.down o (by omega)⟩

theorem total (d b a : ℕ) (p : 0<n) :
    Reach d b a (40*n/9) (40*n/9) n := by
  have g:=closed d b a (40*n/9) (40*n/9)
  exact interval (k:=40*n/9+1) g.inv g.one (fun _ h o =>
    ⟨g.up _ o (by omega),g.down _ o (by omega)⟩) p (by omega)

theorem witness (i : Inv P) (h : First P m) :
    ∃ k, 9*k ≤ 40*m ∧ Prior P k ∧
      (PowerTritFirst.Gap P k ∨ PowerReverseFirst.Gap P k) := by
  obtain ⟨x,_,_,g,l⟩:=PowerTritFirst.witness i h
  obtain ⟨z,_,_,q,r⟩:=PowerReverseFirst.witness i h
  have p:=both l r
  refine ⟨min x z,bound i h p,p,?_⟩
  rcases le_total x z with y|y
  · rw [min_eq_left y];exact .inl g
  rw [min_eq_right y];exact .inr q

theorem seven (i : Inv P) (o : P 1) (p : Prior P k) (g : 7 ≤ j) (h : 0 < t)
    (e : 2^j*t=27*k+1) : P t := by
  have w:=Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) g)
  rw [e] at w
  exact interval i o p h (by omega)

theorem shorten (i : Inv P) (o : P 1) (p : Prior P k) (g : 7 ≤ j) (h : 1 < t)
    (e : 2^j*t=27*k+1) : P (t-1) := by
  have w:=Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) g)
  rw [e] at w
  exact interval i o p (by omega) (by omega)

theorem stop (i : Inv P) (o : P 1) (p : Prior P k) (g : 7 ≤ j) (h : 0 < t)
    (e : 2^j*t=27*k+1) (r : k%2=1) : P (9*k) := by
  apply (PowerRayTernary.oddStep i (by omega)).mpr
  rw [show 1+3*(9*k)=27*k+1 by omega,←e]
  exact (zero_line i _ _).mpr (seven i o p g h e)

theorem valuation (f : First P m) (q : PowerReverseFirst.Gap P z)
    (u : 9*z ≤ 40*m) (p : Prior P z) : ¬3^4 ∣ z := by
  rintro ⟨w,e⟩
  have o:=q.1
  have a : P (9*w):=f.earlier _ (by omega) (by omega)
  have b : P (9*(3*w)) := by
    rw [show 9*(3*w)=27*w by omega]
    exact (p w (by omega) (by omega)).mp a
  have c : P (9*(9*w)) := by
    rw [show 9*(9*w)=27*(3*w) by omega]
    exact (p (3*w) (by omega) (by omega)).mp b
  have d : P (9*(27*w)) := by
    rw [show 9*(27*w)=27*(9*w) by omega]
    exact (p (9*w) (by omega) (by omega)).mp c
  apply q.2.2
  rw [show 9*z=27*(27*w) by omega]
  exact (p (27*w) (by omega) (by omega)).mp d

#print axioms eliminate
#print axioms both
#print axioms bound
#print axioms interval
#print axioms square
#print axioms total
#print axioms witness
#print axioms seven
#print axioms shorten
#print axioms stop
#print axioms valuation
end CollatzConjecture.PowerSquareFirst
