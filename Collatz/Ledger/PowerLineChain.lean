import Collatz.Ledger.PowerHalfLine
import Collatz.Ledger.PowerQuarterTable
import Collatz.Ledger.PowerEighthTable
import Collatz.Ledger.PowerSixteenthTable

/-!
# A bound at the original buyer across a chain of transfers

This works for every shortcut-invariant predicate, also when only a
finite interval is known. A failed comparison at the original buyer
forces a failure on the last progression within the indicated bound.
-/
namespace CollatzConjecture.PowerLineChain
open ThreeHeightSixGateCertificates (Form endpoint upper)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open ThreeLowPairRank (Q)
open PowerRayTable (Sheet)
set_option maxRecDepth 65000
set_option maxHeartbeats 56000000
set_option exponentiation.threshold 8192

abbrev Label (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)

def Controls (a m C : ℕ) :=
  ∀ {P : ℕ → Prop}, Label P → ∀ b : ℕ, b%576=82 →
    (∀ d, d%m=a → d<C*b → Q P d) → Q P b

theorem first : Controls 658 1152 (2^54) := by
  intro P inv b row all
  apply PowerHalfLine.physical inv row
  intro n fee
  exact (PowerHalfLine.normalize inv n).mp (all _ (by omega) fee)

variable {a m C b : ℕ} {P : ℕ → Prop}

theorem advance (old : Controls a m C) (D : Sheet)
    (split : ∀ d : ℕ, d%m=a → d%D.spec.modulus=D.initial ∨ d%D.spec.modulus=D.spec.target)
    (pos : 0<D.spec.factor) :
    Controls D.spec.target D.spec.modulus (D.spec.factor*C) := by
  intro P inv b row all
  rw [Nat.mul_assoc] at all
  apply old inv b row
  intro d at_d fee
  rcases split d at_d with i|i
  · apply D.whole i inv
    intro v call
    have p:=D.at_call call
    exact all v p.1 (p.2.1.trans (Nat.mul_lt_mul_of_pos_left fee pos))
  exact all d i (fee.trans_le (Nat.le_mul_of_pos_left _ pos))

theorem counterexample (ctrl : Controls a m C) (inv : Label P)
    (row : b%576=82) (miss : ¬ Q P b) :
    ∃ d, d%m=a ∧ d<C*b ∧ ¬Q P d := by
  by_contra no
  apply miss
  apply ctrl inv b row
  intro d x y
  by_contra z
  exact no ⟨d,x,y,z⟩

theorem line_iff (ctrl : Controls a m C) (pos : 0<a) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ n, Q ReachesOne (a+m*n) := by
  constructor
  · intro ok n
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro line
  apply PowerHalfLine.open_steps_iff.mpr
  intro n
  apply (PowerHalfLine.normalize invariant n).mp
  apply ctrl invariant _ (by omega)
  intro d hit _
  have eq : a+m*(d/m)=d := by rw [←hit];exact Nat.mod_add_div _ _
  exact eq ▸ line (d/m)

theorem quarter : Controls 658 2304 (2^122) := by
  apply advance first PowerQuarterTable.sheet
  · intro d e
    change d%2304=1810 ∨ d%2304=658
    omega
  decide +kernel

theorem eighth : Controls 2962 4608 (2^209) := by
  apply advance quarter PowerEighthTable.sheet
  · intro d e
    change d%4608=658 ∨ d%4608=2962
    omega
  decide +kernel

theorem sixteenth : Controls 7570 9216 (2^293) := by
  apply advance eighth PowerSixteenthTable.sheet
  · intro d e
    change d%9216=2962 ∨ d%9216=7570
    omega
  decide +kernel

def Test (P : ℕ → Prop) (n : ℕ) := P (599+729*n) ↔ P (16168+19683*n)

theorem normalize (inv : Label P) (n : ℕ) : Q P (7570+9216*n) ↔ Test P n := by
  have ep:=endpoints_labels inv (f:=⟨7570,9216⟩) (j:=10) (k:=n) (by decide) (by decide)
  rw [show endpoint ⟨7570,9216⟩ 10=⟨599,729⟩ by decide +kernel,
    show endpoint (upper ⟨7570,9216⟩) 10=⟨16168,19683⟩ by decide +kernel] at ep
  exact iff_congr ep.1 ep.2

theorem bounded (inv : Label P) (row : b%576=82) (miss : ¬ Q P b) :
    ∃ n, 7570+9216*n<2^293*b ∧ ¬Test P n := by
  obtain ⟨d,r,fee,bad⟩:=counterexample sixteenth inv row miss
  obtain ⟨n,rfl⟩ : ∃ n,d=7570+9216*n := ⟨d/9216,by omega⟩
  exact ⟨n,fee,fun t => bad ((normalize inv n).mpr t)⟩

theorem normalized_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Test ReachesOne n :=
  (line_iff sixteenth (by decide)).trans (forall_congr' (normalize invariant))

#print axioms first
#print axioms advance
#print axioms counterexample
#print axioms line_iff
#print axioms quarter
#print axioms eighth
#print axioms sixteenth
#print axioms normalize
#print axioms bounded
#print axioms normalized_iff
end CollatzConjecture.PowerLineChain
