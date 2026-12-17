import Collatz.Community.Ledger.Row314BatchMixedPrice
import Collatz.Ledger.GapTwoRationalRestart

namespace CollatzConjecture.Row314BatchRationalReturns

open Function
open Row314CommonRank (Below Paid parent)
open Row314BatchRetainedShield (stock K)
open Row314BatchShieldCrossed (cost)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314SmallerTransfers (Meets)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-- After the chosen prefix the rational numerator returns to the same state
    with exactly o additional odd steps. Each arm may use a different cycle. -/
def Returns (d a : ℤ) (j p o : ℕ) : Prop :=
  (shortcutRationalNumeratorStep d)^[j+p] a = (shortcutRationalNumeratorStep d)^[j] a ∧
  shortcutRationalOddCount d (j+p) a = shortcutRationalOddCount d j a + o

instance (d a : ℤ) (j p o : ℕ) : Decidable (Returns d a j p o) := by
  unfold Returns
  infer_instance

theorem arm {d a t : ℤ} {j p o b c : ℕ} (odd : d%2=1) (loop : Returns d a j p o)
    (source : d*(b:ℤ)=a+2^(j+p)*t) (donor : d*(c:ℤ)=a+2^j*(3^o*t)) : Meets b c := by
  obtain ⟨back,count⟩ := loop
  refine ⟨j+p,j,?_⟩
  have eq : d*(shortcutStep^[j+p] b:ℤ)=d*(shortcutStep^[j] c:ℤ) := by
    rw [←shortcutRationalNumeratorIterate_mul_nat odd,←shortcutRationalNumeratorIterate_mul_nat odd,
      source,donor,shortcutRationalNumeratorIterate_add_pow,shortcutRationalNumeratorIterate_add_pow,
      back,count,pow_add]
    ring
  exact_mod_cast (mul_left_cancel₀ (by omega : d≠0) eq)

/-- All four affine identities are checked only at the constant and linear
    coefficients. The numerator a is allowed to be negative or nonintegral
    after division by the odd denominator d. -/
structure Chart where
  d : ℤ
  a : ℤ
  j : ℕ
  p : ℕ
  o : ℕ
  caller : Form
  helper : Form
  displacement : ℤ
  increment : ℤ

def Chart.Valid (s : Chart) : Prop :=
  s.d%2=1 ∧ Returns s.d s.a s.j s.p s.o ∧ Returns s.d (9*s.a-s.d) s.j s.p s.o ∧
  0<s.helper.constant ∧ s.helper.constant<s.caller.constant ∧ s.helper.slope ≤ s.caller.slope ∧
  s.d*(s.caller.constant:ℤ)=s.a+2^(s.j+s.p)*s.displacement ∧
  s.d*(s.caller.slope:ℤ)=2^(s.j+s.p)*s.increment ∧
  s.d*(s.helper.constant:ℤ)=s.a+2^s.j*(3^s.o*s.displacement) ∧
  s.d*(s.helper.slope:ℤ)=2^s.j*(3^s.o*s.increment)

instance (s : Chart) : Decidable s.Valid := by unfold Chart.Valid; infer_instance

theorem Chart.transfers {s : Chart} (ok : s.Valid) (z : ℕ) :
    let b := value s.caller z
    let c := value s.helper z
    0<c ∧ c<b ∧ Meets b c ∧ Meets (9*b-1) (9*c-1) := by
  obtain ⟨odd,lo,hi,pos,less,step,b₀,b₁,c₀,c₁⟩ := ok
  let b := value s.caller z
  let c := value s.helper z
  let t := s.displacement+s.increment*(z:ℤ)
  have cp : 0<c := Nat.add_pos_left pos _
  have lt : c<b := Nat.add_lt_add_of_lt_of_le less (Nat.mul_le_mul_right z step)
  have B : s.d*(b:ℤ)=s.a+2^(s.j+s.p)*t := by
    dsimp only [b,value,t]; push_cast; rw [mul_add,←mul_assoc,b₀,b₁]; ring
  have C : s.d*(c:ℤ)=s.a+2^s.j*(3^s.o*t) := by
    dsimp only [c,value,t]; push_cast; rw [mul_add,←mul_assoc,c₀,c₁]; ring
  have upper (n : ℕ) (hn : 0<n) : ((9*n-1 : ℕ):ℤ)=9*(n:ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  refine ⟨cp,lt,arm odd lo B C,arm (t:=9*t) odd hi ?_ ?_⟩
  · rw [upper b (cp.trans lt)]
    linear_combination 9*B
  · rw [upper c cp]
    linear_combination 9*C

/-- The source misses every discounted graph terminal. The helper may have
    any discount. Both lie on the physical height-one Shield tariff. -/
theorem Chart.cheaper {s : Chart} (ok : s.Valid) (z : ℕ) (extra : ℕ → Prop) {m r : ℕ}
    (reg : (m,r) ∈ Row314BatchShieldGeometry.charts) (addr : value s.caller z%m=r)
    (b1 : value s.caller z%576=82) (c1 : value s.helper z%576=82)
    (bs : Shield (value s.caller z)) (cs : Shield (value s.helper z)) :
    cost extra (value s.helper z)<cost extra (value s.caller z) := by
  classical
  have unc : cost extra (value s.caller z)=K*stock (value s.caller z) :=
    Row314CostlyTerminalLift.at_retained (Row314BatchShieldCrossed.unmarked reg addr)
  have lt := (Chart.transfers ok z).2.1
  have left : stock (value s.helper z)=2^30*value s.helper z := shield_stock c1 cs
  have right : stock (value s.caller z)=2^30*value s.caller z := shield_stock b1 bs
  rw [unc,right]
  apply (Row314BatchMixedPrice.ceiling extra _).trans_lt
  rw [left]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left lt (by decide)) (Nat.succ_pos _)

theorem Chart.paid {s : Chart} (ok : s.Valid) (z h : ℕ) (atCaller : parent h=value s.caller z)
    {W : ℕ → ℕ} (unit : value s.helper z%9=1)
    (cheaper : W (value s.helper z)<W (value s.caller z)) : Paid W h := by
  obtain ⟨pos,_,lo,hi⟩ := Chart.transfers ok z
  exact Or.inr (Or.inr (Or.inl ⟨_,pos,unit,atCaller ▸ cheaper,atCaller ▸ lo,atCaller ▸ hi⟩))

#print axioms arm
#print axioms Chart.transfers
#print axioms Chart.cheaper
#print axioms Chart.paid
end CollatzConjecture.Row314BatchRationalReturns
