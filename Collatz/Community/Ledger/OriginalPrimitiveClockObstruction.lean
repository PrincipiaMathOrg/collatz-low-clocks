import Collatz.Community.Ledger.OriginalPrimitiveLowerCycle

/-! # Fixed-clock lower meetings along a primitive chain

The endpoint balance dictates the relative spacing of parent and child.
Two distinct meetings in one compatible parity cylinder determine the
whole affine rule. Its depth is bounded by the number of even steps on
the first arm. If the first arm shares the center's complete binary word,
no positive depth admits such a rule.
-/
namespace CollatzConjecture.OriginalPrimitiveClockObstruction
open Function
open OriginalRowZeroPrimitiveChains (mass Chain)
open OriginalPrimitiveLowerCycle (ref track recurrence envelope)
local notation "T" => shortcutStep
set_option Elab.async false

def Balance (k B C : ℕ) : Prop := 3^(7*k)*mass C=2^(11*k)*mass B

theorem chain_balance {k B C : ℕ} (chain : Chain k B C) : Balance k B C := by
  unfold Balance
  rw [pow_mul,pow_mul]
  exact chain.balance

/-- An individual translated meeting, with both clocks' parity words fixed. -/
def Hit (k i B C t : ℕ) : Prop :=
  T^[i] (B+2^i*(3^(7*k)*t))=T^[i+11*k] (C+2^(i+11*k)*t)

def Cylinder (k i B C : ℕ) : Prop := ∀ t, Hit k i B C t

private theorem affine (k i B C t : ℕ) : Hit k i B C t ↔
    T^[i] B+(shortcutSlope i B*3^(7*k))*t=T^[i+11*k] C+shortcutSlope (i+11*k) C*t := by
  unfold Hit
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,Nat.mul_assoc]

private theorem determine {l r a b s t : ℕ} (lt : s<t)
    (one : l+a*s=r+b*s) (two : l+a*t=r+b*t) : l=r ∧ a=b := by
  obtain ⟨d,eq⟩:=Nat.exists_eq_add_of_le lt.le
  have dp : 0<d := by omega
  rw [eq,Nat.mul_add,Nat.mul_add,←Nat.add_assoc,←Nat.add_assoc,one] at two
  have same:=Nat.eq_of_mul_eq_mul_right dp (Nat.add_left_cancel two)
  subst b
  exact ⟨Nat.add_right_cancel one,rfl⟩

theorem two_points {k i B C s t : ℕ} (distinct : s<t)
    (one : Hit k i B C s) (two : Hit k i B C t) : Cylinder k i B C := by
  obtain ⟨base,rate⟩:=determine distinct ((affine ..).mp one) ((affine ..).mp two)
  intro v
  exact (affine ..).mpr (by rw [base,rate])

theorem cylinder_iff {k i B C : ℕ} : Cylinder k i B C ↔
    T^[i] B=T^[i+11*k] C ∧
    shortcutOddCount (i+11*k) C=shortcutOddCount i B+7*k := by
  constructor
  · intro all
    obtain ⟨base,rate⟩:=determine (by decide : 0<1)
      ((affine ..).mp (all 0)) ((affine ..).mp (all 1))
    refine ⟨base,Nat.pow_right_injective (by decide : 2≤3) ?_⟩
    change 3^(shortcutOddCount (i+11*k) C)=3^(shortcutOddCount i B+7*k)
    rw [pow_add,←shortcutSlope_eq_three_pow,←shortcutSlope_eq_three_pow,rate]
  · rintro ⟨base,gain⟩ t
    apply (affine ..).mpr
    rw [base,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,gain,pow_add]

private theorem strides {k B C u v : ℕ} (balances : ∀ t, Balance k (B+u*t) (C+v*t)) :
    3^(7*k)*v=2^(11*k)*u := by
  have zero:=balances 0
  have one:=balances 1
  simp only [Balance,mass,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at one zero
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<139)
  nlinarith only [one,zero]

/-- An arbitrary full arithmetic progression of balanced pairs contains a
compatible cylinder at the given clocks. -/
theorem of_progression {k i B C u v : ℕ} (positive : 0<u)
    (balances : ∀ t, Balance k (B+u*t) (C+v*t))
    (meets : ∀ t, T^[i] (B+u*t)=T^[i+11*k] (C+v*t)) : Cylinder k i B C := by
  have rates:=strides balances
  apply two_points positive
  · simpa only [Hit,Nat.mul_zero,Nat.add_zero] using meets 0
  · have raw:=meets (2^i*3^(7*k))
    apply (show Hit k i B C u from ?_)
    unfold Hit
    convert raw using 1
    · congr 2; ring
    · congr 2
      rw [pow_add,show v*(2^i*3^(7*k))=2^i*(3^(7*k)*v) by ring,rates]
      ring

private theorem binary_order (a h : ℕ) : (2^a*3^h).factorization 2=a := by
  have odd:=Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=h))
  have unit : ¬2∣3^h := by omega
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd unit,Nat.add_zero]

/-- Even if the child clock is freely chosen, every uniform affine
meeting forces exactly eleven extra ticks per primitive step. -/
theorem clocks {k i j B C u v : ℕ} (positive : 0<u)
    (balances : ∀ t, Balance k (B+u*t) (C+v*t))
    (meets : ∀ t, T^[i] (B+u*t)=T^[j] (C+v*t)) : j=i+11*k ∧ Cylinder k i B C := by
  have rates:=strides balances
  have start:=meets 0
  simp only [Nat.mul_zero,Nat.add_zero] at start
  have large:=meets (2^(i+j))
  rw [show u*2^(i+j)=2^i*(2^j*u) by rw [pow_add];ring,
    show v*2^(i+j)=2^j*(2^i*v) by rw [pow_add];ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow,start] at large
  have slopes:=Nat.add_left_cancel large
  have eq : 2^j*3^(shortcutOddCount i B+7*k)=2^(i+11*k)*3^shortcutOddCount j C := by
    apply Nat.eq_of_mul_eq_mul_right positive
    rw [pow_add,pow_add,←shortcutSlope_eq_three_pow,←shortcutSlope_eq_three_pow]
    calc
      _=(shortcutSlope i B*(2^j*u))*3^(7*k) := by ring
      _=(shortcutSlope j C*(2^i*v))*3^(7*k) := by rw [slopes]
      _=(2^i*shortcutSlope j C)*(3^(7*k)*v) := by ring
      _=_ := by rw [rates];ring
  have order:=congrArg (fun n:ℕ=>n.factorization 2) eq
  change (2^j*3^(shortcutOddCount i B+7*k)).factorization 2=
    (2^(i+11*k)*3^shortcutOddCount j C).factorization 2 at order
  rw [binary_order,binary_order] at order
  subst j
  exact ⟨rfl,of_progression positive balances meets⟩

/-- The two endpoints have one common cofactor, after all imposed binary
digits at the parent and all primitive return factors are removed. -/
theorem cofactors {k B C d : ℕ} (balance : Balance k B C) (phase : 2^d∣mass B) :
    ∃ q, mass B=2^d*(3^(7*k)*q) ∧ mass C=2^(d+11*k)*q := by
  obtain ⟨a,eq⟩:=phase
  have div : 3^(7*k)∣2^(11*k+d)*a := by
    refine ⟨mass C,?_⟩
    rw [pow_add,Nat.mul_assoc,←eq]
    exact balance.symm
  obtain ⟨q,qeq⟩:=((by decide : Nat.Coprime 3 2).pow (7*k) (11*k+d)).dvd_of_dvd_mul_left div
  refine ⟨q,by rw [eq,qeq],?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^(7*k))
  change 3^(7*k)*mass C=2^(11*k)*mass B at balance
  rw [balance,eq,qeq,pow_add]
  ring

/-- Exact odd-count test for every known dyadic prefix of the initial mass. -/
theorem prefix_cost {k i B C d : ℕ} (balance : Balance k B C)
    (all : Cylinder k i B C) (phase : 2^d∣mass B) (room : d≤ i) :
    shortcutOddCount i B+7*k≤(ref (11*k+d)).2+(i-d) := by
  obtain ⟨q,_,child⟩:=cofactors balance phase
  rw [Nat.add_comm d (11*k)] at child
  have known:=(track child (i:=11*k+d) (le_refl _)).1
  have split:=shortcutOddCount_add (11*k+d) (i-d) C
  rw [show 11*k+d+(i-d)=i+11*k by omega,known] at split
  have left:=shortcutOddCount_le (i-d) (T^[11*k+d] C)
  have eq:=(cylinder_iff.mp all).2
  omega

/-- In particular depth never exceeds the parent's even count plus two. -/
theorem depth_bound {k i B C : ℕ} (balance : Balance k B C) (all : Cylinder k i B C) :
    69*k≤68*(i-shortcutOddCount i B)+169 ∧ k≤ i-shortcutOddCount i B+2 := by
  have need:=prefix_cost balance all (d:=0) (by simp) (Nat.zero_le i)
  simp only [Nat.add_zero,Nat.sub_zero] at need
  have cap:=envelope k
  have room:=shortcutOddCount_le i B
  omega

/-- If the initial clock fits its full dyadic center prefix, every
nontrivial putative meeting cylinder would make the rational center
return to itself with incompatible odd frequency. -/
theorem centered {k i B C : ℕ} (balance : Balance k B C) (all : Cylinder k i B C)
    (phase : 2^i∣mass B) : k=0 := by
  obtain ⟨q,parent,child⟩:=cofactors balance phase
  obtain ⟨bo,bpos⟩:=track parent (i:=i) (le_refl _)
  obtain ⟨co,cpos⟩:=track child (i:=i+11*k) (le_refl _)
  obtain ⟨hit,odds⟩:=cylinder_iff.mp all
  have gain : (ref (i+11*k)).2=(ref i).2+7*k := by omega
  simp only [Nat.sub_self,pow_zero,one_mul] at bpos cpos
  rw [hit] at bpos
  have rate : (3:ℤ)^(ref i).2*(↑(3^(7*k)*q):ℤ)=3^(ref (i+11*k)).2*(q:ℤ) := by
    push_cast
    rw [gain,pow_add]
    ring
  rw [rate] at bpos
  have same : (ref (i+11*k)).1=(ref i).1 := by omega
  have freq:=recurrence same gain
  omega

set_option maxRecDepth 6000 in
private theorem window45 : ∀ k : Fin 31, 24≤k.val →
    (ref (11*k.val+4)).2+41<17+7*k.val := by decide +kernel

/-- The initial lower clock and four forced dyadic digits of the 45/56/67
example already exclude every extension with the same initial clock
to depth 24 or greater. -/
theorem clock45 {k B C : ℕ} (balance : Balance k B C) (all : Cylinder k 45 B C)
    (odds : shortcutOddCount 45 B=17) (phase : 16∣mass B) : k≤23 := by
  have coarse:=(depth_bound balance all).2
  have fine:=prefix_cost balance all (d:=4) phase (by decide)
  rw [odds] at coarse fine
  by_contra! large
  exact (window45 ⟨k,by omega⟩ (show 24≤k by omega)).not_ge fine

#print axioms cylinder_iff
#print axioms of_progression
#print axioms clocks
#print axioms depth_bound
#print axioms centered
#print axioms clock45
end CollatzConjecture.OriginalPrimitiveClockObstruction
