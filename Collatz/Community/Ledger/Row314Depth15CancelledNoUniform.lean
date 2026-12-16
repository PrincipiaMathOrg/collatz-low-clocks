import Collatz.Community.Ledger.Row314Depth15CancelledExamples

set_option maxRecDepth 100000
set_option maxHeartbeats 150000000

namespace CollatzConjecture.Row314Depth15CancelledNoUniform

open Function
open private count_append from Collatz.Community.Ledger.Row314RationalLoopPowers
open Row314Depth15CancelledExamples

private abbrev step := shortcutRationalNumeratorStep 1
private abbrev odds := shortcutRationalOddCount 1

private def SignedMerge (a : ℤ) (j : ℕ) : Prop :=
  step^[j] a=step^[j] (9*a-1) ∧ (3:ℤ)^odds j a=9*3^odds j (9*a-1)

private theorem propagate {a : ℤ} {j : ℕ} (hit : SignedMerge a j) (n : ℕ) :
    SignedMerge a (j+n) := by
  obtain ⟨same,ratio⟩ := hit
  constructor
  · rw [Nat.add_comm j n,iterate_add_apply,iterate_add_apply,same]
  · unfold odds at ratio ⊢
    rw [count_append 1 a j n,count_append 1 (9*a-1) j n,same,pow_add,pow_add,ratio]
    ring

private theorem no_signed_merge {a : ℤ} {N : ℕ}
    (same : step^[N] a=step^[N] (9*a-1))
    (wrong : (3:ℤ)^odds N a≠9*3^odds N (9*a-1)) (j : ℕ) : ¬SignedMerge a j := by
  intro early
  have late := propagate early N
  rw [Nat.add_comm j N] at late
  have ratio := late.2
  unfold odds at ratio wrong
  rw [count_append 1 a N j,count_append 1 (9*a-1) N j,same,pow_add,pow_add] at ratio
  apply wrong
  apply mul_right_cancel₀ (show (3:ℤ)^odds j (step^[N] (9*a-1))≠0 by positivity)
  simpa only [mul_assoc] using ratio

private theorem affine_test {f : ℕ → ℕ} {a d : ℤ} (dpos : 0<d)
    (positive : ∀ z, 0<f z) (address : ∀ z, (f z:ℤ)=a+d*(z+1))
    {j : ℕ} (join : ∀ z, shortcutStep^[j] (f z)=shortcutStep^[j] (9*f z-1)) :
    SignedMerge a j := by
  have affine (w : ℕ) (wp : 0<w) :
      ((shortcutStep^[j] (f (2^j*w-1)) : ℕ):ℤ) =
        step^[j] a+((3:ℤ)^odds j a*d)*w ∧
      ((shortcutStep^[j] (9*f (2^j*w-1)-1) : ℕ):ℤ) =
        step^[j] (9*a-1)+(9*(3:ℤ)^odds j (9*a-1)*d)*w := by
    let z := 2^j*w-1
    have multPos : 0<(2:ℕ)^j*w := Nat.mul_pos (Nat.two_pow_pos _) wp
    have param : z+1=2^j*w := Nat.sub_add_cancel multPos
    have castParam : (z:ℤ)+1=(2:ℤ)^j*w := by exact_mod_cast param
    have lo : (f z:ℤ)=a+2^j*(d*w) := by rw [address,castParam]; ring
    have hi : ((9*f z-1:ℕ):ℤ)=(9*a-1)+2^j*(9*d*w) := by
      rw [Nat.cast_sub (by have h := positive z; omega),Nat.cast_mul,Nat.cast_ofNat,lo]
      ring
    change ((shortcutStep^[j] (f z):ℕ):ℤ)=_ ∧
      ((shortcutStep^[j] (9*f z-1):ℕ):ℤ)=_
    constructor
    · rw [←one_mul ((shortcutStep^[j] (f z):ℕ):ℤ),
        ←shortcutRationalNumeratorIterate_mul_nat (by decide : (1:ℤ)%2=1),one_mul,lo,
        shortcutRationalNumeratorIterate_add_pow]
      ring
    · rw [←one_mul ((shortcutStep^[j] (9*f z-1):ℕ):ℤ),
        ←shortcutRationalNumeratorIterate_mul_nat (by decide : (1:ℤ)%2=1),one_mul,hi,
        shortcutRationalNumeratorIterate_add_pow]
      ring
  obtain ⟨lo1,hi1⟩ := affine 1 (by decide)
  obtain ⟨lo2,hi2⟩ := affine 2 (by decide)
  have h1 := congrArg (fun t : ℕ => (t:ℤ)) (join (2^j*1-1))
  have h2 := congrArg (fun t : ℕ => (t:ℤ)) (join (2^j*2-1))
  rw [lo1,hi1] at h1
  rw [lo2,hi2] at h2
  constructor
  · linear_combination 2*h1-h2
  · apply mul_right_cancel₀ dpos.ne'
    linear_combination h2-h1

theorem no_uniform_of_joined_tail {f : ℕ → ℕ} {a d : ℤ} {N j : ℕ}
    (dpos : 0<d) (positive : ∀ z, 0<f z) (address : ∀ z, (f z:ℤ)=a+d*(z+1))
    (same : step^[N] a=step^[N] (9*a-1))
    (wrong : (3:ℤ)^odds N a≠9*3^odds N (9*a-1)) :
    ¬(∀ z, shortcutStep^[j] (f z)=shortcutStep^[j] (9*f z-1)) :=
  fun join => no_signed_merge same wrong j (affine_test dpos positive address join)

theorem no_uniform_of_disjoint_tail {f : ℕ → ℕ} {a d : ℤ} {N j p o : ℕ}
    (dpos : 0<d) (positive : ∀ z, 0<f z) (address : ∀ z, (f z:ℤ)=a+d*(z+1))
    (period_pos : 0<p)
    (lower : Row314BatchRationalReturns.Returns 1 a N p o)
    (upper : Row314BatchRationalReturns.Returns 1 (9*a-1) N p o)
    (apart : step^[N] a≠step^[N] (9*a-1)) :
    ¬(∀ z, shortcutStep^[j] (f z)=shortcutStep^[j] (9*f z-1)) := by
  intro join
  have hit := affine_test dpos positive address join
  have reach : j≤N+p*(j+1) := by
    have grows := Nat.le_mul_of_pos_left (j+1) period_pos
    omega
  have later : SignedMerge a (N+p*(j+1)) := by
    obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le reach
    rw [eq]
    exact propagate hit extra
  have lo := (Row314RationalLoopPowers.repeated lower (j+1)).1
  have hi := (Row314RationalLoopPowers.repeated upper (j+1)).1
  have equality := later.1
  change (shortcutRationalNumeratorStep 1)^[N+p*(j+1)] a =
    (shortcutRationalNumeratorStep 1)^[N+p*(j+1)] (9*a-1) at equality
  rw [lo,hi] at equality
  exact apart equality

theorem no_uniform_merge1 (j : ℕ) :
    ¬(∀ z, shortcutStep^[j] (parent1 z)=shortcutStep^[j] (9*parent1 z-1)) := by
  obtain ⟨lo,hi,cl,cu⟩ := signed_tail1
  intro join
  have h : SignedMerge signedAnchor1 j :=
    affine_test (by positivity) (fun _ => Nat.add_pos_left (by decide) _) signed_address1 join
  apply no_signed_merge (lo.trans hi.symm) (j:=j) _ h
  unfold odds
  rw [cl,cu]
  decide +kernel

theorem no_uniform_merge2 (j : ℕ) :
    ¬(∀ z, shortcutStep^[j] (parent2 z)=shortcutStep^[j] (9*parent2 z-1)) := by
  obtain ⟨lo,hi,cl,cu⟩ := signed_tail2
  intro join
  have h : SignedMerge signedAnchor2 j :=
    affine_test (by positivity) (fun _ => Nat.add_pos_left (by decide) _) signed_address2 join
  apply no_signed_merge (lo.trans hi.symm) (j:=j) _ h
  unfold odds
  rw [cl,cu]
  decide +kernel

#print axioms no_uniform_merge1
#print axioms no_uniform_merge2
end CollatzConjecture.Row314Depth15CancelledNoUniform
