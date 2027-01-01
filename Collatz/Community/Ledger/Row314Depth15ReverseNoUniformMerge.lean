import Collatz.Community.Ledger.Row314Depth15ReverseSquareContacts

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000

namespace CollatzConjecture.Row314Depth15ReverseNoUniformMerge

open Function
open Row314Depth15ReverseSquareContacts (anchor buyer signed_address)

private abbrev step := shortcutRationalNumeratorStep 1
private def cycle : List ℤ := [-25,-37,-55,-82,-41,-61,-91,-136,-68,-34,-17]

private theorem cycle_step {x : ℤ} (mem : x∈cycle) : step x∈cycle := by
  simp only [cycle,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem cycle_iter {x : ℤ} (mem : x∈cycle) (n : ℕ) : step^[n] x∈cycle := by
  induction n with
  | zero => exact mem
  | succ n ih => rw [iterate_succ_apply']; exact cycle_step ih

private theorem fixed_iter (n : ℕ) : step^[n] (-1)=-1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih]; decide +kernel

theorem anchor_arms_ne (j : ℕ) : step^[j] anchor≠step^[j] (9*anchor-1) := by
  intro same
  have after := congrArg (step^[213]) same
  rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm 213 j,
    iterate_add_apply,iterate_add_apply] at after
  rw [show step^[213] anchor=-1 by decide +kernel,fixed_iter,
    show step^[213] (9*anchor-1)=-25 by decide +kernel] at after
  have inside := cycle_iter (x:=-25) (by decide +kernel) j
  rw [←after] at inside
  exact (by decide +kernel : (-1:ℤ)∉cycle) inside

private def lowCoeff (j : ℕ) : ℤ :=
  3^(shortcutRationalOddCount 1 j anchor)*(2^213*43046721*3^8)

private def upCoeff (j : ℕ) : ℤ :=
  3^(shortcutRationalOddCount 1 j (9*anchor-1))*(9*(2^213*43046721*3^8))

private theorem positive_buyer (z : ℕ) : 0<buyer z := Nat.add_pos_left (by decide) _

private theorem shifted (j w : ℕ) (positive : 0<w) :
    ((shortcutStep^[j] (buyer (2^j*w-1)) : ℕ):ℤ) =
      step^[j] anchor+lowCoeff j*w ∧
    ((shortcutStep^[j] (9*buyer (2^j*w-1)-1) : ℕ):ℤ) =
      step^[j] (9*anchor-1)+upCoeff j*w := by
  let t := 2^j*w-1
  have multPos : 0<(2:ℕ)^j*w := Nat.mul_pos (Nat.two_pow_pos _) positive
  have param : t+1=2^j*w := Nat.sub_add_cancel multPos
  have castParam : (t:ℤ)+1=(2:ℤ)^j*w := by exact_mod_cast param
  have lo : (buyer t:ℤ)=anchor+2^j*((2^213*43046721*3^8)*w) := by
    rw [signed_address,castParam]
    ring
  have hi : ((9*buyer t-1:ℕ):ℤ)=(9*anchor-1)+2^j*((9*(2^213*43046721*3^8))*w) := by
    rw [Nat.cast_sub (by have h := positive_buyer t; omega),Nat.cast_mul,Nat.cast_ofNat,lo]
    ring
  change ((shortcutStep^[j] (buyer t):ℕ):ℤ)=_ ∧
    ((shortcutStep^[j] (9*buyer t-1):ℕ):ℤ)=_
  constructor
  · rw [←one_mul ((shortcutStep^[j] (buyer t):ℕ):ℤ),
      ←shortcutRationalNumeratorIterate_mul_nat (by decide : (1:ℤ)%2=1),one_mul,lo,
      shortcutRationalNumeratorIterate_add_pow]
    unfold lowCoeff
    ring
  · rw [←one_mul ((shortcutStep^[j] (9*buyer t-1):ℕ):ℤ),
      ←shortcutRationalNumeratorIterate_mul_nat (by decide : (1:ℤ)%2=1),one_mul,hi,
      shortcutRationalNumeratorIterate_add_pow]
    unfold upCoeff
    ring

/-- No single clock merges the two original arms on the entire progression.
The negative anchor is approached within that progression in the 2-adic topology. -/
theorem no_uniform_merge (j : ℕ) :
    ¬(∀ z : ℕ, shortcutStep^[j] (buyer z)=shortcutStep^[j] (9*buyer z-1)) := by
  intro merges
  obtain ⟨lo1,hi1⟩ := shifted j 1 (by decide)
  obtain ⟨lo2,hi2⟩ := shifted j 2 (by decide)
  have h1 := congrArg (fun m : ℕ => (m:ℤ)) (merges (2^j*1-1))
  have h2 := congrArg (fun m : ℕ => (m:ℤ)) (merges (2^j*2-1))
  rw [lo1,hi1] at h1
  rw [lo2,hi2] at h2
  apply anchor_arms_ne j
  linear_combination 2*h1-h2

#print axioms anchor_arms_ne
#print axioms no_uniform_merge
end CollatzConjecture.Row314Depth15ReverseNoUniformMerge
