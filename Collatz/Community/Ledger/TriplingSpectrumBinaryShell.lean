import Collatz.Community.Ledger.TriplingForwardEndpointResidual

/-! The original first request ray and the upper forward horizon use the same
initial trajectory. A sufficiently long odd run certifies both conclusions. -/
namespace CollatzConjecture.TriplingSpectrumAudit
open Function TriplingOneFamilySparseRequests
open private through_head odd_then_reserve reserve_growth from Collatz.Community.Ledger.TriplingFixedHeightSparse
open private drops_of_iterate from Collatz.Community.Ledger.TriplingForwardEndpointResidual

/-- The second representative used by the CRT construction lies in the
paper's original sparse set and fails the actual upper forward test. -/
theorem binary_shell_on_first_request (s k : ℕ) (kp : 0 < k)
    (dyadic : 2^(4*s+128) ∣ 17+243*k)
    (sizeBound : k < 2*(2^(4*s+128)*3^s)) :
    TriplingMersenneSupport.S (10+144*k) ∧
      ¬ TriplingForwardEndpointResidual.forwardTest (10+144*k) (9*(10+144*k)-1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kp)
  let B := 10+144*(u+1)
  let n := 615+576*u
  let m := 4*s+128
  let f := 2*s+64
  obtain ⟨w,form⟩ := dyadic
  change 17+243*(u+1)=2^m*w at form
  have wp : 0<w := by by_contra! zero; simp [show w=0 by omega] at form
  have center : 1039+972*u+1 = 2^(m+2)*w := by
    rw [pow_add]
    have : 2^m*2^2*w = 4*(2^m*w) := by ring
    omega
  have before : n < 2^(m+2)*w := by dsimp [n]; omega
  have growth := reserve_growth f (m+2) (by dsimp [m,f]; omega)
  rw [Nat.add_comm (m+2) f,pow_add] at growth
  have budget : 2^f*n ≤ 3^(m+2)*w-1 := by
    have strict := Nat.mul_lt_mul_of_pos_left before (by positivity : 0<2^f)
    have bulk := Nat.mul_le_mul_right w growth
    rw [Nat.mul_assoc] at bulk
    omega
  have run := odd_then_reserve n (m+2) f w wp (by omega) budget
  have total : drops n (f+(m+2)+4) n = false := by
    change drops (615+576*u) (f+(m+2)+4) (615+576*u) = false
    rw [through_head,show 1039+972*u = 2^(m+2)*w-1 by omega]
    exact run
  have three : 3^s ≤ 2^(2*s) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) s
  have scale := Nat.mul_le_mul_left (2^m) three
  rw [←pow_add] at scale
  have high : 0 < 2^(m+2*s) := by positivity
  have bound : n < 2^(m+2*s+12) := by
    change u+1 < 2*(2^m*3^s) at sizeBound
    dsimp only [n]
    rw [pow_add]
    change 615+576*u < 2^(m+2*s)*4096
    omega
  have length : n.size ≤ f+(m+2)+4 :=
    (Nat.size_le.mpr bound).trans (by dsimp [f]; omega)
  constructor
  · let head : RequestRay := ⟨615,576,154,144⟩
    have reg : TriplingMersenneSupport.paperRequests[0]? = some head := rfl
    rw [show 10+144*(u+1)=154+144*u by omega]
    change sparse Nat.size TriplingMersenneSupport.paperRequests (parent head u) = true
    apply sparse_of_request (List.mem_of_getElem? reg) (by decide)
    · change (154+144*u)%144=10; omega
    · change drops n n.size n=false
      cases eq : drops n n.size n with
      | false => rfl
      | true =>
        have yes := drops_mono n _ _ n length eq
        simp [total] at yes
  · rintro ⟨i,hi,pos,price⟩
    change i ≤ B.log2+1 at hi
    have boundB : B < 2^(m+2*s+12) := lt_trans (by dsimp [B,n]; omega) bound
    have log := (Nat.log2_lt (by dsimp [B]; omega : B≠0)).mpr boundB
    have headOrbit : shortcutStep^[2] n = 9*B-1 := by
      have e1 : shortcutStep (615+576*u) = 923+864*u := by
        rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
      have e2 : shortcutStep (923+864*u) = 1385+1296*u := by
        rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
      change shortcutStep (shortcutStep (615+576*u)) = 9*B-1
      rw [e1,e2]
      dsimp [B]; omega
    have orbit : shortcutStep^[i+2] n = shortcutStep^[i] (9*B-1) := by
      rw [Function.iterate_add_apply,headOrbit]
    change 0 < shortcutStep^[i] (9*B-1) at pos
    change 196609*shortcutStep^[i] (9*B-1) ≤ B at price
    have under : shortcutStep^[i] (9*B-1) < n := by
      have : B < n := by dsimp [B,n]; omega
      omega
    rw [←orbit] at pos under
    have yes := drops_of_iterate (by dsimp [f]; omega : i+2 ≤ f+(m+2)+4)
      pos under
    rw [total] at yes
    exact Bool.false_ne_true yes

#print axioms binary_shell_on_first_request
end CollatzConjecture.TriplingSpectrumAudit
