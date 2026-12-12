import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus

/-! The exact 99/100 ballot barrier for every original full-horizon
live source at least 615, with an elementary integer Bernoulli bound. -/
namespace CollatzConjecture.RegistryLiveBarrier
open FullHorizonOccupancy

private theorem bernoulli (N k : ℕ) (hk : k≤N) :
    (N+1-k)*(N+1)^k ≤ (N+1)*N^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pred := ih (by omega)
    have eq : N+1-k=(N-k)+1 := by omega
    have mul : (N-k)*(N+1) ≤ (N+1-k)*N := by rw [eq];nlinarith only [Nat.sub_le N k]
    have decr : N+1-(k+1)=N-k := by omega
    rw [decr,pow_succ,pow_succ]
    calc
      _ = ((N-k)*(N+1))*(N+1)^k := by ring
      _ ≤ ((N+1-k)*N)*(N+1)^k := Nat.mul_le_mul_right _ mul
      _ = ((N+1-k)*(N+1)^k)*N := by ring
      _ ≤ ((N+1)*N^k)*N := Nat.mul_le_mul_right _ pred
      _ = _ := by ring

private theorem horizon_bound {n : ℕ} (large : 615≤n) :
    100*(Nat.log2 n+1) ≤ 3*n+1 := by
  have shell (j : ℕ) (hj : 9≤j) : 100*(j+1) ≤ 3*2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ];nlinarith
  have pos : n≠0 := by omega
  have jbig : 9≤Nat.log2 n := (Nat.le_log2 pos).mpr (by norm_num;omega)
  have jl : 2^Nat.log2 n ≤ n := (Nat.le_log2 pos).mp le_rfl
  have h := shell _ jbig
  omega

/-- A literal survivor can lose at most one percent of its
multiplicative slope, uniformly through its full original horizon. -/
theorem physical_99 {n i : ℕ} (large : 615≤n) (live : Live n)
    (clock : i≤Nat.log2 n+1) : 99*2^i ≤ 100*3^(shortcutOddCount i n) := by
  let o := shortcutOddCount i n
  have ok : o ≤ i := shortcutOddCount_le i n
  have cap : 100*o ≤ 3*n+1 := (Nat.mul_le_mul_left 100 (ok.trans clock)).trans (horizon_bound large)
  have bs := bernoulli (3*n) o (by omega)
  have cross : 99*(3*n+1)^o ≤ 100*(3*n)^o := by
    have same : 3*n+1-o+o=3*n+1 := Nat.sub_add_cancel (by omega)
    have comp : 99*(3*n+1) ≤ 100*(3*n+1-o) := by omega
    have p := Nat.mul_le_mul_right ((3*n+1)^o) comp
    have q := Nat.mul_le_mul_left 100 bs
    have tq : (3*n+1)*(99*(3*n+1)^o) ≤ (3*n+1)*(100*(3*n)^o) := by nlinarith only [p,q]
    exact Nat.le_of_mul_le_mul_left tq (by omega)
  have scaled := scaled_orbit_prefix n i n (fun j hj=>live.2 j (by omega))
  have stop := live.2 i clock
  have cmp := (Nat.mul_le_mul_left (2^i*n^o) stop).trans scaled
  have crude := Nat.le_of_mul_le_mul_right cmp live.1
  have left := (Nat.mul_le_mul_left 99 crude).trans cross
  rw [mul_pow] at left
  have final : (99*2^i)*n^o ≤ (100*3^o)*n^o := by simpa only [Nat.mul_assoc] using left
  exact Nat.le_of_mul_le_mul_right final (pow_pos live.1 _)

end CollatzConjecture.RegistryLiveBarrier
