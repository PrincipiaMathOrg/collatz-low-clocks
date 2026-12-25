import Collatz.Community.Ledger.Ray40ElevenReturn

namespace CollatzConjecture.Ray40RowTenNecessity
open Function
open Ray40IntervalGeometry (terminal)
open Ray40IntervalCorePrice (old A row_fee)
open Ray40OddAbsoluteBudget (c)
open Row314CostedPointed (K)
open Ray40ElevenReturn (H Z Admissible D)
open private normalized from Collatz.Community.Ledger.Ray40ElevenReturn
open private wallet_chart from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000

private def rowIndex (d : ℕ) : ℕ := (196609*d-11)/288
private def rowAddress (d : ℕ) : ℕ := 10+288*rowIndex d
private abbrev charge : ℕ := K*A*196000

private theorem request_bounds {d : ℕ} (dp : 0<d) :
    196000*d≤rowAddress d ∧ rowAddress d<196609*d := by
  unfold rowAddress rowIndex
  omega

private theorem normalized_iterate {n q : ℕ} (gate : Admissible n q) :
    2048^n*Z (H^[n] q)=243^n*Z q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply H n q]
    have head := normalized gate.1
    have follow := ih gate.2
    calc
      _ = 2048*(2048^n*Z (H^[n] (H q))) := by rw [pow_succ' (2048:ℕ) n]; ring
      _ = 2048*(243^n*Z (H q)) := by rw [follow]
      _ = 243^n*(2048*Z (H q)) := by ring
      _ = _ := by rw [head,pow_succ (243:ℕ) n]; ring

private theorem lower_size {n q : ℕ} (gate : Admissible n q) :
    2*(243^n*q)≤2048^n*(2+3*(H^[n] q)) := by
  let M : ℕ := 2048^n
  let R : ℕ := 243^n
  let t := H^[n] q
  have identity : 1805*(M*t)+243*M=1805*(R*q)+243*R := calc
    _ = M*Z t := by unfold Z; ring
    _ = R*Z q := normalized_iterate gate
    _ = _ := by unfold Z; ring
  have cmp : R*q≤M*t+M := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(1805:ℕ))
    rw [Nat.mul_add]
    omega
  calc
    _ ≤ 2*(M*t+M) := Nat.mul_le_mul_left _ cmp
    _ = M*(2+2*t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left M (by omega)

private theorem wallet_upper {v w : ℕ} (wp : 0<w) (addr : terminal v=1+4^4240*w) :
    9*c v≤33*(4^4240*w) := by
  rw [wallet_chart addr]
  have minPow : 27 ≤ (4:ℕ)^4240 := (by decide : 27≤(4:ℕ)^3).trans
    (Nat.pow_le_pow_right (by decide) (by decide))
  have minW : 27≤4^4240*w := minPow.trans (Nat.le_mul_of_pos_right _ wp)
  omega

private theorem lower_fee {n v w L : ℕ} (wp : 0<w) (addr : terminal v=1+4^4240*w)
    (gate : Admissible n (3^4240*w))
    (cap : L*33*4^4240*2048^n < 18*charge*243^n*3^4240) :
    L*c v < old (rowAddress (2+3*(H^[n] (3^4240*w)))) := by
  let d := 2+3*(H^[n] (3^4240*w))
  have dp : 0<d := by dsimp only [d]; omega
  have estimate : charge*d≤K*A*rowAddress d := by
    simpa only [charge,Nat.mul_assoc] using Nat.mul_le_mul_left (K*A) (request_bounds dp).1
  have size := lower_size gate
  have total : 9*(L*c v)*2048^n < 9*(K*A*rowAddress d)*2048^n := calc
    _ = L*(9*c v)*2048^n := by ring
    _ ≤ L*(33*(4^4240*w))*2048^n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (wallet_upper wp addr))
    _ = (L*33*4^4240*2048^n)*w := by ring
    _ < (18*charge*243^n*3^4240)*w := Nat.mul_lt_mul_of_pos_right cap wp
    _ = (9*charge)*(2*(243^n*(3^4240*w))) := by ring
    _ ≤ (9*charge)*(2048^n*d) := Nat.mul_le_mul_left _ size
    _ = (9*(charge*d))*2048^n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ estimate)
  change L*c v < old (10+288*rowIndex d)
  rw [row_fee]
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right total)

private theorem at_120 : 33*4^4240*2048^120 < 18*charge*243^120*3^4240 := by decide +kernel

private theorem before_121 {n : ℕ} (short : n≤120) :
    33*4^4240*2048^n < 18*charge*243^n*3^4240 := by
  let t := 120-n
  have clock : n+t=120 := Nat.add_sub_of_le short
  have contraction : (243:ℕ)^t≤2048^t := Nat.pow_le_pow_left (by decide) _
  have cross : (33*4^4240*2048^n)*243^t < (18*charge*243^n*3^4240)*243^t := calc
    _ ≤ (33*4^4240*2048^n)*2048^t := Nat.mul_le_mul_left _ contraction
    _ = 33*4^4240*2048^120 := by rw [←clock,pow_add]; ring
    _ < 18*charge*243^120*3^4240 := at_120
    _ = _ := by rw [←clock,pow_add]; ring
  exact Nat.lt_of_mul_lt_mul_right cross

/-- The literal row-10 premise of the full cover at N=max of the two final
arms cannot be paid at the original c after at most 120 admissible returns. -/
theorem forbidden_full_request {n v w : ℕ} (short : n≤120) (wp : 0<w)
    (addr : terminal v=1+4^4240*w) (gate : Admissible n (3^4240*w)) :
    let d := 2+3*(H^[n] (3^4240*w))
    ∃ j : ℕ, 10+288*j<196609*d ∧ c v<old (10+288*j) := by
  dsimp only
  let d := 2+3*(H^[n] (3^4240*w))
  have dpos : 0<d := by dsimp only [d]; omega
  refine ⟨rowIndex d,(request_bounds dpos).2,?_⟩
  have cap : 1*33*4^4240*2048^n < 18*charge*243^n*3^4240 := by
    simpa only [one_mul] using before_121 short
  simpa only [one_mul,rowAddress,d] using lower_fee wp addr gate cap

/-- After only the first return, an actual requested row costs over ten to the
one hundred and ten times the fixed wallet. -/
theorem one_return_short {v w : ℕ} (wp : 0<w) (addr : terminal v=1+4^4240*w)
    (gate : Admissible 1 (3^4240*w)) :
    let d := 2+3*(H^[1] (3^4240*w))
    ∃ j : ℕ, 10+288*j<196609*d ∧ 10^110*c v<old (10+288*j) := by
  dsimp only
  let d := 2+3*(H^[1] (3^4240*w))
  have dpos : 0<d := by dsimp only [d]; omega
  exact ⟨rowIndex d,(request_bounds dpos).2,lower_fee wp addr gate (by decide +kernel)⟩

#print axioms forbidden_full_request
#print axioms one_return_short
end CollatzConjecture.Ray40RowTenNecessity
