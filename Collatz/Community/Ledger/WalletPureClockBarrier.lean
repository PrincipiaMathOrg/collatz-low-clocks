import Collatz.Community.Ledger.WalletPointwiseClocks
namespace CollatzConjecture.WalletPureClockBarrier
open WalletPairedWords (Arm val)
open WalletUnequalClocks (speed word Contact)
open private intercept from Collatz.Community.Ledger.WalletDistinctRate
set_option maxHeartbeats 650000
def Related (p q : Arm) := ∃ a x y : ℕ,0<a ∧ p.slope=a*3^x ∧ q.slope=a*3^y
theorem symmetric {p q : Arm} : Related p q → Related q p := by
  rintro ⟨a,x,y,ap,h,g⟩;exact ⟨a,y,x,ap,g,h⟩
theorem head (p : Arm) {i H r K : ℕ} (hi : i ≤ H) (rb : r<2^H) (kp : 0<K) (base : p.base<K*p.slope) :
    shortcutStep^[i] (val p r)<speed p i H r*K := by
  let w:=p.slope*2^(H-i)*K
  have conv : 2^i*w=p.slope*(2^H*K) := by
    dsimp only [w];rw [show 2^H=2^i*2^(H-i) by rw [←pow_add,show i+(H-i)=H by omega]];ring
  have front : r+K ≤ 2^H*K := by
    have span:=Nat.mul_le_mul_right K (show r+1 ≤ 2^H from rb)
    rw [Nat.add_mul,Nat.one_mul] at span
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right r kp) K).trans span
  have h : val p r<2^i*w := by
    rw [conv];unfold val
    calc
      _ < K*p.slope+p.slope*r := Nat.add_lt_add_right base _
      _ = p.slope*(r+K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ front
  exact ((shortcutIterate_lt_slope_mul_iff i (val p r) w).mpr h).trans_eq (by dsimp [w,speed];ring)

theorem size {p q : Arm} {i j t K : ℕ} (rel : Related p q) (kp : 0<K)
    (bp : p.base<K*p.slope) (bq : q.base<K*q.slope) (ij : i ≤ j) (hit : Contact p q i j t)
    (apart : speed p i j (t%2^j)≠speed q j j (t%2^j)) :
    t<K*2^(j+(j-i)) :=by
  obtain ⟨a,x,y,ap,ls,hs⟩:=rel
  let r:=t%2^j;let n:=t/2^j;let z:=2^(j-i)
  let b:=z*3^(x+shortcutOddCount i (val p r));let c:=1*3^(y+shortcutOddCount j (val q r))
  have lf : speed p i j r=a*b := by dsimp [speed,b,z];rw [ls,shortcutSlope_eq_three_pow,pow_add];ring
  have hf : speed q j j r=a*c := by dsimp [speed,c];rw [hs,shortcutSlope_eq_three_pow,pow_add];simp;ring
  have rb : r<2^j:=Nat.mod_lt _ (Nat.two_pow_pos _)
  have eq : r+2^j*n=t:=Nat.mod_add_div ..
  unfold Contact at hit;rw [←eq,word p ij,word q le_rfl] at hit
  have l:=head p ij rb kp bp;have h:=head q (i:=j) le_rfl rb kp bq
  rw [lf,hf] at hit;rw [lf] at l;rw [hf] at h
  change speed p i j r≠speed q j j r at apart;rw [lf,hf] at apart
  have z0 : 1 ≤ z:=Nat.two_pow_pos _
  have limit : n<z*K := by
    rcases Nat.lt_or_gt_of_ne apart with lt|gt
    · apply intercept hit.symm lt l
      have core : b ≤ z*(c-b) := WalletDistinctRate.gap z0 le_rfl (Nat.lt_of_mul_lt_mul_left lt)
      rw [←Nat.mul_sub];exact (Nat.mul_le_mul_left a core).trans_eq (by ring)
    · apply intercept hit gt h
      have core : c ≤ z*(b-c) := WalletDistinctRate.gap le_rfl z0 (Nat.lt_of_mul_lt_mul_left gt)
      rw [←Nat.mul_sub];exact (Nat.mul_le_mul_left a core).trans_eq (by ring)
  have last : t<2^j*(z*K) := by
    calc
      t < 2^j*(n+1) := by rw [←eq,Nat.mul_add,Nat.mul_one];omega
      _ ≤ _ := Nat.mul_le_mul_left _ limit
  exact last.trans_eq (by dsimp [z];rw [pow_add];ring)
#print axioms size
end CollatzConjecture.WalletPureClockBarrier
