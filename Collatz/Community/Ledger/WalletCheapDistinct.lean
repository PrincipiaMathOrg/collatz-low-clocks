import Collatz.Community.Ledger.WalletOddDrift
namespace CollatzConjecture.WalletCheapDistinct
open Finset WalletPairedWords WalletAffineCashCount WalletOddDrift
set_option maxHeartbeats 450000

private theorem margin {l : ℕ} (large : 16 ≤ l) : 4*(1+80*l)<2^l := by
  induction l,large using Nat.le_induction with
  | base => decide
  | succ l ha ih => rw [pow_succ];omega

private theorem room {k l : ℕ} (pos : 0<k) (large : 16 ≤ l) :
    (2*(2^(79*l)+2^(78*l)))*(k+depth l)<2^(depth l)*k := by
  let Q := 2^(79*l)
  have lo : 2^(78*l) ≤ Q := Nat.pow_le_pow_right (by decide) (by omega)
  have k1 : 1 ≤ k := pos
  have dmul : 80*l ≤ k*(80*l) := by simpa using Nat.mul_le_mul_right (80*l) k1
  have h : k+depth l ≤ k*(1+80*l) := by dsimp [depth];rw [Nat.mul_add,Nat.mul_one];omega
  have up : 2*(2^(79*l)+2^(78*l)) ≤ 4*Q := by change 2*(Q+2^(78*l))≤4*Q;omega
  calc
    _ ≤ (4*Q)*(k*(1+80*l)) := Nat.mul_le_mul up h
    _ = (Q*k)*(4*(1+80*l)) := by ring
    _ < (Q*k)*2^l := Nat.mul_lt_mul_of_pos_left (margin large) (Nat.mul_pos (Nat.two_pow_pos _) pos)
    _ = _ := by dsimp only [Q,depth];rw [show 80*l=79*l+l by omega,pow_add];ring

def Cost (p : Arm) (d C r : ℕ) := ∀ n, let z:=r+2^d*n; C*shortcutStep^[d] (val p z)<z
def tilted (p q : Arm) (d r : ℕ) := p.slope*shortcutSlope d (val p r) < q.slope*shortcutSlope d (val q r)

theorem choice {p q : Arm} {k l C : ℕ} (pos : 0<k) (ratio : q.slope=p.slope*3^k)
    (large : 16≤l) (cashP : C*(p.base+p.slope+2^l)<2^(2*l))
    (cashQ : C*(q.base+q.slope+2^l)<2^(2*l)) :
    ∃ r<2^(depth l), tilted p q (depth l) r ∧ Cost p (depth l) C r ∧ Cost q (depth l) C r := by
  let bad:=exceptional p l ∪ exceptional q l
  have size : bad.card ≤ 2*(2^(79*l)+2^(78*l)) :=
    (card_union_le ..).trans ((Nat.add_le_add (count p l) (count q l)).trans_eq (by ring))
  have bound:=(Nat.mul_le_mul_right (k+depth l) size).trans_lt (room pos large)
  obtain ⟨r,rb,clean,diff⟩:=find (p:=p) (q:=q) bad bound
  have miss : r∉exceptional p l ∧ r∉exceptional q l := by simpa only [bad,mem_union,not_or] using clean
  have compare : (3:ℕ)^(odds p (depth l) r)<3^(k+odds q (depth l) r) := Nat.pow_lt_pow_right (by decide) diff
  have positive:=Odd.pos p.odd
  refine ⟨r,rb,?_,all_cash p l C r rb miss.1 cashP,all_cash q l C r rb miss.2 cashQ⟩
  unfold tilted;rw [ratio,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,Nat.mul_assoc]
  rw [pow_add] at compare;exact Nat.mul_lt_mul_of_pos_left compare positive

theorem cheap {p q : Arm} {l C : ℕ} (slope : p.slope<q.slope) (large : 16≤l)
    (cashP : C*(p.base+p.slope+2^l)<2^(2*l)) (cashQ : C*(q.base+q.slope+2^l)<2^(2*l)) :
    ∃ r<2^(depth l), tilted p q (depth l) r ∧ Cost p (depth l) C r ∧ Cost q (depth l) C r := by
  let bad:=exceptional p l ∪ exceptional q l
  have size : bad.card ≤ 2*(2^(79*l)+2^(78*l)) :=
    (card_union_le ..).trans ((Nat.add_le_add (count p l) (count q l)).trans_eq (by ring))
  have bound:=(Nat.mul_le_mul_right (1+depth l) size).trans_lt (room (k:=1) (by decide) large)
  obtain ⟨r,rb,clean,diff⟩:=find (p:=p) (q:=q) bad bound
  have miss : r∉exceptional p l ∧ r∉exceptional q l := by simpa only [bad,mem_union,not_or] using clean
  have compare : (3:ℕ)^(odds p (depth l) r)≤3^(odds q (depth l) r) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨r,rb,?_,all_cash p l C r rb miss.1 cashP,all_cash q l C r rb miss.2 cashQ⟩
  unfold tilted;rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow]
  exact (Nat.mul_lt_mul_of_pos_right slope (by positivity)).trans_le (Nat.mul_le_mul_left _ compare)

private theorem bill {z C l : ℕ} (zsmall : z ≤ l) (csmall : 2*C ≤ l) :
    C*(z+2^l)<2^(2*l) := by
  have b : l<2^l:=Nat.lt_two_pow_self
  have f : z+2^l ≤ 2*2^l := by omega
  calc
    _ ≤ C*(2*2^l) := Nat.mul_le_mul_left _ f
    _ = (2*C)*2^l := by ring
    _ < 2^l*2^l := Nat.mul_lt_mul_of_pos_right (csmall.trans_lt b) (Nat.two_pow_pos _)
    _ = 2^(2*l) := by rw [←pow_add,show l+l=2*l by omega]

theorem exists_clock {p q : Arm} (slope : p.slope<q.slope) (H C : ℕ) :
   ∃ d≥H, ∃ r<2^d, tilted p q d r ∧ Cost p d C r ∧ Cost q d C r := by
  let l:=16+H+2*C+p.base+p.slope+q.base+q.slope
  have easy (z : ℕ) (h : z ≤ l) := bill (C:=C) h (show 2*C ≤ l by dsimp only [l];omega)
  exact ⟨depth l,by dsimp only [depth,l];omega,cheap slope (by dsimp [l];omega)
    (easy _ (by dsimp only [l];omega)) (easy _ (by dsimp only [l];omega))⟩
#print axioms choice
#print axioms exists_clock
end CollatzConjecture.WalletCheapDistinct
