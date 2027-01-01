import Collatz.Community.Ledger.WalletPureClockBarrier
namespace CollatzConjecture.WalletPurePointwise
open WalletPairedWords (Arm val)
open WalletUnequalClocks (speed word Contact)
open WalletPointwiseClocks (Tag)
open WalletPureClockBarrier (Related)
set_option maxHeartbeats 600000
theorem same {p q : Arm} {H t K : ℕ} (rel : Related p q) (kp : 0<K) (bp : p.base<K*p.slope)
    (bq : q.base<K*q.slope) (hit : Contact p q H H t) (big : K*2^H ≤ t) : Tag p q H t:=by
  let r:=t%2^H;let n:=t/2^H
  by_cases equal : speed p H H r=speed q H H r
  · have shape : r+2^H*n=t :=Nat.mod_add_div ..
    unfold Contact at hit;rw [←shape,word p le_rfl,word q le_rfl,equal] at hit
    exact ⟨Nat.add_right_cancel hit,by simpa only [speed,Nat.sub_self,pow_zero,Nat.mul_one,WalletPairedWords.val] using equal⟩
  · have bound:=WalletPureClockBarrier.size rel kp bp bq le_rfl hit equal
    simp only [Nat.sub_self,Nat.add_zero] at bound;exact False.elim (bound.not_ge big)
theorem lag {p q : Arm} {i j H g t K : ℕ} (rel : Related p q) (kp : 0<K)
    (bp : p.base<K*p.slope) (bq : q.base<K*q.slope) (hi : i ≤ H) (hj : j ≤ H)
    (nearL : i ≤ j+g) (nearR : j ≤ i+g) (big : K*2^(H+g) ≤ t) (meet : Contact p q i j t) : i=j :=by
  have order {p q : Arm} {i j : ℕ} (rule : Related p q) (low : p.base<K*p.slope) (high : q.base<K*q.slope)
      (il : i<j) (bound : j ≤ H) (near : j ≤ i+g) (hit : Contact p q i j t) : False :=by
    have e:=WalletPureClockBarrier.size rule kp low high il.le hit (WalletUnequalClocks.different il le_rfl)
    exact e.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (show j+(j-i) ≤ H+g by omega))).trans big)
  rcases Nat.lt_trichotomy i j with low|equal|high
  · exact False.elim (order rel bp bq low hj nearR meet)
  · exact equal
  · exact False.elim (order (WalletPureClockBarrier.symmetric rel) bq bp high hi nearL meet.symm)
theorem chart {p q : Arm} {f g : ℕ→ℕ} {c H D t K : ℕ}
    (left : ∀t,shortcutStep^[c] (f t)=val p t) (right : ∀t,shortcutStep^[c] (g t)=val q t)
    (rel : Related p q) (kp : 0<K) (bp : p.base<K*p.slope) (bq : q.base<K*q.slope)
    (high : K*2^((H+c)+D) ≤ t) :
    (∃ i≤H+c,∃ j≤H+c,i ≤ j+D ∧ j ≤ i+D ∧ shortcutStep^[i] (f t)=shortcutStep^[j] (g t)) ↔ Tag p q H t:=by
  constructor
  · rintro ⟨i,hi,j,hj,li,ri,hit⟩
    have commute (a v : ℕ) : shortcutStep^[c] (shortcutStep^[a] v)=shortcutStep^[a] (shortcutStep^[c] v):=by
      rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm]
    have transported:=congrArg (shortcutStep^[c]) hit
    rw [commute i (f t),commute j (g t),left,right] at transported
    have eq:=lag rel kp bp bq hi hj li ri high transported
    subst j;have steps:=WalletMergeClasses.propagate hi hit
    rw [Function.iterate_add_apply,Function.iterate_add_apply,left,right] at steps
    apply same rel kp bp bq steps
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (show H ≤ H+c+D by omega))).trans high
  · intro tagged;have all:=WalletMergeClasses.all tagged 1 (t/2^H)
    simp only [Nat.mul_one,Nat.mod_add_div] at all
    refine ⟨H+c,le_rfl,H+c,le_rfl,by omega,by omega,?_⟩
    rw [Function.iterate_add_apply,Function.iterate_add_apply,left,right];exact all
#print axioms chart
end CollatzConjecture.WalletPurePointwise
