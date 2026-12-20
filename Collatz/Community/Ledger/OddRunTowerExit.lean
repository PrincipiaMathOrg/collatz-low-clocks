import Collatz.Community.Ledger.PhysicalBinaryRank
import Collatz.Community.Ledger.TowerClockChart
import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Community.Ledger.CrestResidual4Member

/-!
# Odd-run exits at canonical crests congruent to five modulo eight

The two arms separate into an ordinary halving run and an ordinary odd run
after the existing three-step chart. The exit comparison applies to the
whole phase. Its original sparse budget can pay the lower terminal at large
depth, and the upper terminal can use any affordable forward drop.
-/

namespace CollatzConjecture.OddRunTowerExit

open Function
open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V label_iterate)

private theorem halvings (j q : ℕ) : shortcutStep^[j] (2^j*q)=q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply,
      show 2^(j+1)*q=2*(2^j*q) by rw [pow_succ]; ring,
      TowerJumpIsCollatz.ss_even _ (by omega),
      show 2*(2^j*q)/2=2^j*q by omega,
      ih]

/-- Every crest in this phase has a positive depth and an odd terminal
cofactor. The depth is computed by removing the first two factors of two. -/
theorem phase_depth {c : ℕ} (phase : c%8=5) :
    ∃ t q, 1≤t ∧ Odd q ∧ 3*c+1=2^(t+2)*q ∧
      (3*c+1).factorization 2=t+2 := by
  let D := (3*c+1)/8
  have hd : 8*D=3*c+1 := by dsimp [D]; omega
  have dp : 0<D := by omega
  obtain ⟨j,q,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd dp.ne'
  have eq : 3*c+1=2^((j+1)+2)*q := by
    rw [← hd,form,show (j+1)+2=j+3 by omega,pow_add]
    ring
  have qp : 0<q := by obtain ⟨k,hk⟩ := odd; omega
  have q2 : ¬2 ∣ q := by
    intro div
    have r := Nat.mod_eq_zero_of_dvd div
    have o := Nat.odd_iff.mp odd
    omega
  refine ⟨j+1,q,by omega,odd,eq,?_⟩
  rw [eq,Nat.factorization_mul (by positivity) qp.ne',Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd q2,
    Nat.add_zero]

/-- The lower arm halves to the odd cofactor. Both upper arms take the
same number of shortcuts, with every step after the three-step chart odd. -/
theorem exit_values {c t q : ℕ} (deep : 1≤t) (qp : 0<q)
    (strip : 3*c+1=2^(t+2)*q) :
    shortcutStep^[t+2] (c-1)=q ∧
    shortcutStep^[t+2] (3*c-1)=3^(t+1)*q-1 ∧
    shortcutStep^[t+2] (9*c-1)=3^(t+1)*q-1 := by
  obtain ⟨j,rfl⟩ : ∃ j, t=j+1 := ⟨t-1,by omega⟩
  have eq : 8*(2^j*q)=3*c+1 := by
    rw [strip,show j+1+2=j+3 by omega,pow_add]
    ring
  have phase : c%8=5 := by omega
  obtain ⟨_,lo,hi,gap⟩ := TowerClockChart.prefix_values phase eq
  have final : shortcutStep^[j] (9*(2^j*q)-1)=3^(j+1+1)*q-1 := by
    rw [show 9*(2^j*q)=2^j*(9*q) by ring,
      TriplingProfile214ThickOriginalS.odd_run_endpoint j (9*q) (by omega)]
    congr 1
    rw [pow_succ,pow_succ]
    ring
  have clock : j+1+2=j+3 := by omega
  refine ⟨?_,?_,?_⟩
  · rw [clock,iterate_add_apply,lo,halvings]
  · rw [clock,iterate_add_apply,hi,final]
  · rw [clock,iterate_add_apply,gap,final]

/-- The ordinary exit is an exact replacement for both labels throughout
the canonical phase. -/
theorem tower_iff_exit {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {s w t q : ℕ} (deep : 1≤t) (qp : 0<q)
    (strip : 3*(3^(s+2)*w)+1=2^(t+2)*q) :
    PhysicalBinaryRank.Tower P s w ↔ (P q ↔ P (3^(t+1)*q-1)) := by
  obtain ⟨lo,hi,_⟩ := exit_values deep qp strip
  unfold PhysicalBinaryRank.Tower
  rw [show 3^(s+3)*w=3*(3^(s+2)*w) by ring]
  refine iff_congr ?_ ?_
  · simpa only [lo] using label_iterate hp (t+2) (3^(s+2)*w-1)
  · simpa only [hi] using label_iterate hp (t+2) (3*(3^(s+2)*w)-1)

/-- The valuation specifies an exact replacement at every nonfree
canonical crest in this phase. -/
theorem tower_iff_phase {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {s w : ℕ} (phase : (3^(s+2)*w)%8=5) :
    ∃ t q, 1≤t ∧ Odd q ∧ 3*(3^(s+2)*w)+1=2^(t+2)*q ∧
      (3*(3^(s+2)*w)+1).factorization 2=t+2 ∧
      (PhysicalBinaryRank.Tower P s w ↔ (P q ↔ P (3^(t+1)*q-1))) := by
  obtain ⟨t,q,deep,odd,strip,depth⟩ := phase_depth phase
  have qp : 0<q := by obtain ⟨k,hk⟩ := odd; omega
  exact ⟨t,q,deep,odd,strip,depth,tower_iff_exit hp deep qp strip⟩

/-- Already at depth `s+20` the lower exit fits the minimum sparse cap
of this physical binary price. -/
theorem lower_fee {s w t q : ℕ} (wp : 0<w) (depth : s+20≤t)
    (strip : 3*(3^(s+2)*w)+1=2^(t+2)*q) :
    196609*q≤2*(2^s*w) := by
  let c := 3^(s+2)*w
  change 3*c+1=2^(t+2)*q at strip
  have cp : 0<c := Nat.mul_pos (by positivity) wp
  have hq : 2^t*q≤c := by
    have m : 2^(t+2)*q=4*(2^t*q) := by rw [pow_add]; ring
    omega
  have exp : 196609*9*3^s ≤ 2^(t+s+1) := by
    calc
      196609*9*3^s ≤ 2^21*4^s :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) s)
      _ = 2^(21+2*s) := by rw [pow_add,pow_mul]; rfl
      _ ≤ 2^(t+s+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine Nat.le_of_mul_le_mul_left (c := 2^t) ?_ (by positivity)
  calc
    2^t*(196609*q) = 196609*(2^t*q) := by ring
    _ ≤ 196609*c := Nat.mul_le_mul_left _ hq
    _ = (196609*9*3^s)*w := by dsimp [c]; rw [pow_add]; ring
    _ ≤ 2^(t+s+1)*w := Nat.mul_le_mul_right _ exp
    _ = 2^t*(2*(2^s*w)) := by rw [pow_add,pow_add]; ring

/-- With a paid lower terminal, a single affordable positive forward
representative of the upper terminal pays the original tower comparison. -/
theorem paid_of_forward_drop {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B s w t q j y : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B)
    (qp : 0<q) (deep : 1≤t) (strip : 3*(3^(s+2)*w)+1=2^(t+2)*q)
    (lo : 196609*q≤B) (yp : 0<y) (exit : shortcutStep^[j] (3^(t+1)*q-1)=y)
    (hi : 196609*y≤B) : PhysicalBinaryRank.Tower P s w := by
  apply (tower_iff_exit hp deep qp strip).mpr
  have qPaid := OneFamilyStepBridge.labels_of_sparse_below hp live below qp lo
  have yPaid := OneFamilyStepBridge.labels_of_sparse_below hp live below yp hi
  have tail : P (3^(t+1)*q-1) ↔ P y := by
    simpa only [exit] using label_iterate hp j (3^(t+1)*q-1)
  exact qPaid.trans (tail.trans yPaid).symm

/-- At deep lower exits an actual affordable forward drop suffices on the
whole phase under the literal original sparse Below. -/
theorem paid_of_deep_forward_drop {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B s w t q j y : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B)
    (wp : 0<w) (qp : 0<q) (depth : s+20≤t) (price : 2*(2^s*w)≤B)
    (strip : 3*(3^(s+2)*w)+1=2^(t+2)*q)
    (yp : 0<y) (exit : shortcutStep^[j] (3^(t+1)*q-1)=y)
    (hi : 196609*y≤B) : PhysicalBinaryRank.Tower P s w :=
  paid_of_forward_drop hp live below qp (by omega) strip
    ((lower_fee wp depth strip).trans price) yp exit hi

/-- A terminal even run with literal paid endpoints gives an explicit
certificate, including cases with depth below the uniform cutoff. -/
theorem paid_of_terminal_halvings {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B s w t q e b : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B)
    (qp : 0<q) (deep : 1≤t) (strip : 3*(3^(s+2)*w)+1=2^(t+2)*q)
    (terminal : 3^(t+1)*q=1+2^e*b) (bp : 0<b)
    (lo : 196609*q≤B) (hi : 196609*b≤B) : PhysicalBinaryRank.Tower P s w := by
  refine paid_of_forward_drop hp (j:=e) live below qp deep strip lo bp ?_ hi
  rw [show 3^(t+1)*q-1=2^e*b by omega,halvings]

/-- The two depth bounds alone guarantee both fees, independently of the
odd cofactor. The two explicit shortcut clocks are `t+2` and `t+2+e`. -/
theorem paid_of_deep_halvings {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B s w t q e b : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B)
    (wp : 0<w) (qp : 0<q) (depth : s+20≤t) (price : 2*(2^s*w)≤B)
    (strip : 3*(3^(s+2)*w)+1=2^(t+2)*q)
    (terminal : 3^(t+1)*q=1+2^e*b) (enough : 2*(t+1)≤e) :
    PhysicalBinaryRank.Tower P s w := by
  have bp : 0<b := by
    by_contra! bad
    simp [Nat.eq_zero_of_le_zero bad] at terminal
  have hpow : 3^(t+1)≤2^e := by
    calc
      3^(t+1) ≤ 4^(t+1) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*(t+1)) := by rw [pow_mul]; rfl
      _ ≤ 2^e := Nat.pow_le_pow_right (by decide) enough
  have ble : b≤q := by
    refine Nat.le_of_mul_le_mul_left (c := 2^e) ?_ (by positivity)
    have up := Nat.mul_le_mul_right q hpow
    omega
  have lo := (lower_fee wp depth strip).trans price
  exact paid_of_terminal_halvings hp live below qp (by omega) strip terminal bp lo
    ((Nat.mul_le_mul_left 196609 ble).trans lo)

/-- An unmarked query in the original window at the known genuine residual
parent. Its lower terminal is reached at clock five, the upper at clock
eleven, and the crest itself has exactly two initial halvings. -/
theorem paid_at_known_residual :
    S 801985368826 ∧ TriplingFullHorizonResidual.Residual4 801985368826 ∧
    Odd 355183 ∧ (355183:ℕ)%3≠0 ∧ (3*355183:ℕ)%4=1 ∧
    (3^((1:ℕ)+2)*355183)%8=5 ∧ 2*(2*355183)≤801985368826 ∧
    ¬(196609*(8*710366-1)≤801985368826 ∨ PhysicalBinaryRank.EarlierSparse 801985368826 710366) ∧
    (∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P 801985368826 → PhysicalBinaryRank.Tower P 1 355183) := by
  have h := CrestResidual4Member.member
  rw [CrestResidual4Member.par_large.2] at h
  refine ⟨h.1,h.2.1,⟨177591,rfl⟩,by decide,by decide,by decide,by decide,?_,?_⟩
  · rintro (cash | earlier)
    · exact (by decide : ¬196609*(8*710366-1)≤801985368826) cash
    · have eq := TriplingSparsePivotWallet.sparse_index earlier.1
      change 2*710366=10+144*((2*710366)/144) at eq
      exact (by decide : ¬(2*710366=10+144*((2*710366)/144))) eq
  · intro P inv below
    exact paid_of_terminal_halvings inv (t:=3) (q:=899057) (e:=6) (b:=1137869)
      h.1 below (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms phase_depth
#print axioms exit_values
#print axioms tower_iff_exit
#print axioms tower_iff_phase
#print axioms lower_fee
#print axioms paid_of_deep_forward_drop
#print axioms paid_of_deep_halvings
#print axioms paid_at_known_residual

end CollatzConjecture.OddRunTowerExit
