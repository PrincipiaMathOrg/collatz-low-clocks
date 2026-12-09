import Collatz.Ledger.TriplingClockTwentyFiveMinusFiveRemainderTwoPaidWindow
import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.GapTwoDyadicAdaptive

/-! The ordinary minus-five exits from the clock-twenty-five argument also apply
to an intermediate label at its original parent's weight. The extra short
word comparisons give exits at further residue tests, including the opposite modulo-four exit phase. -/

namespace CollatzConjecture.TriplingRelativeMinusFiveExits
open Function

private theorem iter {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {x y t : ℕ} (h : shortcutStep^[t] x=y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

private theorem merge {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {x y t u c d : ℕ} (base : shortcutStep^[t] x=shortcutStep^[u] y)
    (slope : shortcutSlope t x*c=shortcutSlope u y*d) (j : ℕ) :
    P (x+2^t*(c*j)) ↔ P (y+2^u*(d*j)) := by
  have eq : shortcutStep^[t] (x+2^t*(c*j))=shortcutStep^[u] (y+2^u*(d*j)) := by
    rw [shortcutIterate_add_pow,shortcutIterate_add_pow,base,←Nat.mul_assoc,←Nat.mul_assoc,slope]
  exact (iter hp eq).trans (iter hp (rfl : shortcutStep^[u] (y+2^u*(d*j))=_)).symm

/-- Here N is the cofactor after k complete minus-five periods. -/
def Exit (k r N : ℕ) : Prop :=
  ((r=0 ∨ r=1) ∧ TriplingClockTwentyFiveMinusFiveOrdinaryExit N) ∨
  (r=2 ∧ N%512=295) ∨ (r=0 ∧ N%32=21) ∨
  (r=1 ∧ N%256=187) ∨ (r=2 ∧ (N%1024=159 ∨ N%1024=423)) ∨
  ((r=0 ∨ r=1) ∧ 2≤k ∧ N%1024=173)

/-- The grade drop records which signed donor an exit reaches. -/
def ExitAtGrade (k r N drop : ℕ) : Prop :=
  (drop=0 ∧ (r=0 ∨ r=1) ∧ TriplingClockTwentyFiveMinusFiveOrdinaryExit N) ∨
  (drop=0 ∧ r=2 ∧ N%512=295) ∨ (drop=1 ∧ r=0 ∧ N%32=21) ∨
  (drop=0 ∧ r=1 ∧ N%256=187) ∨ (drop=0 ∧ r=2 ∧ (N%1024=159 ∨ N%1024=423)) ∨
  (drop=3 ∧ (r=0 ∨ r=1) ∧ 2≤k ∧ N%1024=173)

theorem Exit.exists_grade {k r N : ℕ} (h : Exit k r N) : ∃ e,ExitAtGrade k r N e := by
  rcases h with h|h|h|h|h|h
  · exact ⟨0,Or.inl ⟨rfl,h⟩⟩
  · exact ⟨0,Or.inr (Or.inl ⟨rfl,h⟩)⟩
  · exact ⟨1,Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))⟩
  · exact ⟨0,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩)))⟩
  · exact ⟨0,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))))⟩
  · exact ⟨3,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))))⟩

/-- The orbit calculation is independent of the parent or weight. -/
theorem ordinaryEndpoint {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {Y k r a drop : ℕ} (hk : 0<k) (ha : 0<a) (shape : Y+5=2^(3*k+r)*a)
    (guard : ExitAtGrade k r (3^(2*k)*a) drop) : P Y ↔ P (3^(2*k-drop)*a-1) := by
  let N := 3^(2*k)*a
  have signed : Y=2^(3*k)*(2^r*a)-5 := by rw [pow_add,Nat.mul_assoc] at shape;omega
  have top : P Y ↔ P (2^r*N-5) := by
    rw [signed]
    have h := shortcut_signedFive_periods_of_positive hk (show 0<2^r*a by positivity)
    rw [show 3^(2*k)*(2^r*a)=2^r*N by dsimp [N];ring] at h
    exact iter hp h
  apply top.trans
  change ExitAtGrade k r N drop at guard
  rcases guard with ⟨rfl,rr,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h|h⟩|⟨rfl,rr,depth,h⟩
  · exact triplingClockTwentyFiveMinusFive_ordinaryExit hp rr h
  · have m := merge hp (by decide : shortcutStep^[11] 1175=shortcutStep^[9] 294)
        (by decide : shortcutSlope 11 1175*1=shortcutSlope 9 294*1) (N/512)
    have left : 2^2*N-5=1175+2^11*(1*(N/512)) := by clear * - h;omega
    have right : N-1=294+2^9*(1*(N/512)) := by clear * - h;omega
    rw [←left,←right] at m
    exact m
  · let M:=3^(2*k-1)*a
    have form : N=3*M := by
      dsimp [N,M];nth_rw 1 [show 2*k=(2*k-1)+1 by omega];rw [pow_succ];ring
    have meq : 3*M ≡ 3*7 [MOD 32] := by rw [←form];exact h
    have res : M%32=7 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 32 3) meq
    have m := merge hp (by decide : shortcutStep^[5] 16=shortcutStep^[5] 6)
        (by decide : shortcutSlope 5 16*3=shortcutSlope 5 6*1) (M/32)
    have left : 2^0*N-5=16+2^5*(3*(M/32)) := by clear * - form res;omega
    have right : M-1=6+2^5*(1*(M/32)) := by clear * - form res;omega
    rw [←left,←right] at m
    exact m
  · have m := merge hp (by decide : shortcutStep^[9] 369=shortcutStep^[8] 186)
        (by decide : shortcutSlope 9 369*1=shortcutSlope 8 186*1) (N/256)
    have left : 2^1*N-5=369+2^9*(1*(N/256)) := by clear * - h;omega
    have right : N-1=186+2^8*(1*(N/256)) := by clear * - h;omega
    rw [←left,←right] at m
    exact m
  · have m := merge hp (by decide : shortcutStep^[12] 631=shortcutStep^[10] 158)
        (by decide : shortcutSlope 12 631*1=shortcutSlope 10 158*1) (N/1024)
    have left : 2^2*N-5=631+2^12*(1*(N/1024)) := by clear * - h;omega
    have right : N-1=158+2^10*(1*(N/1024)) := by clear * - h;omega
    rw [←left,←right] at m
    exact m
  · have m := merge hp (by decide : shortcutStep^[12] 1687=shortcutStep^[10] 422)
        (by decide : shortcutSlope 12 1687*1=shortcutSlope 10 422*1) (N/1024)
    have left : 2^2*N-5=1687+2^12*(1*(N/1024)) := by clear * - h;omega
    have right : N-1=422+2^10*(1*(N/1024)) := by clear * - h;omega
    rw [←left,←right] at m
    exact m
  · let M:=3^(2*k-3)*a
    have form : N=27*M := by
      dsimp [N,M];nth_rw 1 [show 2*k=(2*k-3)+3 by omega];rw [pow_add];ring
    have meq : 27*M ≡ 27*727 [MOD 1024] := by rw [←form];exact h
    have res : M%1024=727 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 1024 27) meq
    rcases rr with rfl|rfl
    · have m := merge hp (by decide : shortcutStep^[10] 19624=shortcutStep^[10] 726)
          (by decide : shortcutSlope 10 19624*27=shortcutSlope 10 726*1) (M/1024)
      have left : 2^0*N-5=19624+2^10*(27*(M/1024)) := by clear * - form res;omega
      have right : M-1=726+2^10*(1*(M/1024)) := by clear * - form res;omega
      rw [←left,←right] at m
      exact m
    · have m := merge hp (by decide : shortcutStep^[11] 39253=shortcutStep^[10] 726)
          (by decide : shortcutSlope 11 39253*27=shortcutSlope 10 726*1) (M/1024)
      have left : 2^1*N-5=39253+2^11*(27*(M/1024)) := by clear * - form res;omega
      have right : M-1=726+2^10*(1*(M/1024)) := by clear * - form res;omega
      rw [←left,←right] at m
      exact m

/-- Ternary factors in the cofactor and the selected exit's grade drop
both lower the original source price. -/
theorem relativeMinusFiveOfTernarySource {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B Y k r a m w drop : ℕ} (below : TriplingAgreementBelowWith W P B)
    (hk : 0<k) (ha : 0<a) (shape : Y+5=2^(3*k+r)*a) (thirds : a=3^m*w)
    (price : 38*(2^m*(Y+5))<3^m*(2^(k+r+drop)*W B))
    (guard : ExitAtGrade k r (3^(2*k)*a) drop) : P Y ↔ P 1 := by
  have lt : drop<2*k := by
    rcases guard with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_,depth,_⟩ <;> omega
  have eq : Y+5=2^(k+r+drop)*(2^(2*k-drop)*a) := by
    rw [←Nat.mul_assoc,←pow_add,show k+r+drop+(2*k-drop)=3*k+r by omega];exact shape
  have source : 38*(2^((2*k-drop)+m)*w)<W B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^m*2^(k+r+drop))
    calc
      _ = 38*(2^m*(Y+5)) := by rw [eq,thirds,pow_add (2:ℕ) (2*k-drop) m];ring
      _ < 3^m*(2^(k+r+drop)*W B) := price
      _ = _ := by ring
  have wp : 0<w := by by_contra! h;rw [show w=0 by omega,mul_zero] at thirds;omega
  have pos : 2≤2^((2*k-drop)+m)*w :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤(2*k-drop)+m by omega)).trans (Nat.le_mul_of_pos_right _ wp)
  apply (ordinaryEndpoint hp hk ha shape guard).trans
  rw [thirds,←Nat.mul_assoc,←pow_add]
  exact (iter hp (adaptive_odd_shift ((2*k-drop)+m) w wp)).symm.trans
    (TriplingInitialInterval38.initial_interval hp hw below (by omega) (by omega))

/-- With the unrefined price every displayed exit is covered directly. -/
theorem relativeMinusFivePaid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B Y k r a : ℕ}
    (below : TriplingAgreementBelowWith W P B) (hk : 0<k) (ha : 0<a)
    (shape : Y+5=2^(3*k+r)*a) (price : 38*(Y+5)<2^(k+r)*W B)
    (guard : Exit k r (3^(2*k)*a)) : P Y ↔ P 1 := by
  obtain ⟨e,exit⟩ := guard.exists_grade
  have le := Nat.mul_le_mul_right (W B) (Nat.pow_le_pow_right (by decide : 0<2) (show k+r≤k+r+e by omega))
  exact relativeMinusFiveOfTernarySource hp hw below hk ha shape (m:=0) (w:=a) (by simp)
    (by simpa using price.trans_le le) exit

#print axioms ordinaryEndpoint
#print axioms relativeMinusFiveOfTernarySource
#print axioms relativeMinusFivePaid
end CollatzConjecture.TriplingRelativeMinusFiveExits
