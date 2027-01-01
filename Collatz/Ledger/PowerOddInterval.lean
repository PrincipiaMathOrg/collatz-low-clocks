import Collatz.Ledger.PowerOddPrefix
import Collatz.Ledger.PowerRayTernary

/-!
# A genuine interval from finitely many positive comparisons

The joint induction proves the ordinary labels and the labels on
the positive progression together. This permits calls at smaller
multiples of three without assuming the unit recovery there.
-/
namespace CollatzConjecture.PowerOddInterval
open PowerPairTransfer (Inv)
open PowerOddPrefix (F Deal Before B Sale period fee)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open PowerRayTernary (oddStep)

set_option maxHeartbeats 6500000
set_option maxRecDepth 60000

variable {P : ℕ → Prop} {s x t v V j n : ℕ}

theorem chosen (s : ℕ) (u : x%3 ≠ 0) :
    ∃ j, j < period s ∧ B s j*x ≡ 2 [MOD 3^(s+1)] := by
  obtain ⟨k,b,h⟩:=WalletTernaryPower.scaled (s+1) 2 x (2*s+1)
    (Or.inr (by decide)) (by omega)
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le b
  let r:=m%period s
  have p : 0 < period s := by unfold period;positivity
  refine ⟨r,Nat.mod_lt _ p,?_⟩
  have q : (2:ℕ)^period s ≡ 1 [MOD 3^(s+1)] := by
    rw [period,pow_mul]
    exact PowerSignedClock.period s
  have e : 2^(2*s+1+m) ≡ B s r [MOD 3^(s+1)] := by
    calc
      _ = B s r*(2^period s)^(m/period s) := by
        rw [B,← pow_mul,← pow_add,add_assoc (2*s+1),show r+period s*(m/period s)=m from
          Nat.mod_add_div m (period s)]
      _ ≡ B s r*1^(m/period s) [MOD 3^(s+1)] := (q.pow _).mul_left _
      _ = B s r := by simp
  exact (e.symm.mul_right x).trans h

theorem recover (i : Inv P) (a : 1 ≤ s) (l : Before P s V)
    (u : x%3 ≠ 0) (cash : fee s*x < V) : F P s x ↔ P x := by
  obtain ⟨j,b,g⟩:=chosen s u
  obtain ⟨v,p,h⟩:=PowerOddPrefix.extract a (by omega : 0 < x) g
  have e : B s j ≤ fee s :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have r:=lt_of_le_of_lt (Nat.mul_le_mul_right x e) cash
  rw [h] at r
  have z:=Nat.le_mul_of_pos_left v (by positivity : 0 < 3^(s+1))
  have m : v < V := by omega
  exact (h.reduce i a p (fun y b => l y (b.trans m))).mp (l v m)

theorem depth_two : fee 2=8388608 := by decide

theorem both (i : Inv P) (l : Before P 2 V)
    (p : 0 < n) (cash : 8388608*n < V) :
    (P n ↔ P 1) ∧ (F P 2 n ↔ P 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have less (t : ℕ) (q : 0 < t) (b : t < n) :=
      ih t b q (by omega)
    have aux : P n ↔ P 1 := by
      by_cases e : n=1
      · rw [e]
      by_cases f : n%2=0
      · have a:=halves i (n/2)
        rw [show 2*(n/2)=n by omega] at a
        exact a.trans (less _ (by omega) (by omega)).1
      have o : n%2=1 := by omega
      by_cases c : n%3=0
      · have b:=oddStep i o
        rw [show 1+3*n=1+3^2*(n/3) by omega] at b
        exact b.trans (less (n/3) (by omega) (by omega)).2
      by_cases r : n%3=2
      · exact (turn i (x:=(2*n-1)/3) (y:=n) (by omega) (by omega)).symm.trans
          (less _ (by omega) (by omega)).1
      by_cases a : n%9=1
      · have b:= (less ((n-1)/9) (by omega) (by omega)).2
        rw [F,show 1+3^2*((n-1)/9)=n by omega] at b
        exact b
      by_cases z : n%9=7
      · have b:=(less ((4*n-1)/9) (by omega) (by omega)).2
        rw [F,show 1+3^2*((4*n-1)/9)=2*(2*n) by omega] at b
        exact ((halves i (2*n)).trans (halves i n)).symm.trans b
      have b : n%9=4 := by omega
      have k:=turn i (x:=(4*n-1)/3) (y:=2*n) (by omega) (by omega)
      have w:=turn i (x:=(8*n-5)/9) (y:=(4*n-1)/3) (by omega) (by omega)
      exact (w.trans (k.trans (halves i n))).symm.trans
        (less _ (by omega) (by omega)).1
    refine ⟨aux,?_⟩
    by_cases c : n%3=0
    · have e:=PowerOddPrefix.three i l (t:=n/3) (by omega)
      rw [show 3*(n/3)=n by omega] at e
      exact e.trans (less _ (by omega) (by omega)).2
    exact (recover i (by decide : 1 ≤ 2) l c (by rw [depth_two];exact cash)).trans aux

theorem interval (i : Inv P) (l : Before P 2 V)
    (p : 0 < n) (cash : 8388608*n < V) : P n ↔ P 1 :=
  (both i l p cash).1

#print axioms chosen
#print axioms recover
#print axioms depth_two
#print axioms both
#print axioms interval
end CollatzConjecture.PowerOddInterval
