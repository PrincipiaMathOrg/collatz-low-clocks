import Collatz.Community.Ledger.SparseAddressBound

namespace CollatzConjecture.SparseActualBound
open TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress
open SparseAddressBound Function
set_option maxHeartbeats 1000000
set_option maxRecDepth 23000

def Cheap (K d B : ℕ) := ∃ y m, 0<y ∧ K*y≤B ∧ shortcutStep^[m] y=9*B-1 ∧
    shortcutOddCount m y ≤ d

theorem trail (m y : ℕ) :
    ∃ w : List Bool, w.length=m ∧ Route w y (shortcutStep^[m] y) := by
  induction m generalizing y with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ m ih =>
    rw [iterate_succ_apply]
    obtain ⟨w,l,h⟩:=ih (shortcutStep y)
    by_cases e : Even y
    · refine ⟨false::w,congrArg Nat.succ l,shortcutStep y,?_,h⟩
      rw [shortcutStep,ite_eq_left e];rw [Nat.even_iff] at e;omega
    · refine ⟨true::w,congrArg Nat.succ l,shortcutStep y,?_,h⟩
      rw [shortcutStep,ite_eq_right e];rw [Nat.even_iff] at e;omega

theorem clock {d B y : ℕ} {w : List Bool} (big : 3^d<B) (pay : y≤B)
    (hit : Route w y (9*B-1)) (sm : odds w ≤ d) : w.length ≤ 2*d := by
  by_contra! bad
  have le : 3^(odds w) ≤ 3^d := Nat.pow_le_pow_right (by decide) sm
  have short : 3^d ≤ 2^w.length := by
    calc
      _ ≤ 4^d := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*d) := (pow_mul (2:ℕ) 2 d).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) bad.le
  have eq:=(route_iff ..).mp hit
  have a := Nat.mul_le_mul (le.trans short) pay
  have b := (offset_bound w).trans_le (Nat.mul_le_mul_left _ (le.trans big.le))
  have c : 2^w.length*(B+B) ≤ 2^w.length*(9*B-1) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add] at c
  omega

theorem actual {d B K : ℕ} (kp : 0<K) (big : K*3^(2*d)<B)
    (h : Cheap K d B) : Can (9*K) d (9*B-1) := by
  obtain ⟨y,m,yp,pay,hit,sm⟩:=h
  obtain ⟨w,l,path⟩:=trail m y
  rw [hit] at path
  have paid : y≤B := (Nat.le_mul_of_pos_left _ kp).trans pay
  have od : odds w ≤ d := by rw [←(itinerary path).2,l];exact sm
  have b : 3^d<B :=
    lt_of_le_of_lt ((Nat.pow_le_pow_right (by decide : 0<3) (by omega : d≤2*d)).trans
      (Nat.le_mul_of_pos_left _ kp)) big
  have len := clock b paid path od
  have large:=lt_of_le_of_lt (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by decide) len)) big
  have good:=(exact_large (a:=9) w (by decide) kp (by omega) large).mp ⟨y,yp,pay,path⟩
  exact ⟨w,od,good.2,good.1⟩

theorem bound {d K : ℕ} {B : ℕ → ℕ} (s : Finset ℕ) (kp : 0<K)
    (sep : Separate (fun i => 9*B i-1) d s)
    (big : ∀ i∈s,K*3^(2*d)<B i) (all : ∀ i∈s,Cheap K d (B i)) :
    9*K*s.card ≤ 3^d := count s sep (fun i hi => actual kp (big i hi) (all i hi))

#print axioms trail
#print axioms clock
#print axioms actual
#print axioms bound
end CollatzConjecture.SparseActualBound
