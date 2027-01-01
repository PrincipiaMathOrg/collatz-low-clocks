import Collatz.Community.Ledger.WalletReceiptPeriodicBook
namespace CollatzConjecture.WalletFivePoleLimit
open WalletPhysicalSlopeGap (corner trits)
open WalletReceiptParallel (coeff)
open WalletReceiptExactRows (exact_relation)
local notation "T" => shortcutStep
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
def base : ℕ := 2^83*3^85
def cuts : List ℕ := [139, 139, 138, 137, 137, 136, 136, 135, 134, 134, 133, 132, 132, 131, 130, 130, 129, 129, 128, 127, 127, 126, 125, 125, 124, 124, 123, 122, 122, 121, 120, 120, 119, 119, 118, 117, 117, 116, 115, 115, 114, 113, 113, 112, 112, 111, 110, 110, 109, 108, 108, 107, 107, 106, 105, 105, 104, 103, 103, 102, 101, 101, 100, 100, 99, 98, 98, 97, 96, 96, 95, 95, 94, 93, 93, 92, 91, 91, 90, 89, 89, 88, 88, 87, 86, 86, 85, 84, 84, 83, 83, 82, 81, 81, 80, 79, 79, 78, 78, 77, 76, 76, 75, 74, 74, 73, 72, 72, 71, 71, 70, 69, 69, 68, 67, 67, 66, 66, 65, 64, 64, 63, 62, 62, 61, 60, 60, 59, 59, 58, 57, 57, 56, 55, 55, 54, 54, 53, 52, 52, 51, 50, 50, 49, 48, 48, 47, 47, 46, 45, 45, 44, 43, 43, 42, 42, 41, 40, 40, 39, 38, 38, 37, 36, 36, 35, 35]
def check (i : ℕ) :=
  let k:=cuts[i]?.getD 0
  decide (0 < k ∧ 2^i*3^(k-1) < 5*base ∧
    (if i=14 then k=130 ∧ 5000*base < 999*(2^i*3^(k+1)) else 5000*base < 999*(2^i*3^k)))
theorem checked : (List.range 167).all check=true := by decide +kernel

theorem unique_index {i s : ℕ} (ic : i  ≤  166) (low : 5*base  ≤  2^i*3^s)
    (high : 999*(2^i*3^s)  ≤  5000*base) : i=14 ∧ s=130 := by
  have h:=of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range.mpr (by omega)))
  let k:=cuts[i]?.getD 0
  change 0 < k ∧ 2^i*3^(k-1) < 5*base ∧ _ at h
  have sk : k  ≤  s := by
    by_contra! lt
    have z:=Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : s  ≤  k-1))
    omega
  rcases eq_or_ne i 14 with eq|ne
  · have h': k=130 ∧ 5000*base < 999*(2^i*3^(k+1)) := by simpa [eq,check,k] using h.2.2
    refine ⟨eq,?_⟩
    by_contra! ns
    have z:=Nat.mul_le_mul_left 999 (Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k+1  ≤  s)))
    omega
  · have h':5000*base < 999*(2^i*3^k) := by simpa [ne,check,k] using h.2.2
    have z:=Nat.mul_le_mul_left 999 (Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_right (by decide : 0 < 3) sk))
    omega

theorem clocks {i j a b : ℕ} (ic : i  ≤  83) (jc : j  ≤  83) (ac : a  ≤  85)
    (lo : 5*(2^j*3^a)  ≤  2^i*3^b) (hi : 999*(2^i*3^b)  ≤  5000*(2^j*3^a)) :
    j=i+69 ∧ b=a+45 := by
  let u:=83+i-j;let v:=85+b-a
  have pos : 0 < 2^j*3^a := by positivity
  have scale : (2^u*3^v)*(2^j*3^a)=base*(2^i*3^b) := by
    calc _ = 2^(u+j)*3^(v+a) := by rw [pow_add,pow_add];ring
         _ = _ := by rw [show u+j=83+i by dsimp [u];omega,show v+a=85+b by dsimp [v];omega,pow_add,pow_add];unfold base;ring
  have low : 5*base  ≤  2^u*3^v := by
    apply Nat.le_of_mul_le_mul_right (c:=2^j*3^a) _ pos
    rw [scale];nlinarith only [Nat.mul_le_mul_left base lo]
  have high : 999*(2^u*3^v)  ≤  5000*base := by
    apply Nat.le_of_mul_le_mul_right (c:=2^j*3^a) _ pos
    rw [Nat.mul_assoc 999,scale];nlinarith only [Nat.mul_le_mul_left base hi]
  obtain ⟨h,k⟩:=unique_index (i:=u) (by dsimp [u];omega) low high
  dsimp [u,v] at h k;omega

theorem actual {B D i j H : ℕ} (u v : Bool) (bp : 0 < B) (dp : 1998*6^H < D)
    (hc : H ≤ 83) (ic : i ≤ H) (jc : j ≤ H) (low : 5*D  ≤  B) (high : 999*B  ≤  5000*D)
    (hit : T^[i] (corner u B)=T^[j] (corner v D)) :
    j=i+69 ∧ shortcutOddCount j (corner v D)+trits v=
      shortcutOddCount i (corner u B)+trits u+45 := by
  obtain ⟨e,ec,f,fc,eq⟩:=exact_relation u v bp (by omega) ic jc hit
  let A:=coeff u j (shortcutOddCount i (corner u B))
  let C:=coeff v i (shortcutOddCount j (corner v D))
  change A*B+e=C*D+f at eq
  have lo : 5*A  ≤  C := by
    by_contra! bad
    have l:=Nat.mul_le_mul_right D (Nat.succ_le_of_lt bad)
    have r:=Nat.mul_le_mul_left A low
    rw [Nat.succ_mul] at l
    nlinarith only [l,r,eq,fc,dp]
  have hi : 999*C  ≤  5000*A := by
    by_contra! bad
    have l:=Nat.mul_le_mul_right D (Nat.succ_le_of_lt bad)
    rw [Nat.succ_mul] at l
    have r:=Nat.mul_le_mul_left A high
    have s:=Nat.mul_le_mul_left 999 ec
    nlinarith only [l,r,eq,s,dp]
  have tr : trits u ≤ 2 := by cases u <;> decide
  exact clocks (ic.trans hc) (jc.trans hc) (by have x:=shortcutOddCount_le i (corner u B);omega) lo hi
#print axioms checked
#print axioms actual
end CollatzConjecture.WalletFivePoleLimit
