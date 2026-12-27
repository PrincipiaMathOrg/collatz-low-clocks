import Collatz.Community.Ledger.WalletReceiptPeriodicBook
namespace CollatzConjecture.WalletNarrowDonorNeighborhood
open WalletPhysicalSlopeGap (corner trits)
open WalletReceiptParallel (coeff)
open WalletReceiptExactRows (exact_relation)
local notation "T" => shortcutStep
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
def base : ℕ := 2^83*3^85
def cuts : List ℕ := [138, 137, 137, 136, 135, 135, 134, 133, 133, 132, 132, 131, 130, 130, 129, 128, 128, 127, 127, 126, 125, 125, 124, 123, 123, 122, 121, 121, 120, 120, 119, 118, 118, 117, 116, 116, 115, 115, 114, 113, 113, 112, 111, 111, 110, 109, 109, 108, 108, 107, 106, 106, 105, 104, 104, 103, 103, 102, 101, 101, 100, 99, 99, 98, 97, 97, 96, 96, 95, 94, 94, 93, 92, 92, 91, 91, 90, 89, 89, 88, 87, 87, 86, 85, 85, 84, 84, 83, 82, 82, 81, 80, 80, 79, 79, 78, 77, 77, 76, 75, 75, 74, 74, 73, 72, 72, 71, 70, 70, 69, 68, 68, 67, 67, 66, 65, 65, 64, 63, 63, 62, 62, 61, 60, 60, 59, 58, 58, 57, 56, 56, 55, 55, 54, 53, 53, 52, 51, 51, 50, 50, 49, 48, 48, 47, 46, 46, 45, 44, 44, 43, 43, 42, 41, 41, 40, 39, 39, 38, 38, 37, 36, 36, 35, 34, 34, 33]
def check (i : ℕ) :=
  let k:=cuts[i]?.getD 0
  decide (0 < k ∧ 1000*(2^i*3^(k-1)) < 999*base ∧
    (if i=83 then k=85 ∧ 1000*base < 999*(2^i*3^(k+1)) else 1000*base < 999*(2^i*3^k)))
theorem checked : (List.range 167).all check=true := by decide +kernel

theorem unique_index {i s : ℕ} (ic : i  ≤  166) (low : 999*base  ≤  1000*(2^i*3^s))
    (high : 999*(2^i*3^s)  ≤  1000*base) : i=83 ∧ s=85 := by
  have h:=of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range.mpr (by omega)))
  let k:=cuts[i]?.getD 0
  change 0 < k ∧ 1000*(2^i*3^(k-1)) < 999*base ∧ _ at h
  have sk : k  ≤  s := by
    by_contra! lt
    have z:=Nat.mul_le_mul_left 1000 (Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : s  ≤  k-1)))
    omega
  rcases eq_or_ne i 83 with eq|ne
  · have h': k=85 ∧ 1000*base < 999*(2^i*3^(k+1)) := by simpa [eq,check,k] using h.2.2
    refine ⟨eq,?_⟩
    by_contra! ns
    have z:=Nat.mul_le_mul_left 999 (Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k+1  ≤  s)))
    omega
  · have h':1000*base < 999*(2^i*3^k) := by simpa [ne,check,k] using h.2.2
    have z:=Nat.mul_le_mul_left 999 (Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_right (by decide : 0 < 3) sk))
    omega

theorem clocks {i j a b : ℕ} (ic : i  ≤  83) (jc : j  ≤  83) (ac : a  ≤  85)
    (lo : 999*(2^j*3^a)  ≤  1000*(2^i*3^b)) (hi : 999*(2^i*3^b)  ≤  1000*(2^j*3^a)) :
    j=i ∧ b=a := by
  let u:=83+i-j;let v:=85+b-a
  have pos : 0 < 2^j*3^a := by positivity
  have scale : (2^u*3^v)*(2^j*3^a)=base*(2^i*3^b) := by
    calc _ = 2^(u+j)*3^(v+a) := by rw [pow_add,pow_add];ring
         _ = _ := by rw [show u+j=83+i by dsimp [u];omega,show v+a=85+b by dsimp [v];omega,pow_add,pow_add];unfold base;ring
  have low : 999*base  ≤  1000*(2^u*3^v) := by
    apply Nat.le_of_mul_le_mul_right (c:=2^j*3^a) _ pos
    rw [Nat.mul_assoc 1000,scale];nlinarith only [Nat.mul_le_mul_left base lo]
  have high : 999*(2^u*3^v)  ≤  1000*base := by
    apply Nat.le_of_mul_le_mul_right (c:=2^j*3^a) _ pos
    rw [Nat.mul_assoc 999,scale];nlinarith only [Nat.mul_le_mul_left base hi]
  obtain ⟨h,k⟩:=unique_index (i:=u) (by dsimp [u];omega) low high
  dsimp [u,v] at h k;omega

theorem actual {B D i j H : ℕ} (u v : Bool) (bp : 0 < B) (dp : 2000*6^H < D)
    (hc : H ≤ 83) (ic : i ≤ H) (jc : j ≤ H) (low : 999*D  ≤  1000*B) (high : 999*B  ≤  1000*D)
    (hit : T^[i] (corner u B)=T^[j] (corner v D)) :
    j=i ∧ shortcutOddCount j (corner v D)+trits v=
      shortcutOddCount i (corner u B)+trits u := by
  obtain ⟨e,ec,f,fc,eq⟩:=exact_relation u v bp (by omega) ic jc hit
  let A:=coeff u j (shortcutOddCount i (corner u B))
  let C:=coeff v i (shortcutOddCount j (corner v D))
  change A*B+e=C*D+f at eq
  have lo : 999*A  ≤  1000*C := by
    by_contra! bad
    have l:=Nat.mul_le_mul_right D (Nat.succ_le_of_lt bad)
    have r:=Nat.mul_le_mul_left A low
    rw [Nat.succ_mul] at l
    have sc:=Nat.mul_le_mul_left 1000 fc
    nlinarith only [l,r,eq,sc,dp]
  have hi : 999*C  ≤  1000*A := by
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
end CollatzConjecture.WalletNarrowDonorNeighborhood
