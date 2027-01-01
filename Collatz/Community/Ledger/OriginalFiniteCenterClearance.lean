import Collatz.Community.Ledger.OriginalOddEvenDonorCenterTransfer

/-! # One ternary precision clears a finite interval of centers

A fixed center can occupy at most one of the separated precisions.
The common ternary period exceeds every candidate halving exponent.
At equal exponents the larger modulus would exceed the entire mass.
-/
namespace CollatzConjecture.OriginalFiniteCenterClearance

open OriginalPositiveCenterTwoBlockSparseBarrier (Possible)
open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockBarrier (block_iff clock_bound)
open TriplingPhysicalBitHorizonWords (Route)
open private exponent_eq from Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockSparseBarrier

private theorem exclusive {a h u v : ℕ} (small : a ≤ 2^h) (start : h ≤ u)
    (positive : 0 < u) (gap : 32*u ≤ v) (period : 12*v < 2*3^h) :
    ¬(Possible a u ∧ Possible a v) := by
  rintro ⟨⟨i, ic, di⟩, ⟨j, jc, dj⟩⟩
  have restrict {n m : ℕ} (depth : h ≤ n) (dv : 3^(n+1) ∣ a*2^m+1) :
      a*2^m+1 ≡ 0 [MOD 3^(h+1)] :=
    Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 3 (by omega)).trans dv)
  have unit : ¬3 ∣ a := by
    intro divides
    have part : 3 ∣ a*2^i := divides.mul_right _
    have all : 3 ∣ a*2^i+1 := (dvd_pow_self 3 (by omega : u+1 ≠ 0)).trans di
    omega
  have both := Nat.ModEq.add_right_cancel' 1 ((restrict start di).trans (restrict (by omega) dj).symm)
  have powers := Nat.ModEq.cancel_left_of_coprime
    ((Nat.prime_three.coprime_iff_not_dvd.mpr unit).pow_left _) both
  have same := exponent_eq powers (by omega) (by omega)
  have limit : a*2^j ≤ 2^(13*u) := calc
    _ ≤ 2^u*2^(12*u) := Nat.mul_le_mul
      (small.trans (Nat.pow_le_pow_right (by decide) start)) (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [← pow_add]; congr 1; omega
  have width : 2^(13*u)+1 < 3^(v+1) := calc
    _ ≤ 2^(13*u+1) := by
      rw [pow_succ]
      have pos : 0 < (2:ℕ)^(13*u) := by positivity
      omega
    _ < 2^(v+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  have bound := Nat.le_of_dvd (by positivity : 0 < a*2^j+1) dj
  omega

private theorem period_bound {b q : ℕ} (large : 5*b+4 ≤ q+1) :
    12*(32^b*(2*(q+1))) < 2*3^(2*(q+1)) := by
  have factor : 12*32^b ≤ 2^(q+1) := calc
    _ ≤ 2^4*(2^5)^b := Nat.mul_le_mul_right _ (by decide : 12 ≤ 2^4)
    _ = 2^(4+5*b) := by rw [pow_add 2 4 (5*b), pow_mul (2:ℕ) 5 b]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have twice : 2*(q+1) ≤ 2^(q+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n:=q))
  calc
    _ = (12*32^b)*(2*(q+1)) := (Nat.mul_assoc ..).symm
    _ ≤ 2^(q+1)*2^(q+1) := Nat.mul_le_mul factor twice
    _ = 2^(2*(q+1)) := by rw [← pow_add]; congr 1; omega
    _ ≤ 3^(2*(q+1)) := Nat.pow_le_pow_left (by decide) _
    _ < _ := by
      have pos : 0 < (3:ℕ)^(2*(q+1)) := by positivity
      omega

/-- A single precision excludes every positive center up to `b`.
The buffer is reserved for loss of precision along further inverse blocks. -/
theorem clear (b buffer h₀ : ℕ) : ∃ H ≥ max h₀ (2*buffer+16),
    ∀ {a : ℕ}, 0 < a → a ≤ b → ¬Possible a H := by
  classical
  let q := 5*b + max h₀ (2*buffer+16) + 4
  let h := 2*(q+1)
  let level (i : Fin (b+1)) := 32^i.val*h
  have large : max h₀ (2*buffer+16) ≤ h := by dsimp only [h,q]; omega
  have pos : 0 < h := by dsimp only [h]; omega
  have covers : b ≤ 2^h := (Nat.lt_two_pow_self (n:=b)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp only [h,q]; omega))
  have period : 12*(32^b*h) < 2*3^h := period_bound (by dsimp only [q]; omega)
  have start_level (i : Fin (b+1)) : h ≤ level i :=
    Nat.le_mul_of_pos_left _ (by positivity : 0 < (32:ℕ)^i.val)
  by_contra none
  have every (i : Fin (b+1)) : ∃ z : Fin b, Possible (z.val+1) (level i) := by
    by_contra! no
    apply none
    refine ⟨level i,large.trans (start_level i),?_⟩
    intro a ap ab
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
    exact no ⟨j,by omega⟩
  choose f good using every
  obtain ⟨i,j,different,equal⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have conflict {i j : Fin (b+1)} (ij : i<j) (same : f i=f j) : False := by
    have aBound : (f j).val+1 ≤ b := (f j).isLt
    have grow : 32*level i ≤ level j := calc
      _ = 32^(i.val+1)*h := by rw [pow_succ', Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by decide) (show i.val+1 ≤ j.val from ij))
    have stop : 12*level j < 2*3^h := calc
      _ ≤ 12*(32^b*h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right h
        (Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega)))
      _ < _ := period
    exact exclusive (aBound.trans covers) (start_level i) (pos.trans_le (start_level i)) grow stop
      ⟨same ▸ good i,good j⟩
  rcases lt_or_gt_of_ne different with lt | gt
  · exact conflict lt equal
  · exact conflict gt equal.symm

/-- At a cleared center, every decreasing physical block within the
18H-bit size bound burns at most H ternary digits. -/
theorem short {a X c H n m : ℕ} (near : X ≡ a [MOD 3^(H+2)])
    (size : X ≤ 2^(18*H)) (small : c < X) (cleared : ¬Possible a H)
    (path : Route (word n m) c X) : n ≤ H := by
  by_contra! long
  obtain ⟨v,vp,source,mass⟩ := block_iff.mp path
  have low : 2^n ≤ c+1 := source ▸ Nat.le_mul_of_pos_right _ vp
  have cap := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (low.trans ((by omega : c+1 ≤ X).trans size))
  have tail := clock_bound small path
  have div : 3^(H+1) ∣ 2^m*X+1 :=
    mass ▸ (pow_dvd_pow 3 (by omega : H+1 ≤ n)).trans (dvd_mul_right _ _)
  have same := ((near.of_dvd (pow_dvd_pow 3 (by omega : H+1 ≤ H+2))).mul_left (2^m)).add_right 1
  have atCenter := Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr div))
  exact cleared ⟨m,by omega,by simpa only [Nat.mul_comm] using atCenter⟩

#print axioms clear
#print axioms short
end CollatzConjecture.OriginalFiniteCenterClearance
