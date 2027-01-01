import Collatz.Community.Ledger.TriplingFace128DeepSlice

/-! # Face-price retention at depth ≥ 7, and the tower levels Below already pays

At the face-128 rank `faceRank` of `TriplingFace128DeepSlice`, for B = 2^d u with d ≥ 7:
* `retention_iff`: the gate P B ↔ P (9B−1) holds iff P (4B−1) ↔ P 1. Two odd steps take
  4B−1 to 6B−1 to 9B−1; d halvings take B to u; 38u < 128u ≤ B pays the interval.
* `paid_level`: Below at a tower level 2^(6j) c (c = 2^f u, j ≥ 1) whose price is paid
  gives P (9c−1) ↔ P 1, since 2^(6j) ≡ 1 (mod 9) forces c ≡ 1 (mod 9).
* `price_deep` / `price_two`: the price faceRank c < faceRank (2^(6j) c) is paid when
  128 ∣ c and j ≥ 1, and for every c > 0 when j ≥ 2 (faceRank c ≤ 152 c < 4096 c). -/

namespace CollatzConjecture.TriplingFace128Retention

open TriplingAffineRoute
open TriplingFace128DeepSlice (faceRank interval faceRank_floor faceRank_le)
open TriplingClockThreeDepthSixTree (banned)
open private double_label odd_label from Collatz.Community.Ledger.TriplingTowerForkRoute

theorem two_pow_mono {a b : ℕ} (h : a ≤ b) : 2^a ≤ 2^b := by
  exact Nat.pow_le_pow_right (by norm_num) h

theorem halvings {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_comm (2^d) 2, mul_assoc]
    exact (double_label hp _).trans ih

theorem four_nine {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (pos : 0 < B) : P (4*B-1) ↔ P (9*B-1) :=
  (odd_label hp (x:=4*B-1) (y:=6*B-1) (by omega) (by omega)).trans
    (odd_label hp (x:=6*B-1) (y:=9*B-1) (by omega) (by omega))

theorem retention_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d u : ℕ} (hd : 7 ≤ d) (hu : 0 < u)
    (below : TriplingAgreementBelowWith faceRank P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P (4*(2^d*u)-1) ↔ P 1) := by
  have h128 : 128 ≤ 2^d := calc
    (128:ℕ) = 2^7 := by norm_num
    _ ≤ 2^d := two_pow_mono hd
  have fee : 38*u < faceRank (2^d*u) := calc
    38*u < 128*u := by omega
    _ ≤ 2^d*u := Nat.mul_le_mul_right u h128
    _ ≤ _ := faceRank_floor _
  have toOne := (halvings hp d u).trans (interval hp below hu fee)
  have tail := four_nine hp (mul_pos (by positivity) hu : 0 < 2^d*u)
  constructor
  · intro h; exact tail.trans (h.symm.trans toOne)
  · intro h; exact toOne.trans (h.symm.trans tail)

theorem nine_one (j : ℕ) : 2^(6*j) % 9 = 1 := by
  rw [pow_mul, Nat.pow_mod]; norm_num

theorem paid_level {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u f j : ℕ} (hu : 0 < u) (hj : 1 ≤ j)
    (gate : (2^(6*j)*(2^f*u)) % 9 = 1)
    (price : faceRank (2^f*u) < faceRank (2^(6*j)*(2^f*u)))
    (below : TriplingAgreementBelowWith faceRank P (2^(6*j)*(2^f*u))) :
    P (9*(2^f*u)-1) ↔ P 1 := by
  have h64 : 64 ≤ 2^(6*j) := calc
    (64:ℕ) = 2^6 := by norm_num
    _ ≤ 2^(6*j) := two_pow_mono (by omega)
  have cpos : 0 < 2^f*u := mul_pos (by positivity) hu
  have hcu : u ≤ 2^f*u := calc
    u = 1*u := (one_mul u).symm
    _ ≤ 2^f*u := Nat.mul_le_mul_right u (by
      first | exact Nat.one_le_two_pow | exact (show 0 < 2^f by positivity))
  have c1 : (2^f*u) % 9 = 1 := by
    rw [Nat.mul_mod, nine_one, one_mul, Nat.mod_mod] at gate
    exact gate
  have fee : 38*u < faceRank (2^(6*j)*(2^f*u)) := calc
    38*u < 64*u := by omega
    _ ≤ 2^(6*j)*(2^f*u) := Nat.mul_le_mul h64 hcu
    _ ≤ _ := faceRank_floor _
  exact (below _ cpos c1 price).symm.trans
    ((halvings hp f u).trans (interval hp below hu fee))

theorem price_deep {c j : ℕ} (hc : 128 ∣ c) (pos : 0 < c) (hj : 1 ≤ j) :
    faceRank c < faceRank (2^(6*j)*c) := by
  have h64 : 64 ≤ 2^(6*j) := calc
    (64:ℕ) = 2^6 := by norm_num
    _ ≤ 2^(6*j) := two_pow_mono (by omega)
  calc faceRank c = c := by simp [faceRank, hc]
    _ < 64*c := by omega
    _ ≤ 2^(6*j)*c := Nat.mul_le_mul_right c h64
    _ ≤ _ := faceRank_floor _

theorem rank_le (n : ℕ) : faceRank n ≤ 152*n := by
  refine (faceRank_le n).trans ?_
  by_cases h : TriplingChargedClassRank.Free banned n
  · rw [TriplingChargedClassRank.rank_free h]; omega
  · rw [TriplingChargedClassRank.rank_charged h]

theorem price_two {c j : ℕ} (pos : 0 < c) (hj : 2 ≤ j) :
    faceRank c < faceRank (2^(6*j)*c) := by
  have h : 4096 ≤ 2^(6*j) := calc
    (4096:ℕ) = 2^12 := by norm_num
    _ ≤ 2^(6*j) := two_pow_mono (by omega)
  calc faceRank c ≤ 152*c := rank_le c
    _ < 4096*c := by omega
    _ ≤ 2^(6*j)*c := Nat.mul_le_mul_right c h
    _ ≤ _ := faceRank_floor _

#print axioms retention_iff
#print axioms paid_level
#print axioms price_deep
#print axioms price_two
end CollatzConjecture.TriplingFace128Retention
