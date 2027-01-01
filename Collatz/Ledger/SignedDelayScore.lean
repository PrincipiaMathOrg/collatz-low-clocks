import Collatz.Ledger.SignedPacketScore
import Collatz.Ledger.SignedPacketFilters

/-!
# Price of delayed binary filters at a common limit-score minimum

The time shift is arbitrary. The old integer launch test already absorbs
one unit of allowance through a strict divisibility margin.
-/

namespace CollatzConjecture.SignedDelayScore

open Function SignedPacketSwitch SignedPacketScore
open SignedPacketFilters (Launch launch_bounds companion jump jump_valid Binary
  carry factor Stream Filtered Pieces pieces_filtered binary_transform
  transform_entry uniform_price)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

private theorem binary_step {y m i v w : ℕ} (hb : 8*w=9*v ∨ 8*w=9*v+1)
    (h : Bound y m i v 1 companion) : Bound y m (i+3) w 1 companion := by
  have wage : 8*(w+1) ≤ 9*(v+1) := by omega
  rcases hb with he|he
  · exact Bound.step (e:=SignedPacketFilters.zero) h (by decide +kernel) he wage
  · exact Bound.step (e:=SignedPacketFilters.one) h (by decide +kernel) he wage

theorem binary {z : ℕ → ℕ} {y m k : ℕ} (hz : Binary z) (hy : 0 < y)
    (h : Bound y m k (z 0) 1 companion) : Cheaper m := by
  have walk (i : ℕ) : ∃ j ≥ i, Bound y m j (z i) 1 companion := by
    induction i with
    | zero => exact ⟨k,Nat.zero_le _,h⟩
    | succ i ih =>
      obtain ⟨j,hj,hb⟩ := ih
      exact ⟨j+3,by omega,binary_step (hz i) hb⟩
  refine ⟨y,hy,cofinal hy (fun i => ?_)⟩
  obtain ⟨j,hj,hb⟩ := walk i
  exact ⟨j,hj,z i,1,companion,hb,by decide,by decide⟩

private theorem throughZeros {y m k w : ℕ} (a : ℕ)
    (h : Bound y m k (8^a*w) 1 companion) :
    ∃ j, Bound y m j (9^a*w) 1 companion := by
  induction a generalizing k w with
  | zero => exact ⟨k,by simpa using h⟩
  | succ a ih =>
    have he : 8*(8^a*(9*w)) = 9*(8^(a+1)*w) := by ring
    rw [pow_succ,mul_assoc]
    exact ih (binary_step (Or.inl he) h)

private theorem carry_add {d t : ℕ} (hd : d ≤ t) (a : ℕ) :
    carry d (t+a) = carry d t * 9^a := by
  unfold carry
  rw [Nat.sub_mul, show t+a-d = t-d+a by omega, pow_add, pow_add, mul_assoc]

/-- Once the first t packets have been paid for, append any number
of zero packets to this artificial prefix. -/
theorem enter_binary {d h t L X y k m : ℕ} {z : ℕ → ℕ}
    (ha : Launch d h t) (hl : t ≤ L) (hb : Binary z)
    (hi : 8^L*z 0 = 9^L*X + carry d L)
    (hy : 0 < y) (h₀ : Bound y m k X 1 (jump d h t).src) : Cheaper m := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  have co : Nat.Coprime (9^a) (8^(t+a)) :=
    ((by decide : Nat.Coprime 9 8).pow_left _).pow_right _
  have he : 8^(t+a)*z 0 = 9^a*(9^t*X+carry d t) := by
    rw [hi,carry_add (launch_bounds ha).1,pow_add 9]
    ring
  have hd : 9^a ∣ z 0 := co.dvd_of_dvd_mul_left ⟨_,he⟩
  obtain ⟨w,hw⟩ := hd
  have hh : (jump d h t).input X (8^a*w) := by
    change 8^t*(8^a*w) = 9^t*X+carry d t
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (9:ℕ)^a)
    rw [← he, hw, pow_add]
    ring
  have first : Bound y m (k+3*t) (8^a*w) 1 companion := by
    refine Bound.step h₀ (jump_valid ha) hh ?_
    change 8^t*(8^a*w + 1) ≤ 9^t*(X+1)
    change 8^t*(8^a*w) = 9^t*X+carry d t at hh
    have wage : carry d t + 8^t ≤ 9^t := by
      rcases ha with e|e|e <;> cases e <;> decide
    rw [mul_add,hh,mul_one,mul_add,mul_one]
    omega
  obtain ⟨j,hj⟩ := throughZeros a first
  apply binary (k:=j) hb hy
  rwa [hw]

theorem artificial {d h t L a W m : ℕ} {z : ℕ → ℕ}
    (ha : Launch d h t) (hl : t ≤ L) (hw : 0 < W) (hb : Binary z)
    (hi : 8^L*z 0 = 9^L*(9^a*W)+carry d L)
    (hc : 2^(2*a+h+1)*(9^a*W+1) ≤ 9^a*m) : Cheaper m := by
  let k := 2*a+h+1
  let y := 2^k*W-1
  have hk : 3 ≤ k := by
    have hh := (launch_bounds ha).2.2
    dsimp [k]; omega
  have hlo : 8 ≤ 2^k*W := le_trans
    (show (2:ℕ)^3 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk)
    (Nat.le_mul_of_pos_right _ hw)
  apply enter_binary (k:=k) (y:=y) ha hl hb hi (by unfold y; omega)
  constructor
  · change 1*shortcutStep^[k] (2^k*W-1)+1=3^(h+1)*(9^a*W)+0
    rw [one_mul,add_zero,adaptive_odd_shift _ _ hw,
        Nat.sub_add_cancel (by positivity : 0 < 3^k*W),
        show k = h+1+2*a by dsimp [k]; omega, pow_add, pow_mul,
        show (3:ℕ)^2 = 9 by decide, mul_assoc]
  · change 2^k*3^(h+1)*(9^a*W+1) ≤ shortcutSlope k (2^k*W-1)*m*1
    have hs : 3^k=3^(h+1)*9^a := by
      rw [show k=h+1+2*a by unfold k; omega,pow_add,pow_mul,show (3:ℕ)^2=9 by decide]
    rw [odd_slope _ _ hw,hs,mul_one,mul_comm (2^k), mul_assoc (3^(h+1)), mul_assoc (3^(h+1))]
    exact Nat.mul_le_mul_left _ hc

/-- A price comparison between powers of two is separated by a whole
unit at the lower of the two powers. -/
theorem margin {k n F w D : ℕ} (hw : 0 < w) (hk : 8 ≤ 2^k) (hf : 0 < F)
    (hd : 9 ≤ D) (hp : 2^k*F+5 ≤ 2*8^n) :
    2^k*(D*(F*w)+1) ≤ D*(2*8^n*w-5) := by
  have t : 2^k < 2^(3*n+1) := by
    rw [pow_succ',pow_mul,show (2:ℕ)^3=8 by decide]
    exact (Nat.le_mul_of_pos_right _ hf).trans_lt (by omega : 2^k*F < 2*8^n)
  have hn : k ≤ 3*n+1 := by
    by_contra! h
    exact t.not_ge (Nat.pow_le_pow_right (by decide) h.le)
  have div : 2^k ∣ 2*8^n := by
    have e : 2^(3*n+1) = 2*8^n := by rw [pow_succ',pow_mul]; rfl
    rw [← e]
    exact pow_dvd_pow _ hn
  obtain ⟨v,hv⟩ := div
  have hfv : F < v := by
    rw [hv] at hp
    exact Nat.lt_of_mul_lt_mul_left (by omega : 2^k*F < 2^k*v)
  have le : 2^k*(F*w)+2^k ≤ 2*8^n*w := by
    rw [hv,mul_assoc,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.mul_lt_mul_of_pos_right hfv hw)
  have add : 2^k+5*D ≤ D*2^k := by nlinarith only [hk,hd]
  have co := Nat.mul_le_mul_left D (show 2*8^n*w ≤ 2*8^n*w-5+5 by omega)
  rw [Nat.mul_add] at co
  have lift := Nat.mul_le_mul_left D le
  rw [Nat.mul_add] at lift
  rw [Nat.mul_add,mul_left_comm (2^k) D,mul_one]
  nlinarith only [co,lift,add]

theorem filtered_descent {d h t L n w : ℕ} {b v : ℕ → ℕ}
    (ha : Launch d h t) (hl : t ≤ L) (hn : L ≤ n) (hw : 0 < w)
    (hv : Stream b v) (h₀ : v 0 = 9^n*w)
    (ho : ∀ i < L, b i = 1) (hb : Filtered d L b)
    (hp : 2^(2*(n-L)+h+1)*factor d L+5 ≤ 2*8^n) : Cheaper (2*8^n*w-5) := by
  have hf : 0 < factor d L := by unfold factor; positivity
  apply artificial (a := n-L) (W := factor d L*w) ha hl
    (Nat.mul_pos hf hw) (binary_transform hv hb)
  · rw [transform_entry (le_trans (launch_bounds ha).1 hl) hv ho, h₀]
    have he : (9:ℕ)^n = 9^L*9^(n-L) := by rw [← pow_add, Nat.add_sub_of_le hn]
    rw [he]
    ring
  · have hk : 8 ≤ (2:ℕ)^(2*(n-L)+h+1) :=
      Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ 2*(n-L)+h+1 by
        have := (launch_bounds ha).2.2; omega)
    have hf' : 8^L ≤ factor d L := Nat.le_add_left _ _
    have hh : L < n := by
      by_contra! hle
      obtain rfl := le_antisymm hn hle
      have := Nat.mul_le_mul hk hf'
      omega
    exact margin hw hk hf
      (Nat.pow_le_pow_right (show 0 < 9 by decide) (show 1 ≤ n-L by omega)) hp

theorem uniform {d h t L n w : ℕ} {b v : ℕ → ℕ}
    (ha : Launch d h t) (hl : t ≤ L) (hn : 2*L+h+1 ≤ n) (hw : 0 < w)
    (hv : Stream b v) (h₀ : v 0 = 9^n*w)
    (ho : ∀ i < L, b i = 1) (hb : Filtered d L b) :
    Cheaper (2*8^n*w-5) := by
  have hbounds := launch_bounds ha
  exact filtered_descent ha hl (by omega) hw hv h₀ ho hb
    (uniform_price (by omega) (by omega) hn)

private theorem price8 {n : ℕ} (hn : 26 ≤ n) :
    2^(2*(n-16)+7+1)*factor 8 16+5 ≤ 2*8^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [show 2*(n+1-16)+7+1=2*(n-16)+7+1+2 by omega,
        pow_add _ _ 2, pow_succ 8, mul_right_comm, show (2:ℕ)^2=4 by decide]
    change 2^(2*(n-16)+8)*factor 8 16+5 ≤ 2*8^n at ih
    omega

/-- With sixteen initial ones, the two outer bits never agree
against the middle bit at spacing eight. E.g. this holds across
period-eight pieces of length at least sixteen. -/
theorem uniform8 {n w : ℕ} {b v : ℕ → ℕ}
    (hn : 26 ≤ n) (hw : 0 < w) (hv : Stream b v) (h₀ : v 0 = 9^n*w)
    (ho : ∀ i < 16, b i = 1)
    (hb : ∀ i, b (i+16)+b i = b (i+8) ∨ b (i+16)+b i = b (i+8)+1) :
    Cheaper (2*8^n*w-5) :=
  filtered_descent (d := 8) (h := 7) (t := 12) (Or.inr (Or.inr rfl))
    (by decide) (by omega) hw hv h₀ ho hb (price8 hn)



theorem periodic_pieces {n w : ℕ} {b v : ℕ → ℕ}
    (hn : 26 ≤ n) (hw : 0 < w) (hv : Stream b v) (h₀ : v 0 = 9^n*w)
    (ho : ∀ i < 16, b i = 1) (hb : ∀ i, b i ≤ 1) (hc : Pieces 8 16 b) :
    Cheaper (2*8^n*w-5) :=
  uniform8 hn hw hv h₀ ho (pieces_filtered (p := 8) (by decide) hb hc)


#print axioms binary
#print axioms enter_binary
#print axioms artificial
#print axioms margin
#print axioms filtered_descent
#print axioms uniform
#print axioms periodic_pieces

end CollatzConjecture.SignedDelayScore
