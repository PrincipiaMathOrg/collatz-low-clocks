import Collatz.Ledger.SignedPacketSeparated

/-!
# Delayed linear combinations in the packet shift

On 8*v' = 9*v + b, the sequence v(i+L) + v(i) - v(i+L-d)
has the same recurrence if the corresponding three input digits
give a binary difference. An affine identity at the beginning of
a long one-run permits a strictly smaller positive starting value.
The statement covers arbitrary L, with a uniform sufficient price.
-/

namespace CollatzConjecture.SignedPacketFilters

open Function SignedPacketSwitch
open SignedPacketSeparated (Cheaper)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def carry (d L : ℕ) : ℕ := 9^L - 8^d*9^(L-d)
def factor (d L : ℕ) : ℕ := carry d L + 8^L

def Launch (d h t : ℕ) : Prop :=
  (d,h,t) = (2,11,21) ∨ (d,h,t) = (6,7,13) ∨ (d,h,t) = (8,7,12)

def companion : Chart := ⟨3,1,7,0⟩

def jump (d h t : ℕ) : Edge :=
  ⟨⟨3^(h+1),1,1,0⟩, companion, 8^t, 9^t, carry d t, 3*t,
    if d = 2 then 9223372036854664270 else
    if d = 6 then 434374960734 else 44577056350⟩

theorem jump_valid {d h t : ℕ} (ha : Launch d h t) : (jump d h t).valid := by
  rcases ha with e | e | e <;> cases e <;> decide +kernel

theorem launch_bounds {d h t : ℕ} (ha : Launch d h t) :
    d ≤ t ∧ 1 ≤ t ∧ 2 ≤ h := by
  rcases ha with e | e | e <;> cases e <;> decide

def zero : Edge := ⟨companion,companion,8,9,0,3,1⟩
def one : Edge := ⟨companion,companion,8,9,1,3,6⟩

private theorem zero_valid : zero.valid := by decide +kernel
private theorem one_valid : one.valid := by decide +kernel

/-- The binary continuation of the filtered stream. -/
def Binary (z : ℕ → ℕ) : Prop :=
  ∀ i, 8*z (i+1) = 9*z i ∨ 8*z (i+1) = 9*z i+1

theorem visitor {z : ℕ → ℕ} {y k : ℕ} (hz : Binary z)
    (hy : companion.atValue (z 0) (shortcutStep^[k] y)) : HasUnboundedOrbit y := by
  have walk (i : ℕ) : ∃ j, companion.atValue (z i) (shortcutStep^[j] y) := by
    induction i with
    | zero => exact ⟨k,hy⟩
    | succ i ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨3+j, ?_⟩
      rw [iterate_add_apply]
      rcases hz i with h | h
      · exact Edge.advance zero_valid (v := z i) (w := z (i+1)) h hj
      · exact Edge.advance one_valid (v := z i) (w := z (i+1)) h hj
  have large (i : ℕ) : i < z i := by
    induction i with
    | zero => simp only [companion,Chart.atValue] at hy; omega
    | succ i ih => have := hz i; omega
  intro M
  obtain ⟨j,hj⟩ := walk (M+7)
  obtain ⟨k',hk'⟩ := exists_collatzIterate_eq_shortcutIterate j y
  refine ⟨k', ?_⟩
  rw [hk']
  have := large (M+7)
  simp only [companion,Chart.atValue] at hj
  omega

private theorem zeros {y k w : ℕ} (a : ℕ)
    (hy : companion.atValue (8^a*w) (shortcutStep^[k] y)) :
    ∃ j, companion.atValue (9^a*w) (shortcutStep^[j] y) := by
  induction a generalizing k w with
  | zero => exact ⟨k,by simpa using hy⟩
  | succ a ih =>
    have he : zero.input (8^(a+1)*w) (8^a*(9*w)) := by
      change 8*(8^a*(9*w)) = 9*(8^(a+1)*w)+0
      ring
    have hp := Edge.advance zero_valid he hy
    have hq : companion.atValue (8^a*(9*w)) (shortcutStep^[3+k] y) := by
      rw [iterate_add_apply]
      exact hp
    rw [pow_succ,mul_assoc]
    exact ih hq

private theorem carry_add {d t : ℕ} (hd : d ≤ t) (a : ℕ) :
    carry d (t+a) = carry d t * 9^a := by
  unfold carry
  rw [Nat.sub_mul, show t+a-d = t-d+a by omega, pow_add, pow_add, mul_assoc]

/-- Once the first t packets have been paid for, append any number
of zero packets to this artificial prefix. -/
theorem enter_binary {d h t L X y k : ℕ} {z : ℕ → ℕ}
    (ha : Launch d h t) (hl : t ≤ L) (hb : Binary z)
    (hi : 8^L*z 0 = 9^L*X + carry d L)
    (hy : shortcutStep^[k] y + 1 = 3^(h+1)*X) : HasUnboundedOrbit y := by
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
  have hs : (jump d h t).src.atValue X (shortcutStep^[k] y) := by
    change 1*shortcutStep^[k] y + 1 = 3^(h+1)*X+0
    simpa using hy
  have first : companion.atValue (8^a*w) (shortcutStep^[3*t+k] y) := by
    rw [iterate_add_apply]
    exact Edge.advance (jump_valid ha) hh hs
  obtain ⟨j,hj⟩ := zeros a first
  apply visitor (k := j) hb
  rwa [hw]


/-- The hypotheses contain only the given input stream. -/
def Stream (b v : ℕ → ℕ) : Prop :=
  ∀ i, 8*v (i+1) = 9*v i + b i

def Filtered (d L : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ i, b (i+L)+b i = b (i+(L-d)) ∨ b (i+L)+b i = b (i+(L-d))+1

def transform (d L : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℕ :=
  v (i+L) + v i - v (i+(L-d))

private theorem cut {b v : ℕ → ℕ} (hv : Stream b v) (d L i : ℕ) :
    transform d L v i + v (i+(L-d)) = v (i+L) + v i := by
  have hm : Monotone v := monotone_nat_of_le_succ fun j => by
    have := hv j; omega
  exact Nat.sub_add_cancel (le_trans (hm (show i+(L-d) ≤ i+L by omega))
    (Nat.le_add_right _ _))

theorem binary_transform {d L : ℕ} {b v : ℕ → ℕ}
    (hv : Stream b v) (hb : Filtered d L b) : Binary (transform d L v) := by
  intro i
  have h₁ := cut hv d L i
  have h₂ := cut hv d L (i+1)
  rw [show i+1+L=i+L+1 by omega, show i+1+(L-d)=i+(L-d)+1 by omega] at h₂
  have := hv i
  have ha := hv (i+L)
  have hr := hv (i+(L-d))
  have hh := hb i
  omega

private theorem ones {L : ℕ} {b v : ℕ → ℕ} (hv : Stream b v)
    (ho : ∀ i < L, b i = 1) {j : ℕ} (hj : j ≤ L) :
    8^j*(v j+1) = 9^j*(v 0+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : 8*(v (j+1)+1) = 9*(v j+1) := by
      have := hv j; rw [ho j (by omega)] at this; omega
    have hn := ih (by omega)
    rw [pow_succ 8, pow_succ 9]
    linear_combination 8^j*he + 9*hn

private theorem carry_value {d L : ℕ} (hd : d ≤ L) :
    carry d L + 8^d*9^(L-d) = 9^L := by
  apply Nat.sub_add_cancel
  calc
    _ ≤ 9^d*9^(L-d) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hd]

theorem transform_entry {d L : ℕ} {b v : ℕ → ℕ} (hd : d ≤ L)
    (hv : Stream b v) (ho : ∀ i < L, b i = 1) :
    8^L*transform d L v 0 = factor d L * v 0 + carry d L := by
  have ht := cut hv d L 0
  simp only [zero_add] at ht
  have h₁ := ones hv ho (le_refl L)
  have h₂ := ones hv ho (Nat.sub_le L d)
  have h₃ : 8^L*(v (L-d)+1) = (8^d*9^(L-d))*(v 0+1) := by
    calc
      _ = 8^d * (8^(L-d)*(v (L-d)+1)) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd]
      _ = _ := by rw [h₂,mul_assoc]
  have h₄ := carry_value hd
  unfold factor
  zify at ht h₁ h₃ h₄ ⊢
  linear_combination (8:ℤ)^L*ht + h₁ - h₃ - (↑(v 0)+1)*h₄

/-- A binary stream starting at the end of the artificial prefix
1^d 0^(L-d) already suffices, irrespective of how it was made. -/
theorem artificial {d h t L a W m : ℕ} {z : ℕ → ℕ}
    (ha : Launch d h t) (hl : t ≤ L) (hw : 0 < W) (hb : Binary z)
    (hi : 8^L*z 0 = 9^L*(9^a*W)+carry d L)
    (hc : 2^(2*a+h+1)*W ≤ m) : Cheaper m := by
  let k := 2*a+h+1
  let y := 2^k*W-1
  have hk : 3 ≤ k := by
    have hh := (launch_bounds ha).2.2
    dsimp [k]; omega
  have hlo : 8 ≤ 2^k*W := le_trans
    (show (2:ℕ)^3 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk)
    (Nat.le_mul_of_pos_right _ hw)
  change 2^k*W ≤ m at hc
  refine ⟨y, by dsimp [y]; omega, by dsimp [y]; omega, ?_, ?_⟩
  · have hh : 8 ∣ 2^k*W := dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) _
    obtain ⟨u,hu⟩ := hh
    dsimp only [y]; omega
  apply enter_binary (k := k) ha hl hb hi
  dsimp only [y]
  rw [adaptive_odd_shift _ _ hw, Nat.sub_add_cancel (by positivity : 0 < 3^k*W),
    show k = h+1+2*a by dsimp [k]; omega, pow_add, pow_mul,
    show (3:ℕ)^2 = 9 by decide, mul_assoc]

/-- The price test and three input bits are all that is needed
after the opening. The total delay can be arbitrarily large,
and there is no bound on the number of later digit changes. -/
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
  · have hh := Nat.mul_le_mul_right w hp
    rw [Nat.add_mul] at hh
    rw [← mul_assoc]
    omega

theorem uniform_price {d h L n : ℕ} (hd : d ≤ L) (hl : 1 ≤ L)
    (hn : 2*L+h+1 ≤ n) :
    2^(2*(n-L)+h+1)*factor d L+5 ≤ 2*8^n := by
  have hu : factor d L ≤ 9^L := by
    have ra : 8^L ≤ 8^d*9^(L-d) := by
      calc
        _ = 8^d*8^(L-d) := by rw [← pow_add, Nat.add_sub_of_le hd]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    exact le_trans (Nat.add_le_add_left ra _) (le_of_eq (carry_value hd))
  have hv : factor d L ≤ (2:ℕ)^(4*L) := by
    rw [pow_mul]
    exact le_trans hu (Nat.pow_le_pow_left (by decide) _)
  have hp : 2^(2*(n-L)+h+1)*factor d L ≤ 8^n := by
    calc
      _ ≤ 2^(2*(n-L)+h+1)*2^(4*L) := Nat.mul_le_mul_left _ hv
      _ = 2^(2*(n-L)+h+1+4*L) := (pow_add _ _ _).symm
      _ ≤ 2^(3*n) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8^n := by rw [pow_mul]; rfl
  have hlo : 8 ≤ 8^n := show (8:ℕ)^1 ≤ 8^n from Nat.pow_le_pow_right
    (by decide) (by omega)
  omega

/-- No price hypothesis and no cutoff on L. -/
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


/-- Piece lengths are arbitrary, and a piece may end partway
through a repetition. -/
def Pieces (p L : ℕ) (b : ℕ → ℕ) : Prop :=
  ∃ cut : ℕ → ℕ, cut 0 = 0 ∧
    ∀ j, cut j + L ≤ cut (j+1) ∧
      ∀ i, cut j ≤ i → i+p < cut (j+1) → b (i+p) = b i

/-- On either side of a change at least one of the equalities
at distance d or L−d still holds. This version uses equal gaps. -/
theorem pieces_filtered {p : ℕ} {b : ℕ → ℕ} (hp : 0 < p)
    (hb : ∀ i, b i ≤ 1) (hc : Pieces p (p+p) b) : Filtered p (p+p) b := by
  obtain ⟨cut,hz,hc⟩ := hc
  have hit (i : ℕ) : ∃ j, cut j ≤ i ∧ i < cut (j+1) := by
    induction i with
    | zero =>
      have h := (hc 0).1
      exact ⟨0,by omega,by omega⟩
    | succ i ih =>
      obtain ⟨j,hu,hv⟩ := ih
      by_cases hh : i+1 < cut (j+1)
      · exact ⟨j,by omega,hh⟩
      · have h := (hc (j+1)).1
        exact ⟨j+1,by omega,by omega⟩
  intro i
  obtain ⟨j,h₁,h₂⟩ := hit i
  have h₃ := hb (i+(p+p))
  have h₄ := hb i
  rw [show p+p-p=p by omega]
  by_cases hh : i+p < cut (j+1)
  · have := (hc j).2 i h₁ hh
    omega
  · have h := (hc (j+1)).1
    have h' := (hc (j+1)).2 (i+p) (by omega) (by omega)
    rw [Nat.add_assoc] at h'
    omega

theorem periodic_pieces {n w : ℕ} {b v : ℕ → ℕ}
    (hn : 26 ≤ n) (hw : 0 < w) (hv : Stream b v) (h₀ : v 0 = 9^n*w)
    (ho : ∀ i < 16, b i = 1) (hb : ∀ i, b i ≤ 1) (hc : Pieces 8 16 b) :
    Cheaper (2*8^n*w-5) :=
  uniform8 hn hw hv h₀ ho (pieces_filtered (p := 8) (by decide) hb hc)

#print axioms jump_valid
#print axioms visitor
#print axioms enter_binary
#print axioms binary_transform
#print axioms transform_entry
#print axioms artificial
#print axioms filtered_descent
#print axioms uniform_price
#print axioms uniform
#print axioms uniform8
#print axioms pieces_filtered
#print axioms periodic_pieces

end CollatzConjecture.SignedPacketFilters
