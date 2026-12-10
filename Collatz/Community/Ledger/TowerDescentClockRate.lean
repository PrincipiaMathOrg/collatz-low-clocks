import Collatz.Community.Ledger.TowerDescentPlacement

/-!
# Two consecutive possibilities for the first jointly affordable block

Let R(k) be the least r with 81^k 9^r ≤ 16^k 64^r. At the original
tariff 196609, the first block whose minimum simultaneous maximum fits
the wallet is either R(k)+6 or R(k)+7, uniformly in the cofactor and
the position of the original price within the physical interval.
-/
namespace CollatzConjecture.TowerDescentClockRate

open TowerDescentPlacement (Chain Witness)

def threshold (k i : ℕ) : Prop := 81^k*9^i ≤ 16^k*64^i

private theorem self_threshold (k : ℕ) : threshold k k := by
  unfold threshold
  rw [←mul_pow,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

noncomputable def R (k : ℕ) : ℕ := by
  classical exact Nat.find (show ∃ i, threshold k i from ⟨k,self_threshold k⟩)

theorem threshold_R (k : ℕ) : threshold k (R k) := by
  classical exact Nat.find_spec (show ∃ i, threshold k i from ⟨k,self_threshold k⟩)

private theorem le_of_threshold {k i : ℕ} (h : threshold k i) : R k ≤ i := by
  classical exact Nat.find_min' (show ∃ i, threshold k i from ⟨k,self_threshold k⟩) h

theorem R_le (k : ℕ) : R k≤k := le_of_threshold (self_threshold k)

/-- An exact telescoping identity with no truncated subtraction. -/
theorem balance {i y z : ℕ} (h : Chain i y z) :
    55*(64^i*z)+7*9^i=55*(9^i*y)+7*64^i := by
  induction h with
  | nil => simp
  | @cons r y u z move rest ih =>
    rw [pow_succ,pow_succ]
    have a:=congrArg (fun t : ℕ => 64*t) ih
    have b:=congrArg (fun t : ℕ => (55*9^r)*t) move
    nlinarith only [a,b]

private theorem bounds {i y z : ℕ} (h : Chain i y z) (zp : 0<z) :
    9^i*y≤64^i*z ∧ 48*(64^i*z)≤55*(9^i*y) := by
  have id:=balance h
  have ab: (9:ℕ)^i≤64^i := Nat.pow_le_pow_left (by decide) _
  have zz : 64^i≤64^i*z := Nat.le_mul_of_pos_right _ zp
  constructor <;> omega

private theorem head_bounds {k w y : ℕ} (head : 81*(3^(4*k)*w)+43=256*y) :
    81*(81^k*w)≤256*y ∧ 2*y≤81^k*w := by
  rw [pow_mul,show (3:ℕ)^4=81 by decide] at head
  have p : 0<81^k*w := by
    by_contra! hn
    omega
  omega

/-- Any paid endpoint must be at least six blocks past the power threshold. -/
theorem necessary {k w y z i B : ℕ} (head : 81*(3^(4*k)*w)+43=256*y)
    (path : Chain i y z) (zp : 0<z) (near : B<8*(2^(4*k)*w))
    (paid : 196609*(18*z-1)≤B) : R k+6 ≤ i := by
  rw [pow_mul,show (2:ℕ)^4=16 by decide] at near
  have hb:=(head_bounds head).1
  have hz:=(bounds path zp).1
  have pay : (196609*17)*z < 8*(16^k*w) := by omega
  have raw : ((196609*17*81)*(81^k*9^i))*w < ((8*256)*(16^k*64^i))*w := calc
    _ = ((196609*17)*9^i)*(81*(81^k*w)) := by ring
    _ ≤ ((196609*17)*9^i)*(256*y) := Nat.mul_le_mul_left _ hb
    _ = ((196609*17)*256)*(9^i*y) := by ring
    _ ≤ ((196609*17)*256)*(64^i*z) := Nat.mul_le_mul_left _ hz
    _ = (256*64^i)*((196609*17)*z) := by ring
    _ < (256*64^i)*(8*(16^k*w)) := Nat.mul_lt_mul_of_pos_left pay (by positivity)
    _ = _ := by ring
  have cut := Nat.lt_of_mul_lt_mul_right raw
  have strict : 64^6*(81^k*9^i)<9^6*(16^k*64^i) := by
    let A:=81^k*9^i
    let C:=16^k*64^i
    change (196609*17*81)*A<(8*256)*C at cut
    change 64^6*A<9^6*C
    norm_num at cut ⊢
    linarith only [cut,Nat.zero_le A]
  have enough : 6 ≤ i := by
    by_contra! short
    have base : (16:ℕ)^k≤81^k := Nat.pow_le_pow_left (by decide) _
    interval_cases i <;> norm_num at strict <;> linarith only [strict,base,Nat.zero_le ((16:ℕ)^k)]
  let j:=i-6
  have ij : i=j+6 := by dsimp [j];omega
  rw [ij,pow_add 9 j 6,pow_add 64 j 6] at strict
  have clean : (64^6*9^6)*(81^k*9^j)<(64^6*9^6)*(16^k*64^j) := by
    convert strict using 1 <;> ring
  have hr : R k≤j := le_of_threshold (Nat.lt_of_mul_lt_mul_left clean).le
  omega

/-- Every endpoint at seven blocks past a successful power threshold fits
even the tight end of the physical wallet. -/
theorem sufficient {k w y z j B : ℕ} (head : 81*(3^(4*k)*w)+43=256*y)
    (path : Chain (j+7) y z) (zp : 0<z) (room : 4*(2^(4*k)*w)≤B)
    (good : threshold k j) : 196609*(18*z-1)≤B := by
  rw [pow_mul,show (2:ℕ)^4=16 by decide] at room
  have hb:=(head_bounds head).2
  have hz:=(bounds path zp).2
  have raw : 64^j*((96*64^7)*z) ≤ 64^j*((55*9^7)*(16^k*w)) := calc
    _ = 2*(48*(64^(j+7)*z)) := by rw [pow_add];ring
    _ ≤ 2*(55*(9^(j+7)*y)) := Nat.mul_le_mul_left _ hz
    _ = (55*9^(j+7))*(2*y) := by ring
    _ ≤ (55*9^(j+7))*(81^k*w) := Nat.mul_le_mul_left _ hb
    _ = ((55*9^7)*w)*(81^k*9^j) := by rw [pow_add];ring
    _ ≤ ((55*9^7)*w)*(16^k*64^j) := Nat.mul_le_mul_left _ good
    _ = _ := by ring
  have cut:=Nat.le_of_mul_le_mul_left raw (by positivity)
  let U:=16^k*w
  change (96*64^7)*z≤(55*9^7)*U at cut
  have cap : (196609*18)*z≤4*U := by norm_num at cut ⊢;linarith only [cut,Nat.zero_le z]
  have small : 196609*(18*z-1)≤(196609*18)*z := by omega
  exact small.trans (cap.trans room)

private theorem split {r y z : ℕ} (h : Chain r y z) (i : ℕ) (le : i≤r) :
    ∃ u, Chain i y u ∧ Chain (r-i) u z := by
  induction h generalizing i with
  | nil =>
    have : i=0 := by omega
    subst i
    exact ⟨_,Chain.nil _,Chain.nil _⟩
  | @cons r y v z eqn tail ih =>
    cases i with
    | zero => exact ⟨y,Chain.nil _,Chain.cons eqn tail⟩
    | succ i =>
      obtain ⟨u,first,after⟩:=ih i (by omega)
      exact ⟨u,Chain.cons eqn first,by simpa using after⟩

def affordable (B y i : ℕ) : Prop := ∃ z, 0<z ∧ Chain i y z ∧ 196609*(18*z-1)≤B

private theorem positive_source {r u z : ℕ} (h : Chain r u z) (pos : 0<z) : 0<u := by
  cases h with
  | nil => exact pos
  | cons eqn _ => omega

/-- For the actual placed inputs the first successful block is one of two
consecutive integers. Its index counts blocks after the first eight steps. -/
theorem first_block {B k w y z : ℕ} (h : Witness k w y z)
    (near : B<8*(2^(4*k)*w)) (room : 4*(2^(4*k)*w)≤B) :
    ∃ f, (f=R k+6 ∨ f=R k+7) ∧ affordable B y f ∧ ∀ j<f, ¬affordable B y j := by
  classical
  obtain ⟨u,first,rest⟩:=split h.chain (R k+7) (by have := R_le k;omega)
  have up : 0<u := positive_source rest (by have p:=h.terminal;omega)
  have hit : affordable B y (R k+7) :=
    ⟨u,up,first,sufficient h.head first up room (threshold_R k)⟩
  have existsHit : ∃ i, affordable B y i := ⟨_,hit⟩
  let f:=Nat.find existsHit
  have atf : affordable B y f := Nat.find_spec existsHit
  obtain ⟨v,vp,chain,cash⟩:=atf
  have lo:=necessary h.head chain vp near cash
  have hi : f≤R k+7 := Nat.find_min' existsHit hit
  exact ⟨f,by omega,⟨v,vp,chain,cash⟩,fun _ lt => Nat.find_min existsHit lt⟩

#print axioms first_block
end CollatzConjecture.TowerDescentClockRate
