import Collatz.Community.Ledger.OriginalInverseBandClockNow

namespace CollatzConjecture.OriginalNarrowBandArithmeticNow
open PureIntegerRelayTail (a B)
set_option maxHeartbeats 6000000

/-- A fixed rational mesh using only legal six-period padding.
    The first crossing lands strictly inside the desired narrow band. -/
theorem tune (X Y : ℕ) (hX : 0<X) (hY : 0<Y)
    (hlo : Y<3*X) (hhi : 2*X≤Y) :
    ∃ j : ℕ, j≤40 ∧
      67*(Y*3^(41*j))≤128*(X*2^(65*j)) ∧
      32*(X*2^(65*j))<17*(Y*3^(41*j)) := by
  let A := fun j : ℕ => X*2^(65*j)
  let Z := fun j : ℕ => Y*3^(41*j)
  have h40 : 67*Z 40≤128*A 40 := by
    have c : 201*(3:ℕ)^(41*40)<128*(2:ℕ)^(65*40) := by decide +kernel
    calc
      _ = (67*3^(41*40))*Y := by dsimp [Z];ring
      _ ≤ (67*3^(41*40))*(3*X) := Nat.mul_le_mul_left _ hlo.le
      _ = (201*3^(41*40))*X := by ring
      _ ≤ (128*2^(65*40))*X := Nat.mul_le_mul_right X c.le
      _ = _ := by dsimp [A];ring
  let ex : ∃ j : ℕ, 67*Z j≤128*A j := ⟨40,h40⟩
  let j := Nat.find ex
  have hj : 67*Z j≤128*A j := Nat.find_spec ex
  have jcap : j≤40 := Nat.find_min' ex h40
  have jp : 0<j := by
    by_contra! bad
    have he : j=0 := by omega
    rw [he] at hj
    simp [Z,A] at hj
    omega
  have last : 128*A (j-1)<67*Z (j-1) := by
    by_contra! bad
    exact (Nat.find_min ex (show j-1<Nat.find ex by change j-1<j;omega)) bad
  have Astep : A j=A (j-1)*2^65 := by
    dsimp [A]
    rw [show 65*j=65*(j-1)+65 by omega,pow_add]
    ring
  have Zstep : Z j=Z (j-1)*3^41 := by
    dsimp [Z]
    rw [show 41*j=41*(j-1)+41 by omega,pow_add]
    ring
  have constant : 32*67*(2:ℕ)^65<17*128*(3:ℕ)^41 := by decide +kernel
  have less : 128*(32*A j)<128*(17*Z j) := calc
    _ = (32*2^65)*(128*A (j-1)) := by rw [Astep];ring
    _ < (32*2^65)*(67*Z (j-1)) := Nat.mul_lt_mul_of_pos_left last (by positivity)
    _ = (32*67*2^65)*Z (j-1) := by ring
    _ ≤ (17*128*3^41)*Z (j-1) := Nat.mul_le_mul_right _ constant.le
    _ = _ := by rw [Zstep];ring
  exact ⟨j,jcap,hj,Nat.lt_of_mul_lt_mul_left less⟩

/-- Exact positive affine balances in the tuned leading band realize
    the actual normalized interval (33/64,17/32). -/
theorem narrow_cash (B C y P U L Z R : ℕ)
    (hB : 512≤B) (hP : 0<P) (hL : 0<L) (hZ : 0<Z)
    (source : L*(B-1)≤y) (target : y≤L*B)
    (head : 512*P*U≤B) (carry : R≤U*Z) (balance : Z*C+R=U*y)
    (lo : 67*Z≤128*(P*U*L)) (hi : 32*(P*U*L)<17*Z) :
    33*B<64*(P*C) ∧ 32*(P*C)<17*B := by
  constructor
  · by_contra! bad
    have h1 : 128*P*(Z*C)≤66*Z*B := by
      have hh := Nat.mul_le_mul_left (2*Z) bad
      nlinarith only [hh]
    have h2 : 512*P*R≤Z*B := calc
      _ ≤ (512*P)*(U*Z) := Nat.mul_le_mul_left _ carry
      _ = Z*(512*P*U) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ head
    have h3 : 67*Z*(B-1)≤128*P*(U*y) := calc
      _ ≤ (128*(P*U*L))*(B-1) := Nat.mul_le_mul_right _ lo
      _ = (128*P*U)*(L*(B-1)) := by ring
      _ ≤ (128*P*U)*y := Nat.mul_le_mul_left _ source
      _ = _ := by ring
    have h4 : 512*P*(U*y)≤265*Z*B := by
      rw [←balance]
      nlinarith only [h1,h2]
    have h5 : 268*Z*(B-1)≤265*Z*B := by nlinarith only [h3,h4]
    have hb : 265*B<268*(B-1) := by omega
    have bad' := Nat.mul_lt_mul_of_pos_left hb hZ
    nlinarith only [h5,bad']
  · have h1 : Z*(32*(P*C))≤32*P*(U*y) := by
      rw [←balance]
      nlinarith
    have h2 : 32*P*(U*y)≤(32*(P*U*L))*B := by
      have hh := Nat.mul_le_mul_left (32*P*U) target
      nlinarith only [hh]
    have h3 : (32*(P*U*L))*B<Z*(17*B) := by
      have hh := Nat.mul_lt_mul_of_pos_right hi (show 0<B by omega)
      nlinarith only [hh]
    exact Nat.lt_of_mul_lt_mul_left (h1.trans_lt (h2.trans_lt h3))

theorem narrow_head (t H I D : ℕ) (origin : 3^H≤t)
    (cash : (2:ℕ)^(I+D)≤3^H) :
    I<a t ∧ 512≤B t ∧ 512*2^D*2^I≤B t := by
  have h3 : (3:ℕ)^H≤2^(2*H) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hi : I+D≤2*H := by
    by_contra! bad
    have hp : (2:ℕ)^(2*H+1)≤2^(I+D) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hp
    have pos := Nat.two_pow_pos (2*H)
    have leq := cash.trans h3
    omega
  have hp3 : ∀ j : ℕ, j+1≤(3:ℕ)^j := by
    intro j
    induction j with
    | zero => decide
    | succ k ih => rw [pow_succ];omega
  have hh := hp3 H
  have ha : I+D+10≤a t := by unfold a;omega
  have hpow : (2:ℕ)^(I+D+10)≤2^a t :=
    Nat.pow_le_pow_right (by decide) ha
  rw [pow_add (2:ℕ) (I+D) 10] at hpow
  norm_num at hpow
  have pp := Nat.two_pow_pos (I+D)
  have ep : (512:ℕ)*2^D*2^I=512*2^(I+D) := by rw [pow_add];ring
  refine ⟨by omega,by unfold B;omega,?_⟩
  rw [ep]
  unfold B
  omega

#print axioms tune
#print axioms narrow_cash
#print axioms narrow_head
end CollatzConjecture.OriginalNarrowBandArithmeticNow
