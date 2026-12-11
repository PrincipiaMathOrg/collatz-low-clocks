import Collatz.Community.Ledger.OriginalTwoDonorResidualClocks

/-! # Slopes of a repeated comparison between two residual upper arms

On two different parents with the same scalar clocks and post-words,
the coefficients of the parent must agree. Their binary orders fix the
difference of the two post-clocks.
-/
namespace CollatzConjecture.OriginalTwoDonorResidualSlopes

open Function
open OriginalSinglePairReduction (upper)
open OriginalPositiveCenterTwoBlock (Return)
open OriginalPositiveCenterTwoDonors (Donors)
open OriginalPairReturnCriterion (Shape Holds)
open OriginalTwoDonorResidualClocks (clockDet clock_divisor)
open TriplingPhysicalBitHorizonWords (Route odds offset route_iff)
open private shifted from Collatz.Community.Ledger.OriginalTwoDonorResidualClocks
open private determine from Collatz.Community.Ledger.OriginalPairReturnCriterion
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
local notation "T" => shortcutStep

/-- An actual comparison includes both returns to one parent and the
ordinary words on the two reduced upper arms. -/
def Observed (s : Shape) (u v : List Bool) (k m l h Y : ℕ) : Prop :=
  ∃ A D C E x y, Donors k m l h Y A D C E ∧
    Route u (upper D) x ∧ Route v (upper E) y ∧ Holds s x y

private theorem label {k m X C D : ℕ} (donor : Return k m X C D) :
    3^k*(upper D+10) = 9*(2^m*X+1) := by
  obtain ⟨v, vp, mass, _, form⟩ := donor.cofactor
  have dp : 0 < 3^(2*k)*v := by positivity
  have ph := donor.auxiliary_phase
  have plus : upper D+10 = 9*(D+1) := by unfold upper; omega
  rw [plus, form, Nat.sub_add_cancel dp, ← mass, show 3*k = k+2*k by omega, pow_add]
  ring

private theorem line {s : Shape} {u v : List Bool} {k m l h Y : ℕ}
    (obs : Observed s u v k m l h Y) :
    let L := s.left*2^v.length*3^(odds u)
    let R := s.right*2^u.length*3^(odds v)
    let c := s.left*2^v.length*offset u+2^u.length*2^v.length*s.addLeft+10*R
    let d := s.right*2^u.length*offset v+2^u.length*2^v.length*s.addRight+10*L
    (9*L*3^l+(3^k*3^l)*c+R*3^k*(9*2^h))+(9*L*3^l*2^m)*Y =
      (9*R*3^k+(3^k*3^l)*d)+(81*R*3^k*2^h)*Y := by
  obtain ⟨A, D, C, E, x, y, donors, lo, hi, hit⟩ := obs
  dsimp only
  let L := s.left*2^v.length*3^(odds u)
  let R := s.right*2^u.length*3^(odds v)
  let c := s.left*2^v.length*offset u+2^u.length*2^v.length*s.addLeft+10*R
  let d := s.right*2^u.length*offset v+2^u.length*2^v.length*s.addRight+10*L
  have gate : L*(upper D+10)+c = R*(upper E+10)+d :=
    shifted ((route_iff ..).mp lo) ((route_iff ..).mp hi) hit
  have p := label donors.lower
  have yp : 0 < Y := (Nat.zero_le _).trans_lt donors.lower.lower_price
  have q : 3^l*(upper E+10)+9*2^h = 81*2^h*Y+9 := calc
    _ = 9*(2^h*(upper Y+1)+1) := by rw [label donors.upper_donor]; ring
    _ = _ := by rw [show upper Y+1 = 9*Y by unfold upper; omega]; ring
  change (9*L*3^l+(3^k*3^l)*c+R*3^k*(9*2^h))+(9*L*3^l*2^m)*Y =
    (9*R*3^k+(3^k*3^l)*d)+(81*R*3^k*2^h)*Y
  calc
    _ = L*3^l*(9*(2^m*Y+1))+(3^k*3^l)*c+R*3^k*(9*2^h) := by ring
    _ = (3^k*3^l)*(L*(upper D+10)+c)+R*3^k*(9*2^h) := by rw [← p]; ring
    _ = (3^k*3^l)*(R*(upper E+10)+d)+R*3^k*(9*2^h) := by rw [gate]
    _ = R*3^k*(3^l*(upper E+10)+9*2^h)+(3^k*3^l)*d := by ring
    _ = _ := by rw [q]; ring

private theorem binary_order {a : ℕ} (odd : Odd a) (n : ℕ) :
    (2^n*a).factorization 2 = n := by
  obtain ⟨z, hz⟩ := odd
  have nz : a ≠ 0 := by omega
  have unit : ¬ 2 ∣ a := by omega
  rw [Nat.factorization_mul (by positivity) nz, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd unit, Nat.add_zero]

/-- Two actual instances of the same post-words force both the binary
clock identity and the ternary slope identity. -/
theorem repeated {s : Shape} {u v : List Bool} {k m l h Y Z : ℕ} (different : Y < Z)
    (atY : Observed s u v k m l h Y) (atZ : Observed s u v k m l h Z) :
    v.length+m = u.length+h ∧ s.left*3^(odds u+l) = (9*s.right)*3^(odds v+k) := by
  have slopes := (determine different (line atY) (line atZ)).2
  have eqn : 2^(v.length+m)*(s.left*3^(odds u+l)) =
      2^(u.length+h)*((9*s.right)*3^(odds v+k)) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
    calc
      _ = 9*(s.left*2^v.length*3^(odds u))*3^l*2^m := by simp only [pow_add]; ring
      _ = 81*(s.right*2^u.length*3^(odds v))*3^k*2^h := slopes
      _ = _ := by simp only [pow_add]; ring
  have lo : Odd (s.left*3^(odds u+l)) :=
    (show Odd s.left by cases s <;> decide).mul (by decide : Odd (3:ℕ)).pow
  have hi : Odd ((9*s.right)*3^(odds v+k)) :=
    (show Odd (9*s.right) by cases s <;> decide).mul (by decide : Odd (3:ℕ)).pow
  have clock := congrArg (fun n : ℕ => n.factorization 2) eqn
  change (2^(v.length+m)*(s.left*3^(odds u+l))).factorization 2 =
    (2^(u.length+h)*((9*s.right)*3^(odds v+k))).factorization 2 at clock
  rw [binary_order lo, binary_order hi] at clock
  rw [clock] at eqn
  exact ⟨clock, Nat.eq_of_mul_eq_mul_left (by positivity) eqn⟩

theorem different_halving_clocks {k m l h Y A D C E : ℕ}
    (donors : Donors k m l h Y A D C E) (long1 : m+21 ≤ k) (long2 : h+21 ≤ l) : m ≠ h := by
  rintro rfl
  obtain ⟨dv, positive, _⟩ := clock_divisor donors.lower donors.upper_donor
  have large := Nat.le_of_dvd positive dv
  have bound : clockDet m m < 3^(3*min k l) := calc
    _ < 2^(m+4) := by
      simp only [clockDet, min_self, Nat.sub_self, pow_zero, mul_one, one_mul, pow_add]
      have : 0 < 2^m := by positivity
      omega
    _ ≤ 3^(m+4) := Nat.pow_le_pow_left (by decide) _
    _ ≤ 3^(3*min k l) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Synchronous post-words of any fixed length can realize a given
comparison shape at most once for this choice of scalar clocks. -/
theorem synchronous_unique {s : Shape} {u v : List Bool} {k m l h Y Z : ℕ}
    (long1 : m+21 ≤ k) (long2 : h+21 ≤ l) (same : u.length = v.length)
    (atY : Observed s u v k m l h Y) (atZ : Observed s u v k m l h Z) : Y = Z := by
  have unequal : m ≠ h := by
    obtain ⟨_, _, _, _, _, _, donors, _⟩ := atY
    exact different_halving_clocks donors long1 long2
  rcases lt_trichotomy Y Z with lt | eq | gt
  · have clocks := (repeated lt atY atZ).1
    omega
  · exact eq
  · have clocks := (repeated gt atZ atY).1
    omega

/-- For fixed donor clocks and any fixed synchronous post-clock, only
finitely many parents can realize this shape, even when the parity words
and all donor labels vary with the parent. -/
theorem synchronous_finite (s : Shape) {k m l h : ℕ} (n : ℕ)
    (long1 : m+21 ≤ k) (long2 : h+21 ≤ l) :
    Set.Finite {Y : ℕ | ∃ A D C E, Donors k m l h Y A D C E ∧
      Holds s (T^[n] (upper D)) (T^[n] (upper E))} := by
  let family (p : List.Vector Bool n × List.Vector Bool n) : Set ℕ :=
    {Y | Observed s p.1.1 p.2.1 k m l h Y}
  have finite : (⋃ p, family p).Finite := Set.finite_iUnion fun p => Set.Subsingleton.finite (by
    intro Y a Z b
    exact synchronous_unique long1 long2 (p.1.2.trans p.2.2.symm) a b)
  apply finite.subset
  rintro Y ⟨A, D, C, E, donors, hit⟩
  obtain ⟨u, ul, lo⟩ := words n (upper D)
  obtain ⟨v, vl, hi⟩ := words n (upper E)
  exact Set.mem_iUnion.mpr ⟨(⟨u, ul⟩, ⟨v, vl⟩), A, D, C, E, _, _, donors, lo, hi, hit⟩

#print axioms repeated
#print axioms synchronous_unique
#print axioms synchronous_finite
end CollatzConjecture.OriginalTwoDonorResidualSlopes
