import Collatz.Community.Ledger.InverseTree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signed word certificates for descent

The additive contribution of a gap word has both a recursive and a
prefix sum form. An integral affine equation with an odd endpoint
recovers the entire positive path by coprimality. This works after
translating any negative anchor. For the special anchor −1 the
existence of a longer representation of the signed numerator alone
produces a smaller positive odd start. No window fee is needed.
Existence of such a representation is a separate question.
-/

namespace CollatzConjecture.InverseTree.SignedWord

/-- Additive contribution of an exponent word after clearing its denominators. -/
def weight : List ℕ → ℕ
  | [] => 0
  | e::w => 3^w.length + 2^e * weight w

theorem weight_range (w : List ℕ) :
    weight w = ∑ i ∈ Finset.range w.length, 3^(w.length-1-i)*2^((w.take i).sum) := by
  induction w with
  | nil => simp [weight]
  | cons e w ih =>
    rw [weight, List.length_cons, Finset.sum_range_succ', add_comm, ih, Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, List.take_zero, List.sum_nil, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [List.take_succ_cons, List.sum_cons, pow_add, show w.length-(i+1)=w.length-1-i by omega]
    ring

def numerator (e : ℕ) (w : List ℕ) : ℤ :=
  -(3:ℤ)^w.length + ∑ i ∈ Finset.range w.length,
    (3:ℤ)^(w.length-1-i)*2^(e+(w.take i).sum-1)

theorem numerator_eq {e : ℕ} (he : 2 ≤ e) (w : List ℕ) :
    2*numerator e w = (weight (e::w) : ℤ) - 3^(w.length+1) := by
  have s : (∑ i ∈ Finset.range w.length,
      (3:ℤ)^(w.length-1-i)*2^(e+(w.take i).sum-1)) = 2^(e-1) * (weight w : ℤ) := by
    rw [weight_range, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show e+(w.take i).sum-1=e-1+(w.take i).sum by omega, pow_add]
    push_cast
    ring
  have p : (2:ℤ)^e = 2^(e-1)*2 := by rw [←pow_succ, Nat.sub_add_cancel (by omega)]
  rw [numerator, s, weight]
  push_cast
  rw [p, pow_succ]
  ring

end CollatzConjecture.InverseTree.SignedWord

namespace CollatzConjecture.InverseTree.SignedWord


/-- Endpoint integrality suffices for an entire positive gap word to be
realized. Recover the first intermediate integer by cancelling a power
of three modulo the first power of two. Oddness follows from the step. -/
theorem of_affine {w : List ℕ} {x Y : ℕ} (yo : Y%2=1)
    (pos : ∀ e ∈ w, 1 ≤ e) (h : 2^w.sum*Y = 3^w.length*x + weight w) :
    Back Y w.length (w.sum-w.length) x := by
  induction w generalizing x with
  | nil =>
    simp [weight] at h
    subst x
    exact .base yo
  | cons e w ih =>
    have ep := pos e (by simp)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    have pos' : ∀ a ∈ w, 1 ≤ a := fun a am => pos a (by simp [am])
    have len : w.length ≤ w.sum := by
      exact List.length_le_sum_of_one_le w pos'
    simp only [List.sum_cons, List.length_cons, weight, pow_add, pow_succ 3] at h
    have H : 2^(b+1)*(2^w.sum*Y) = 3^w.length*(3*x+1)+2^(b+1)*weight w := by
      rw [←mul_assoc, h, Nat.succ_eq_add_one]; ring
    have cp := ((show Nat.Coprime 3 2 by decide).pow_left w.length).pow_right (b+1)
    have dv : 2^(b+1) ∣ 3^w.length*(3*x+1) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_right (2^(b+1)) (weight w))).mpr
      rw [← H]
      exact dvd_mul_right _ _
    obtain ⟨v,hv⟩ := cp.symm.dvd_of_dvd_mul_left dv
    have xv : x%2=1 := by rw [pow_succ, mul_comm _ 2, mul_assoc] at hv; omega
    have hv' : 2^w.sum*Y = 3^w.length*v + weight w := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (b+1))
      rw [hv] at H
      rw [H]
      ring
    have path := (ih pos' hv').lift xv hv
    rw [List.length_cons, List.sum_cons, show b+1+w.sum-(w.length+1)=w.sum-w.length+b by omega]
    exact path

end CollatzConjecture.InverseTree.SignedWord

namespace CollatzConjecture.InverseTree.SignedWord

/-- Evaluate the word at the arbitrary signed anchor −A. If its image
is p / 2^D and translating the input by 2^b W gives an odd integer Y
at the endpoint, all intermediate points of the translated word are
genuine odd integers. The clock need not be reduced. -/
theorem anchored {A b D W Y z : ℕ} {p : ℤ} {w : List ℕ}
    (yo : Y%2=1) (pos : ∀ e ∈ w, 1 ≤ e) (clock : w.sum = D+b)
    (valz : z+A=2^b*W)
    (signed : (2:ℤ)^b*p = weight w - (3:ℤ)^w.length*A)
    (term : (2:ℤ)^D*Y = 3^w.length*W+p) :
    Back Y w.length (D+b-w.length) z := by
  rw [←clock]
  apply of_affine yo pos
  rw [clock]
  have zz : (z:ℤ)+A = 2^b * W := by exact_mod_cast valz
  have eq : (2:ℤ)^(D+b)*Y = 3^w.length*z+weight w := by
    calc
      _ = 2^b*((2:ℤ)^D*Y) := by rw [pow_add]; ring
      _ = 3^w.length*(2^b*(W:ℤ))+2^b*p := by rw [term]; ring
      _ = _ := by rw [signed, ←zz]; ring
  exact_mod_cast eq

/-- The displayed signed sum for a longer word yields the actual
smaller positive odd ancestor at the original depth. This does not
assume a bound on the height, the error, or the competing clock. -/
theorem longer {L D j j' W Y x e : ℕ} {p : ℤ} {w : List ℕ}
    (yo : Y%2=1) (wp : 0 < W) (lt : j < j') (le : j' ≤ L)
    (valx : x+1=2^(L-j+1)*W)
    (term : (2:ℤ)^D*Y=3^L*W+p)
    (he : 2 ≤ e) (pos : ∀ a ∈ w, 1 ≤ a)
    (len : w.length+1=j') (clock : e+w.sum=D+1)
    (signed : p = numerator e w) :
    ∃ z : ℕ, 0 < z ∧ z < x ∧ z%2=1 ∧ z+1=2^(L-j'+1)*W ∧
      Back Y L (D+1-j') z := by
  let u := 2*(3^(L-j')*W)-1
  have hu : u+1=2^1*(3^(L-j')*W) := by
    have h : 0 < 3^(L-j')*W := by positivity
    dsimp [u]
    omega
  have lens : (e::w).length=j' := by simpa using len
  have a : Back Y (e::w).length (D+1-(e::w).length) u := by
    refine anchored (w:=e::w) (p:=p) yo ?_ (by simpa using clock) hu ?_ ?_
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi'
      · omega
      · exact pos _ hi'
    · rw [signed, List.length_cons, pow_one, Nat.cast_one, mul_one]
      exact numerator_eq he w
    · rw [term, lens, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ←mul_assoc, ←pow_add,
          Nat.add_sub_of_le le]
  rw [lens] at a
  have eq : 2^((L-j')+(j'-j))*(u+1)=3^(L-j')*(x+1) := by
    rw [valx, hu, show L-j'+(j'-j)=L-j by omega, pow_succ]
    ring
  obtain ⟨z, path, vz⟩ := a.pad eq
  rw [Nat.add_sub_of_le le] at path
  have zo := path.odd
  have two := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j'-j by omega)
  have ge := Nat.mul_le_mul_right (z+1) two
  refine ⟨z, by omega, by omega, zo, ?_, path⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (j'-j))
  rw [vz, valx, ←mul_assoc, ←pow_add, show j'-j+(L-j'+1)=L-j+1 by omega]

end CollatzConjecture.InverseTree.SignedWord

namespace CollatzConjecture.InverseTree.SignedWord
open Function Erdos1135.Tao

private theorem odd_escape_iff {z : ℕ} (zo : Odd z) (j : ℕ) :
    HasUnboundedOrbit (syracuse^[j] z) ↔ HasUnboundedOrbit z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply, ih (syracuse_odd z), hasUnboundedOrbit_syracuse_iff_of_odd zo]

/-- A longer representation of the same signed residual gives strict
descent on positive escaping starts. No estimate on Y is used. -/
theorem longer_escape {L D j j' W Y x e : ℕ} {p : ℤ} {w : List ℕ}
    (yo : Odd Y) (wp : 0 < W) (lt : j < j') (le : j' ≤ L)
    (valx : x+1=2^(L-j+1)*W) (hit : syracuse^[L] x=Y)
    (term : (2:ℤ)^D*Y=3^L*W+p)
    (he : 2 ≤ e) (pos : ∀ a ∈ w, 1 ≤ a)
    (len : w.length+1=j') (clock : e+w.sum=D+1)
    (signed : p = numerator e w) :
    ∃ z : ℕ, 0 < z ∧ z < x ∧ Odd z ∧ z+1=2^(L-j'+1)*W ∧
      Back Y L (D+1-j') z ∧ syracuse^[L] z=Y ∧ (HasUnboundedOrbit x → HasUnboundedOrbit z) := by
  obtain ⟨z,zp,zx,oddz,hz,a⟩ := longer (Nat.odd_iff.mp yo) wp lt le valx term he pos len clock signed
  have zo := Nat.odd_iff.mpr oddz
  have xo : Odd x := by
    rw [pow_succ, mul_comm _ 2, mul_assoc] at valx
    exact Nat.odd_iff.mpr (by omega)
  have same := a.realize syracuse syracuseExponent
    (fun u _ => Nat.odd_iff.mp (syracuse_odd u))
    (fun u _ => two_pow_syracuseExponent_mul_syracuse u)
  refine ⟨z,zp,zx,zo,hz,a,same,fun unb => (odd_escape_iff zo L).mp ?_⟩
  rw [same,←hit]
  exact (odd_escape_iff xo L).mpr unb

#print axioms of_affine
#print axioms anchored
#print axioms longer_escape
end CollatzConjecture.InverseTree.SignedWord
