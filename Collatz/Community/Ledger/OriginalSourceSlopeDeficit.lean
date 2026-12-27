import Collatz.Community.Ledger.OriginalSparsePairedWords

/-! Exact first-deficit bounds for literal live sources. -/
namespace CollatzConjecture.OriginalSourceSlopeDeficit

open TriplingPhysicalBitHorizonWords
open OriginalSparsePairedWords (odds_append offset_append)

private theorem intercept_bound (w : List Bool)
    (prior : ∀ i < w.length, 2^i ≤ 3^(odds (w.take i))) :
    3 * offset w ≤ odds w * 3^(odds w) := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    have earlier : ∀ i < w.length, 2^i ≤ 3^(odds (w.take i)) := by
      intro i hi
      have h := prior i (by simp; omega)
      rwa [List.take_append_of_le_length hi.le] at h
    have last : 2^w.length ≤ 3^(odds w) := by
      have h := prior w.length (by simp)
      simpa only [List.take_append_of_le_length (le_refl w.length), List.take_length] using h
    have acc := ih earlier
    rw [odds_append, offset_append]
    cases b
    · simpa only [show odds [false] = 0 by decide, show offset [false] = 0 by decide,
        add_zero, pow_zero, one_mul, mul_zero] using acc
    · simp only [show odds [true] = 1 by decide, show offset [true] = 1 by decide, mul_one,
        pow_succ]
      nlinarith only [last, acc]

/-- At the first leading-slope deficit of a no-drop prefix, the exact
affine correction forces a small positive gap between the two powers. -/
theorem first_deficit {w : List Bool} {x y : ℕ}
    (route : Route w x y) (live : x ≤ y) (size : 2^(w.length-1) ≤ x)
    (prior : ∀ i < w.length, 2^i ≤ 3^(odds (w.take i)))
    (bad : 3^(odds w) < 2^w.length) :
    2^(w.length-1) ≤ 3^(odds w) ∧
    3*x*(2^w.length-3^(odds w)) ≤ odds w*3^(odds w) ∧
    3*(2^w.length-3^(odds w)) < 2*odds w := by
  have nonempty : 0 < w.length := by
    by_contra! zero
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simp [odds] at bad
  have tail (w : List Bool) (nonempty : 0 < w.length)
      (prior : ∀ i < w.length, 2^i ≤ 3^(odds (w.take i))) :
      2^(w.length-1) ≤ 3^(odds w) := by
    induction w using List.reverseRecOn with
    | nil => simp at nonempty
    | append_singleton pre b ih =>
      have a := prior pre.length (by simp)
      rw [List.take_append_of_le_length (le_refl pre.length), List.take_length] at a
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, odds_append, pow_add]
      exact a.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have short := tail w nonempty prior
  let A := 3^(odds w)
  let D := 2^w.length
  let d := D-A
  have dp : 0 < d := by dsimp [d,D,A]; omega
  have de : d+A=D := Nat.sub_add_cancel bad.le
  have equation := (route_iff ..).mp route
  have scaled := Nat.mul_le_mul_left D live
  change D*y=A*x+offset w at equation
  rw [equation] at scaled
  have bound : 3 * offset w ≤ odds w * A := intercept_bound w prior
  have cap : 3*x*d ≤ odds w*A := by
    rw [←de] at scaled
    nlinarith only [scaled,bound]
  have xp : 0 < x := lt_of_lt_of_le (by positivity : 0<2^(w.length-1)) size
  have ap : 0 < odds w := by
    by_contra! az
    have zero := Nat.eq_zero_of_le_zero az
    rw [zero,zero_mul] at cap
    exact (not_le_of_gt (by positivity : 0<3*x*d)) cap
  have dbl : D ≤ 2*x := by
    have ex : w.length=w.length-1+1 := by omega
    have dEq : D=2*2^(w.length-1) := by
      dsimp only [D]
      conv_lhs => rw [ex,pow_succ]
      exact Nat.mul_comm _ _
    rw [dEq]
    exact Nat.mul_le_mul_left 2 size
  have grow : odds w*A < odds w*(2*x) := Nat.mul_lt_mul_of_pos_left (bad.trans_le dbl) ap
  have comp : (3*d)*x < (2*odds w)*x := by
    calc _ = 3*x*d := by ring
         _ ≤ _ := cap
         _ < _ := grow
         _ = _ := by ring
  exact ⟨short,cap,Nat.lt_of_mul_lt_mul_right comp⟩

#print axioms first_deficit

/-- Two potential first deficits within a factor two in clock satisfy
the exact integer inequality underlying the exceptional-band estimate. -/
theorem near_gap_separation {i j a b : ℕ} (ij : i < j) (close : j ≤ 2*i)
    (loi : 2^(i-1) ≤ (3:ℕ)^a) (hii : 3^a < (2:ℕ)^i)
    (loj : 2^(j-1) ≤ (3:ℕ)^b) (hij : 3^b < (2:ℕ)^j)
    (smalli : 3*(2^i-3^a) < 2*i) (smallj : 3*(2^j-3^b) < 2*j) :
    3*2^(i-1) < 2*i*2^(j-i) := by
  let A := (3:ℕ)^a
  let C := (3:ℕ)^b
  let d := j-i
  let D := (2:ℕ)^d
  let G := (3:ℕ)^(b-a)
  let x := (2:ℕ)^i-A
  let y := (2:ℕ)^j-C
  have ab : a < b := by
    have le : (2:ℕ)^i ≤ 2^(j-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<(3:ℕ))).mp (hii.trans_le (le.trans loj))
  have e2 : D*2^i=2^j := by
    dsimp only [D,d]
    rw [←pow_add,Nat.sub_add_cancel ij.le]
  have e3 : G*A=C := by
    dsimp only [G,A,C]
    rw [←pow_add,Nat.sub_add_cancel ab.le]
  have xA : x+A=2^i := Nat.sub_add_cancel hii.le
  have yC : y+C=2^j := Nat.sub_add_cancel hij.le
  have e : D*A+D*x=G*A+y := by
    calc _ = D*(x+A) := by ring
         _ = 2^j := by rw [xA,e2]
         _ = _ := by rw [e3]; omega
  have dp : 0 < d := by dsimp only [d]; omega
  have d2 : 2 ≤ D := by
    change (2:ℕ)^1 ≤ 2^d
    exact Nat.pow_le_pow_right (by decide) dp
  have ev : Even D := (even_iff_two_dvd).mpr (dvd_pow_self 2 (by omega : d≠0))
  have od : Odd G := (by decide : Odd (3:ℕ)).pow
  have ne : D≠G := by
    intro eq
    have ev' := Nat.even_iff.mp ev
    have od' := Nat.odd_iff.mp od
    omega
  have lower : A ≤ y ∨ A ≤ D*x := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · right
      have gap := Nat.mul_le_mul_right A (show D+1 ≤ G by omega)
      rw [Nat.add_mul,one_mul] at gap
      omega
    · left
      have gap := Nat.mul_le_mul_right A (show G+1 ≤ D by omega)
      rw [Nat.add_mul,one_mul] at gap
      omega
  have cover : 3*A < 2*i*D := by
    rcases lower with lo | hi
    · have a := Nat.mul_le_mul_left 3 lo
      have b : 3*y < 2*j := smallj
      have c := Nat.mul_le_mul_left (2*i) d2
      omega
    · have a := Nat.mul_le_mul_left 3 hi
      have b := Nat.mul_lt_mul_of_pos_right smalli (show 0<D by omega)
      change 3*x*D < 2*i*D at b
      nlinarith only [a,b]
  exact (Nat.mul_le_mul_left 3 loi).trans_lt cover

#print axioms near_gap_separation

end CollatzConjecture.OriginalSourceSlopeDeficit
