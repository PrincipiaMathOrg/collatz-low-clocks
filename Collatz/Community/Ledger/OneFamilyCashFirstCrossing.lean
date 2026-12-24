import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

namespace CollatzConjecture.OneFamilyCashFirstCrossing

/-- The first above-one double, written with the denominator after the double. -/
theorem first_crossing_identity {x : ℚ} {r d u : ℕ}
    (gap : (1-x)*(3 : ℚ)^r*2^(d+1) = 2^(d+u)-1) :
    (2*x-1)*(3 : ℚ)^r*2^d = ((3 : ℚ)^r-2^u)*2^d+1 := by
  rw [pow_succ, pow_add] at gap
  linarith only [gap]

/-- Legal inverse odd steps above one divide the positive displacement
numerator by three while reducing its displayed denominator by one bit. -/
inductive OddBlock : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (d n : ℕ) : OddBlock 0 d n n
  | next {s d n z : ℕ} (tail : OddBlock s d n z) : OddBlock (s+1) (d+1) (3*n) z

theorem oddBlock_iff {s d n z : ℕ} :
    OddBlock s d n z ↔ s≤d ∧ n=3^s*z := by
  constructor
  · intro block
    induction block with
    | nil d n => simp
    | @next s d n z tail ih =>
      obtain ⟨sizes,size⟩ := ih
      refine ⟨Nat.succ_le_succ sizes,?_⟩
      rw [size,pow_succ]
      ring
  · induction s generalizing d n with
    | zero =>
      rintro ⟨_,rfl⟩
      simpa using OddBlock.nil d z
    | succ s ih =>
      rintro ⟨size,rfl⟩
      cases d with
      | zero => omega
      | succ d =>
        have short : OddBlock s d (3^s*z) z := ih ⟨Nat.le_of_succ_le_succ size,rfl⟩
        have eq : 3^(s+1)*z = 3*(3^s*z) := by rw [pow_succ]; ring
        rw [eq]
        exact OddBlock.next short

/-- After crossing from below one, the positive displacement has numerator
strictly smaller than the displayed power-of-two denominator. -/
theorem first_numerator_lt {G r d n : ℕ} (depth : 0<d) (gain_lt : G<3^r)
    (cross : 3^r*n=G*2^d+1) : n<2^d := by
  have two : 1<(2 : ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  have p : G*2^d+1 < (G+1)*2^d := by rw [Nat.add_mul,Nat.one_mul]; omega
  have bound : (G+1)*2^d≤3^r*2^d := Nat.mul_le_mul_right _ gain_lt
  rw [← cross] at p
  exact Nat.lt_of_mul_lt_mul_left (p.trans_le bound)

theorem prolongation_iff {G r d n s : ℕ} (depth : 0<d) (gain_lt : G<3^r) (pos : 0<n)
    (cross : 3^r*n=G*2^d+1) :
    (∃ z, OddBlock s d n z) ↔ 3^(r+s) ∣ G*2^d+1 := by
  have under : n<2^d := first_numerator_lt depth gain_lt cross
  have physical : (3^s ∣ n) → s<d := by
    intro divides
    have small := (Nat.le_of_dvd pos divides).trans_lt under
    by_contra! bad
    have first : (2 : ℕ)^d≤2^s := Nat.pow_le_pow_right (by decide) bad
    have last : (2 : ℕ)^s≤3^s := Nat.pow_le_pow_left (by decide) _
    exact (not_lt_of_ge (first.trans last)) small
  rw [←cross,pow_add]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨_,rfl⟩ := oddBlock_iff.mp hz
    exact ⟨z,by ring⟩
  · intro divisible
    have h : 3^s ∣ n := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^r) divisible
    obtain ⟨z,hz⟩ := h
    exact ⟨z,oddBlock_iff.mpr ⟨(physical ⟨z,hz⟩).le,hz⟩⟩

/-- A fractional first crossing cannot reach integer phase by odds alone. -/
theorem needs_another_half {G r d n : ℕ} (depth : 0<d) (gain_lt : G<3^r) (pos : 0<n)
    (cross : 3^r*n=G*2^d+1) : ¬∃ z, OddBlock d d n z := by
  rintro ⟨z,hz⟩
  obtain ⟨_,eq⟩ := oddBlock_iff.mp hz
  have z_pos : 0<z := by
    by_contra! h
    have : z=0 := by omega
    rw [this,Nat.mul_zero] at eq
    omega
  have a : (2:ℕ)^d≤3^d := Nat.pow_le_pow_left (by decide) _
  have b : (3:ℕ)^d≤3^d*z := by simpa using Nat.mul_le_mul_left (3^d) z_pos
  exact (not_lt_of_ge ((a.trans b).trans_eq eq.symm)) (first_numerator_lt depth gain_lt cross)

private theorem four_mod_three (a : ℕ) : (4:ℕ)^a%3=1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ,Nat.mul_mod,ih]

/-- For the two first-crossing shapes with gain one, this is the exact legal
clock congruence for an arbitrarily long first above-one odd block. -/
theorem unit_gain_iff {m d : ℕ} (depth : 0<m) :
    3^m ∣ 2^d+1 ↔ Odd d ∧ 3^(m-1) ∣ d := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have on_odd (odd : Odd d) : 3^m ∣ 2^d+1 ↔ 3^(m-1) ∣ d := by
    have mult : multiplicity (3:ℕ) (2^d+1) = 1+multiplicity (3:ℕ) d := by
      simpa using Nat.multiplicity_pow_add_pow (p:=3) (x:=2) (y:=1)
        (by decide : Odd 3) (by decide) (by decide) odd
    obtain ⟨a,h⟩ := odd
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) (by positivity : 2^d+1≠0),mult,
      Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega : d≠0)]
    omega
  constructor
  · intro divisible
    have base : 3 ∣ 2^d+1 := (pow_dvd_pow 3 (by omega : 1≤m)).trans divisible
    have mod_zero := Nat.mod_eq_zero_of_dvd base
    have odd : Odd d := by
      by_contra notOdd
      have eq : d=2*(d/2) := by
        by_contra neq
        exact notOdd ⟨d/2, by omega⟩
      rw [eq,pow_mul,show (2:ℕ)^2=4 by decide,Nat.add_mod,four_mod_three] at mod_zero
      norm_num at mod_zero
    exact ⟨odd,(on_odd odd).mp divisible⟩
  · rintro ⟨odd,divides⟩
    exact (on_odd odd).mpr divides

theorem unit_gain_first {m : ℕ} (depth : 0<m) :
    (3^m ∣ 2^(3^(m-1))+1) ∧ ∀ d, 3^m ∣ 2^d+1 → 3^(m-1)≤d := by
  refine ⟨(unit_gain_iff depth).mpr ⟨(by decide : Odd (3:ℕ)).pow,dvd_rfl⟩,?_⟩
  intro d legal
  obtain ⟨odd,divides⟩ := (unit_gain_iff depth).mp legal
  obtain ⟨a,h⟩ := odd
  exact Nat.le_of_dvd (by omega) divides

#print axioms first_crossing_identity
#print axioms oddBlock_iff
#print axioms first_numerator_lt
#print axioms prolongation_iff
#print axioms needs_another_half
#print axioms unit_gain_iff
#print axioms unit_gain_first
end CollatzConjecture.OneFamilyCashFirstCrossing
