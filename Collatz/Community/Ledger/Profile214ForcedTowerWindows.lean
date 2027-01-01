import Collatz.Community.Ledger.Profile214GapThreeTower
import Mathlib.RingTheory.Multiplicity

/-! The two initial ordinary tower climbs never meet. Both clock windows
are determined by the physical parent, including its preclimb steps. -/
namespace CollatzConjecture.Profile214ForcedTowerWindows

open Function
open Profile214GapThreeTower (parent parent_four)
open TowerJumpIsCollatz (ss_even ss_odd)
open AdjacentMergeRow18717 (odd_run)

private abbrev upper (k : ℕ) : ℕ := 9*parent k-1

private theorem upper_steps (k : ℕ) :
    shortcutStep (upper k)=134+1944*k ∧ shortcutStep^[2] (upper k)=67+972*k ∧
      shortcutStep^[3] (upper k)=101+1458*k ∧ shortcutStep^[4] (upper k)=152+2187*k := by
  have first : shortcutStep (upper k)=134+1944*k := by
    dsimp [upper,parent]
    rw [ss_odd _ (by omega)]
    omega
  have second : shortcutStep^[2] (upper k)=67+972*k := by
    rw [iterate_succ_apply', iterate_one, first, ss_even _ (by omega)]
    omega
  have third : shortcutStep^[3] (upper k)=101+1458*k := by
    rw [iterate_succ_apply', second, ss_odd _ (by omega)]
    omega
  have fourth : shortcutStep^[4] (upper k)=152+2187*k := by
    rw [iterate_succ_apply', third, ss_odd _ (by omega)]
    omega
  exact ⟨first,second,third,fourth⟩

private theorem early_upper (k : ℕ) {j : ℕ} (hj : j < 4) :
    972*k+67 ≤ shortcutStep^[j] (upper k) ∧ ¬81 ∣ shortcutStep^[j] (upper k)+1 := by
  obtain ⟨one,two,three,_⟩ := upper_steps k
  interval_cases j
  · change 972*k+67 ≤ upper k ∧ ¬81 ∣ upper k+1
    dsimp [upper,parent]
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  · rw [iterate_one,one,Nat.dvd_iff_mod_eq_zero]
    omega
  · rw [two,Nat.dvd_iff_mod_eq_zero]
    omega
  · rw [three,Nat.dvd_iff_mod_eq_zero]
    omega

private theorem early_lower (k : ℕ) {i : ℕ} (hi : i < 4) :
    shortcutStep^[i] (parent k) ≤ parent k := by
  have one : shortcutStep (parent k)=5+72*k := by
    dsimp [parent]
    rw [ss_even _ (by omega)]
    omega
  have two : shortcutStep^[2] (parent k)=8+108*k := by
    rw [iterate_succ_apply',iterate_one,one,ss_odd _ (by omega)]
    omega
  have three : shortcutStep^[3] (parent k)=4+54*k := by
    rw [iterate_succ_apply',two,ss_even _ (by omega)]
    omega
  interval_cases i
  · exact le_rfl
  · rw [iterate_one,one]; dsimp [parent]; omega
  · rw [two]; dsimp [parent]; omega
  · rw [three]; dsimp [parent]; omega

private theorem climb {x a w e s z : ℕ} (initial : shortcutStep^[4] x+1=3^s*z)
    (phase : z=2^a*w) (inside : e ≤ a) :
    shortcutStep^[4+e] x+1 = 3^(e+s)*(2^(a-e)*w) ∧
      2^e*(shortcutStep^[4+e] x+1) = 3^(e+s)*z := by
  have w_pos : 0 < w := by
    by_contra! zero
    have zero' : w=0 := by omega
    simp [phase,zero'] at initial
  have tail_pos : 0 < 2^(a-e)*(3^s*w) := by positivity
  have start : shortcutStep^[4] x = 2^e*(2^(a-e)*(3^s*w))-1 := by
    have shift : 2^e*(2^(a-e)*(3^s*w)) = 3^s*z := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le inside,phase]
      ring
    rw [shift, ← initial]
    omega
  have value : shortcutStep^[4+e] x+1 = 3^(e+s)*(2^(a-e)*w) := by
    rw [Nat.add_comm 4 e,iterate_add_apply,start,odd_run _ _ tail_pos]
    have pos : 0 < 3^e*(2^(a-e)*(3^s*w)) := by positivity
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 3^e*(2^(a-e)*(3^s*w))),pow_add]
    ring
  refine ⟨value, ?_⟩
  rw [value,phase]
  calc
    2^e*(3^(e+s)*(2^(a-e)*w)) = 3^(e+s)*((2^e*2^(a-e))*w) := by ring
    _ = 3^(e+s)*(2^a*w) := by rw [←pow_add,Nat.add_sub_of_le inside]

private theorem unit_factor {a w z : ℕ} (phase : z=2^a*w) (unit : ¬3 ∣ z) :
    ∀ n, ¬3 ∣ 2^n*w := by
  intro n hit
  have cp : Nat.Coprime 3 (2^n) := (by decide : Nat.Coprime 3 2).pow_right n
  have div : 3 ∣ w := cp.dvd_of_dvd_mul_right (by rwa [mul_comm])
  exact unit (by rw [phase]; exact dvd_mul_of_dvd_right div _)

private theorem powers_eq_of_three_units {a b x y : ℕ}
    (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) (eq : 3^a*x=3^b*y) : a=b := by
  rcases lt_trichotomy a b with h | h | h
  · have div : 3^(a+1) ∣ 3^b*y :=
      (Nat.pow_dvd_pow 3 (by omega : a+1 ≤ b)).trans (dvd_mul_right _ _)
    rw [←eq,pow_succ] at div
    exact False.elim (hx (Nat.dvd_of_mul_dvd_mul_left (by positivity) div))
  · exact h
  · have div : 3^(b+1) ∣ 3^a*x :=
      (Nat.pow_dvd_pow 3 (by omega : b+1 ≤ a)).trans (dvd_mul_right _ _)
    rw [eq,pow_succ] at div
    exact False.elim (hy (Nat.dvd_of_mul_dvd_mul_left (by positivity) div))

/-- The preclimb prefixes and the two complete forced odd runs are disjoint. -/
theorem no_meet_of_two_pow_dvd {k a b i j : ℕ} (lo : 2^a ∣ 9*k+1)
    (hi : 2^b ∣ 243*k+17) (i_bound : i ≤ 4+a) (j_bound : j ≤ 4+b) :
    shortcutStep^[i] (parent k) ≠ shortcutStep^[j] (9*parent k-1) := by
  intro same
  change shortcutStep^[i] (parent k) = shortcutStep^[j] (upper k) at same
  obtain ⟨w,shapeL⟩ := lo
  obtain ⟨z,shapeU⟩ := hi
  have low4 : shortcutStep^[4] (parent k)+1=3^1*(9*k+1) := by rw [parent_four]; omega
  have up4 : shortcutStep^[4] (upper k)+1=3^2*(243*k+17) := by rw [(upper_steps k).2.2.2]; omega
  by_cases ilow : i < 4
  · have left := early_lower k ilow
    by_cases jlow : j < 4
    · have right := (early_upper k jlow).1
      rw [same] at left
      dsimp [parent] at left
      omega
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ j)
      have ⟨_,scale⟩ := climb up4 shapeU (by omega : e ≤ b)
      have larger := Nat.mul_le_mul_right (3^2*(243*k+17))
        (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) e)
      rw [show 3^e*(3^2*(243*k+17))=3^(e+2)*(243*k+17) by rw [pow_add,mul_assoc], ←scale] at larger
      have right := Nat.le_of_mul_le_mul_left larger (by positivity)
      rw [same] at left
      dsimp [parent] at left
      omega
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ i)
  have ⟨loEq,loScale⟩ := climb low4 shapeL (by omega : e ≤ a)
  by_cases jlow : j < 4
  · obtain ⟨right,not81⟩ := early_upper k jlow
    have eSmall : e ≤ 2 := by
      by_contra! many
      apply not81
      rw [←same,loEq]
      exact (Nat.pow_dvd_pow 3 (by omega : 4 ≤ e+1)).trans (dvd_mul_right _ _)
    have upperBound := (Nat.le_mul_of_pos_left (shortcutStep^[4+e] (parent k)+1)
      (show 0 < 2^e by positivity)).trans_eq loScale
    have bound : 3^(e+1)*(9*k+1) ≤ 27*(9*k+1) := Nat.mul_le_mul_right (9*k+1)
      (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : e+1 ≤ 3))
    have bounded := upperBound.trans bound
    rw [same] at bounded
    omega
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ j)
  have ⟨upEq,upScale⟩ := climb up4 shapeU (by omega : f ≤ b)
  have unitL : ¬3 ∣ 9*k+1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have unitU : ¬3 ∣ 243*k+17 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have eF : e=f+1 := by
    have powers := powers_eq_of_three_units (unit_factor shapeL unitL (a-e))
      (unit_factor shapeU unitU (b-f)) (loEq.symm.trans ((congrArg (·+1) same).trans upEq))
    omega
  subst e
  have equal : 3^(f+2)*(9*k+1) = 3^(f+2)*(2*(243*k+17)) := calc
    _ = 2^(f+1)*(shortcutStep^[4+(f+1)] (parent k)+1) := loScale.symm
    _ = 2*(2^f*(shortcutStep^[4+f] (upper k)+1)) := by rw [same,pow_succ]; ring
    _ = _ := by rw [upScale]; ring
  have remainder := mul_left_cancel₀ (show (3:ℕ)^(f+2) ≠ 0 by positivity) equal
  omega

/-- The exact two valuation-dependent initial windows have no common point. -/
theorem no_meet_in_first_towers (k i j : ℕ)
    (i_bound : i ≤ 4 + multiplicity (2:ℕ) (9*k+1))
    (j_bound : j ≤ 4 + multiplicity (2:ℕ) (243*k+17)) :
    shortcutStep^[i] (parent k) ≠ shortcutStep^[j] (9*parent k-1) :=
  no_meet_of_two_pow_dvd (pow_multiplicity_dvd 2 (9*k+1)) (pow_multiplicity_dvd 2 (243*k+17))
    i_bound j_bound

#print axioms no_meet_of_two_pow_dvd
#print axioms no_meet_in_first_towers

end CollatzConjecture.Profile214ForcedTowerWindows
