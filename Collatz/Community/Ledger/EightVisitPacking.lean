import Collatz.Community.Ledger.ReciprocalGainTransfer

/-!
For a segment of the shortcut orbit above an arbitrary floor, split the
departure times into blocks of eight. The two adjacent fractions 3/2
and 5/3 separate the values in each block in *size* order.
-/
namespace CollatzConjecture.EightVisitPacking
open Function Finset ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

private theorem ratio {a b t : ℕ} (ht : 0<t) (hle : a≤b) :
    b*a^t ≤ a*b^t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [pow_succ,pow_succ]
  calc
    _ = a*b*a^i := by ring
    _ ≤ a*b*b^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle i)
    _ = _ := by ring

/-- Algebraic separation in both directions, uniform in the odd count. -/
theorem adjacent {d : ℕ} (hd : 0<d) (hu : d<8) (k : ℕ) :
    9*2^d ≤ 8*3^k ∨ 32*3^k ≤ 27*2^d := by
  by_cases hi : 3*d < 5*k
  · left
    let u := 5*k-3*d
    let v := 3*k-2*d
    have e : 3*u=d+5*v := by unfold u v; omega
    have f : 2*u=k+3*v := by unfold u v; omega
    have ha := ratio (a:=2^3) (b:=3^2) (t:=u) (by unfold u; omega) (by norm_num)
    rw [←pow_mul,←pow_mul,e,f,pow_add,pow_add] at ha
    have hb : (3:ℕ)^(3*v) ≤ 2^(5*v) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) _
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(5*v))
    rw [mul_assoc,mul_assoc 8]
    exact ha.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))
  · right
    let u := 3*d-5*k
    let v := 2*d-3*k
    have e : 5*v=d+3*u := by unfold u v; omega
    have f : 3*v=k+2*u := by unfold u v; omega
    have ha := ratio (a:=3^3) (b:=2^5) (t:=v) (by unfold v; omega) (by norm_num)
    rw [←pow_mul,←pow_mul,e,f,pow_add,pow_add] at ha
    have hb : (2:ℕ)^(3*u) ≤ 3^(2*u) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) _
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^(2*u))
    rw [mul_assoc,mul_assoc 27]
    exact ha.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))

theorem apart {x d : ℕ} (hx : 4096 ≤ x) (hd : 0 < d) (hu : d < 8) :
    100*x ≤ 89*shortcutStep^[d] x ∨ 100*shortcutStep^[d] x ≤ 89*x := by
  have ht := adjacent hd hu (shortcutOddCount d x)
  rw [← shortcutSlope_eq_three_pow] at ht
  rcases ht with ht|ht
  · left
    have hb := shortcutSlope_mul_le_shortcutIterate d x
    have he : 9*2^d*x ≤ 8*(2^d*shortcutStep^[d] x) := by
      apply (Nat.mul_le_mul_right x ht).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hb
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^d)
    rw [mul_assoc 9] at he
    rw [mul_left_comm,mul_left_comm _ 89]
    omega
  · right
    have h0 : 0 < (2:ℕ)^d := by positivity
    have hb : (2:ℕ)^d ≤ 128 := Nat.pow_le_pow_right (by norm_num : 0<2) (show d≤7 by omega)
    have hq : 2^d*(x/2^d) ≤ x := Nat.mul_div_le _ _
    have hh := (shortcutIterate_lt_slope_mul_iff d x (x/2^d+1)).mpr (by
      rw [mul_add,mul_one]
      have := Nat.mod_lt x h0
      have := Nat.mod_add_div x (2^d)
      omega)
    have hm : 32*shortcutStep^[d] x < 27*(x+128) := by
      apply (Nat.mul_lt_mul_of_pos_left hh (by norm_num : 0 < 32)).trans_le
      rw [←mul_assoc]
      apply (Nat.mul_le_mul_right _ ht).trans
      rw [mul_assoc,mul_add (2^d),mul_one]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

def r : ℝ := 89/100

/-- Pack the reciprocals in decreasing order without fixing their time order. -/
theorem pack (f : ℕ → ℝ) (S : Finset ℕ) {M : ℝ}
    (hb : ∀ i ∈ S, f i ≤ M)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i ≤ r*f j ∨ f j ≤ r*f i) :
    (∑ i ∈ S, f i) ≤ M * ∑ j ∈ range S.card, r^j := by
  have hr : 0 ≤ r := by norm_num [r]
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hm⟩ := exists_max_image S f h
    have hh : ∀ j ∈ S.erase i, f j ≤ r*M := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      rcases hp j hj i hi hne with ht|ht
      · exact ht.trans (mul_le_mul_of_nonneg_left (hb i hi) hr)
      · exact (hm j hj).trans (ht.trans (mul_le_mul_of_nonneg_left (hb j hj) hr))
    have hs := ih (S.erase i) (erase_ssubset hi) hh
      (fun j hj k hk => hp j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    rw [← add_sum_erase _ _ hi, ← card_erase_add_one hi,sum_range_succ']
    simp_rw [pow_succ',pow_zero,← Finset.mul_sum]
    linarith only [hs,hb i hi]

theorem pair {x i j : ℕ} (hx : 4096 ≤ shortcutStep^[i] x)
    (hi : i<j) (hj : j < i+8) :
    100*shortcutStep^[i] x ≤ 89*shortcutStep^[j] x ∨
    100*shortcutStep^[j] x ≤ 89*shortcutStep^[i] x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have h := apart hx (show 0 < d by omega) (by omega)
  rwa [← iterate_add_apply,Nat.add_comm d i] at h

theorem eight {x N : ℕ} (hn : 4096 ≤ N)
    (hf : ∀ i < 8, N ≤ shortcutStep^[i] x) :
    mass x 8 ≤ (552/100)/(N:ℝ) := by
  let f := fun i => 1/(shortcutStep^[i] x : ℝ)
  have hnp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hm (i : ℕ) (hi : i ∈ range 8) : (N:ℝ) ≤ shortcutStep^[i] x := by
    exact_mod_cast hf i (mem_range.mp hi)
  have hr (i : ℕ) (hi : i ∈ range 8) (j : ℕ) (hj : j ∈ range 8)
      (he : 100*shortcutStep^[i] x ≤ 89*shortcutStep^[j] x) :
      f j ≤ r*f i := by
    have h1 := hnp.trans_le (hm i hi)
    have h2 := hnp.trans_le (hm j hj)
    unfold f r
    field_simp
    rw [mul_comm 89] at he
    exact_mod_cast he
  have ht : ∀ i ∈ range 8, ∀ j ∈ range 8, i ≠ j → f i ≤ r*f j ∨ f j ≤ r*f i := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_or_gt_of_ne he with h|h
    · exact (pair (hn.trans (hf i hi')) h (by omega)).symm.imp
        (hr j hj i hi) (hr i hi j hj)
    · exact (pair (hn.trans (hf j hj')) h (by omega)).imp
        (hr j hj i hi) (hr i hi j hj)
  have hb := pack f (range 8)
    (fun i hi => one_div_le_one_div_of_le hnp (hm i hi)) ht
  rw [card_range] at hb
  apply hb.trans
  rw [one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hnp.le
  norm_num [Finset.sum_range_succ,r]

theorem chunk (x h : ℕ) :
    mass x (h+8) = mass x h + mass (shortcutStep^[h] x) 8 := by
  simp only [mass,sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← iterate_add_apply,add_comm i h]

/-- Only the input values have to clear the floor. There is no requirement
on the final value and no nonrepetition assumption. -/
theorem total {x N h : ℕ} (hn : 4096 ≤ N) (hf : ∀ i < h, N ≤ shortcutStep^[i] x) :
    mass x h ≤ ((69/100)*(h:ℝ)+3)/N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    rcases lt_or_ge h 8 with hl|hl
    · have hh : (h:ℝ) ≤ 7 := by exact_mod_cast (show h≤7 by omega)
      calc
        _ ≤ ∑ _i ∈ range h, 1/(N:ℝ) :=
          sum_le_sum (fun i hi => one_div_le_one_div_of_le hp
            (by exact_mod_cast hf i (mem_range.mp hi)))
        _ = (h:ℝ)/N := by simp [div_eq_mul_inv]
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hp.le
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hl
      have he := ih m (by omega) (fun i hi => hf i (by omega))
      have hw : ∀ i < 8, N ≤ shortcutStep^[i] (shortcutStep^[m] x) := by
        intro i hi
        rw [← iterate_add_apply]
        exact hf _ (by omega)
      rw [chunk]
      apply (add_le_add he (eight hn hw)).trans
      rw [← add_div]
      push_cast
      exact le_of_eq (by ring)

#print axioms adjacent
#print axioms apart
#print axioms eight
#print axioms total
end
end CollatzConjecture.EightVisitPacking
