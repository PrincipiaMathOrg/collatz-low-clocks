import Collatz.Community.Ledger.LiftedLateDescent

/-! Earliest possible strict descent of a whole mixed arithmetic
progression. The unbounded free parameter may preserve any chosen
number of ternary digits. This is an equivalence at the specified
time and a uniform lower bound at all earlier times. -/
namespace CollatzConjecture.EarliestTailClass
open Function Q5InversePrefix ProtectedRunReturnAlgebra PairedTerminalWindow LiftedLateDescent
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem no_odd_iff (c x : ℕ) : odds x c=0 ↔ 2^c ∣ x := by
  induction c generalizing x with
  | zero => simp [odds]
  | succ c ih =>
    rw [show c+1=1+c by omega,odds_add,iterate_one,pow_add,pow_one]
    have hx : odds x 1 = if Even x then 0 else 1 := by simp [odds]
    rw [hx]
    by_cases he : Even x
    · have hstep := two_mul_step x
      rw [ite_eq_left he] at hstep
      rw [ite_eq_left he,zero_add,ih]
      constructor
      · rintro ⟨b,hb⟩
        refine ⟨b,?_⟩
        rw [mul_assoc,←hb,hstep]
      · rintro ⟨b,hb⟩
        refine ⟨b,?_⟩
        rw [mul_assoc] at hb
        omega
    · rw [ite_eq_right he]
      constructor
      · omega
      · intro hd
        exact (he (even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 _) hd))).elim

theorem one_residue (x A M : ℕ) (hm : 0 < M) (hc : Nat.Coprime M A) :
    ∃ s < M, ∀ t : ℕ, M ∣ x+A*t ↔ t ≡ s [MOD M] := by
  obtain ⟨s,hs,hw⟩ := shift_exists A M ((M-1)*x) hm hc
  have hz : x+A*s ≡ 0 [MOD M] := by
    apply (hw.add_left x).trans
    have he : x+(M-1)*x=M*x := by
      rw [add_comm,←Nat.succ_mul]
      exact congrArg (fun y : ℕ => y*x) (Nat.sub_add_cancel hm)
    rw [he]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M x)
  refine ⟨s,hs,fun t => ?_⟩
  rw [←Nat.modEq_zero_iff_dvd]
  constructor
  · intro ht
    exact Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel' x (ht.trans hz.symm))
  · intro ht
    exact ((ht.mul_left A).add_left x).trans hz

/-- Write H=h+(j+1) for the proposed first descent clock. The two
price inequalities put the prefix above the start until H−1 even
with no further odd steps, and force descent at H with none. -/
theorem first_possible (r h j d : ℕ) (hr : 2048 ≤ r)
    (hprefix : ∀ i ≤ h, 53*i ≤ 84*odds r i)
    (hl : 53*(h+j) ≤ 84*odds r h)
    (hu : 6145^(odds r h) < 2^(h+(j+1))*2048^(odds r h)) :
    ∃ s < 2^(j+1), ∀ t : ℕ,
      let n := r+2^h*(3^d*t)
      (∀ i < h+(j+1), n ≤ shortcutStep^[i] n) ∧
      (shortcutStep^[h+(j+1)] n < n ↔ t ≡ s [MOD 2^(j+1)]) ∧
      (t ≡ s [MOD 2^(j+1)] → MeetsSmaller n) := by
  have hc : Nat.Coprime (2^(j+1)) (3^(odds r h+d)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨s,hs,hmod⟩ := one_residue (shortcutStep^[h] r) _ _ (by positivity) hc
  refine ⟨s,hs,fun t => ?_⟩
  let n := r+2^h*(3^d*t)
  have hn : 2048 ≤ n := by dsimp [n]; omega
  have he : odds n h=odds r h := odds_periodic r h (3^d*t) h le_rfl
  have hcost : ∀ i ≤ h+j, 53*i ≤ 84*odds n i := by
    intro i hi
    by_cases hil : i ≤ h
    · rw [show odds n i=odds r i from odds_periodic r h (3^d*t) i hil]
      exact hprefix i hil
    · rw [show i=h+(i-h) by omega,odds_add,he]
      omega
  have hzero : odds (shortcutStep^[h] n) (j+1)=0 ↔ t ≡ s [MOD 2^(j+1)] := by
    rw [no_odd_iff,←hmod t]
    dsimp [n]
    rw [shortcutIterate_add_pow,slope_count,pow_add 3 (odds r h) d,mul_assoc (3^(odds r h))]
  have hwin : t ≡ s [MOD 2^(j+1)] → MeetsSmaller n ∧ shortcutStep^[h+(j+1)] n < n := by
    intro ht
    have hh : 6145^(odds n (h+(j+1))) < 2^(h+(j+1))*2048^(odds n (h+(j+1))) := by
      rw [odds_add,he,hzero.mpr ht,add_zero]
      exact hu
    obtain ⟨hmer,_,i,hi,hgt,hdrop⟩ := drop_interval n 0 (h+j) (h+(j+1)) hn
      (by omega) hcost hh
    have hi' : i=h+(j+1) := by omega
    rw [hi'] at hdrop
    simpa only [mul_zero,add_zero] using And.intro hmer hdrop
  refine ⟨fun i hi => early n i (hcost i (by omega)),⟨?_,fun ht => (hwin ht).2⟩,
    fun ht => (hwin ht).1⟩
  intro hsmall
  apply hzero.mp
  by_contra hne
  have hp : 53*(h+(j+1)) ≤ 84*odds n (h+(j+1)) := by
    rw [odds_add,he]
    omega
  exact (Nat.not_lt_of_ge (early n _ hp)) hsmall

#print axioms first_possible
end CollatzConjecture.EarliestTailClass
