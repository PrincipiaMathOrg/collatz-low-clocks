import Collatz.Ledger.MinimumScorePhaseArithmetic
import Collatz.Ledger.ProtectedShortcutClocks

/-! # Terminating targets with arbitrarily long all-odd incoming prefixes -/

namespace CollatzConjecture

open Function

/-- Cubing raises the indicated ternary divisibility by one. -/
theorem three_pow_succ_dvd_two_pow_three_pow_add_one (m : ℕ) :
    (3 : ℕ)^(m+1) ∣ (2 : ℕ)^(3^m)+1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    let a := (2 : ℕ)^(3^m)
    obtain ⟨c, hc⟩ := ih
    change a+1 = 3^(m+1)*c at hc
    have h3 : (3 : ℕ) ∣ a+1 := ⟨3^m*c, by rw [hc, pow_succ]; ring⟩
    obtain ⟨d, hd⟩ := h3
    cases d with
    | zero => simp at hd
    | succ x =>
      have ha : a = 3*x+2 := Nat.add_right_cancel (calc
        a+1 = 3*(x+1) := hd
        _ = (3*x+2)+1 := by ring)
      refine ⟨c*(3*x^2+3*x+1), ?_⟩
      rw [pow_succ (3 : ℕ) m, pow_mul, pow_succ (3 : ℕ) (m+1)]
      change a^3+1 = 3^(m+1)*3*(c*(3*x^2+3*x+1))
      calc
        a^3+1 = (a+1)*3*(3*x^2+3*x+1) := by rw [ha]; ring
        _ = _ := by rw [hc]; ring

private theorem allOdd_count_for_gain_witness {k n : ℕ} (h : AllOddShortcutPrefix k n) :
    shortcutOddCount k n = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hn : ¬Even n := h 0 (by omega)
    have htail : AllOddShortcutPrefix k (shortcutStep n) := by
      intro j hj
      rw [← iterate_succ_apply]
      exact h (j+1) (by omega)
    rw [shortcutOddCount, ite_eq_right hn, ih htail]

/-- A source above two that reaches one cannot occur on a periodic orbit. -/
theorem shortcut_no_return_of_hits_one_of_two_lt {b e : ℕ}
    (hb : 2 < b) (hterm : shortcutStep^[e] b = 1) (t : ℕ) (ht : 0 < t) :
    shortcutStep^[t] b ≠ b := by
  intro hret
  have hrepeated (k : ℕ) : shortcutStep^[k*t] b = b := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, iterate_add_apply, hret, ih]
  have hsmall (j : ℕ) : shortcutStep^[j] 1 = 1 ∨ shortcutStep^[j] 1 = 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply']
      rcases ih with h | h
      · right; rw [h]; decide
      · left; rw [h]; decide
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right e ht)
  have h := hrepeated e
  rw [hs, Nat.add_comm e s, iterate_add_apply, hterm] at h
  have htail := hsmall s
  omega

/-- A target explicitly reaching one can receive an all-odd incoming path of
any given length, hence have an arbitrarily large finite incoming gain. -/
theorem shortcut_explicit_terminating_target_with_allOdd_incoming (H : ℕ) :
    let e := 3^(H+1)+1
    let b := ((2 : ℕ)^e-1)/3
    2 < b ∧ Odd b ∧ ¬3 ∣ b ∧ shortcutStep^[e] b = 1 ∧
      (∀ t, 0 < t → shortcutStep^[t] b ≠ b) ∧
      ∃ u : ℕ, Odd u ∧ ¬3 ∣ u ∧ shortcutStep^[H] u = b ∧ shortcutOddCount H u = H := by
  dsimp only
  let e := 3^(H+1)+1
  obtain ⟨c, hc⟩ := three_pow_succ_dvd_two_pow_three_pow_add_one (H+1)
  have hcpos : 0 < c := by
    by_contra! h
    have heq : c = 0 := by omega
    simp [heq] at hc
  let A := (2 : ℕ)^(H+1)*3*c
  let B := (3 : ℕ)^(H+1)*2*c
  let u := A-1
  let b := B-1
  have hA : A = 6*((2 : ℕ)^H*c) := by dsimp [A]; rw [pow_succ]; ring
  have hB : B = 6*((3 : ℕ)^H*c) := by dsimp [B]; rw [pow_succ]; ring
  have hAp : 0 < (2 : ℕ)^H*c := by positivity
  have hBp : 0 < (3 : ℕ)^H*c := by positivity
  have huplus : u+1 = A := by dsimp only [u]; omega
  have hbplus : b+1 = B := by dsimp only [b]; omega
  have hb : 2 < b := by dsimp only [b]; omega
  have huo : Odd u := Nat.odd_iff.mpr (by omega)
  have hbo : Odd b := Nat.odd_iff.mpr (by omega)
  have huu : ¬3 ∣ u := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hbu : ¬3 ∣ b := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have heq : (2 : ℕ)^e+2 = 3*B := by
    dsimp only [e, B]
    rw [pow_succ (2 : ℕ), show (2 : ℕ)^3^(H+1)*2+2 = 2*((2 : ℕ)^3^(H+1)+1) by ring, hc]
    rw [pow_succ (3 : ℕ) (H+1)]
    ring
  have haffine : 3*b+1 = (2 : ℕ)^e := by omega
  have hform : b = ((2 : ℕ)^e-1)/3 := by omega
  have he : 0 < e := by dsimp only [e]; positivity
  have hterm : shortcutStep^[e] b = 1 :=
    (shortcut_odd_return_of_affine (z := 1) hbo he (by simpa using haffine)).1
  have hdiv : (2 : ℕ)^H ∣ u+1 := ⟨6*c, by rw [huplus, hA]; ring⟩
  have hall := allOddShortcutPrefix_of_dvd_add_one hdiv
  have hshift := shortcutIterate_add_one_of_allOdd hall
  have hcomp : (2 : ℕ)^H*(b+1) = 3^H*(u+1) := by
    rw [hbplus, huplus, hA, hB]; ring
  have hhit : shortcutStep^[H] u = b := Nat.add_right_cancel
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ)^H) (hshift.trans hcomp.symm))
  rw [← hform]
  exact ⟨hb, hbo, hbu, hterm, shortcut_no_return_of_hits_one_of_two_lt hb hterm,
    u, huo, huu, hhit, allOdd_count_for_gain_witness hall⟩

#print axioms three_pow_succ_dvd_two_pow_three_pow_add_one
#print axioms shortcut_explicit_terminating_target_with_allOdd_incoming
#print axioms shortcut_no_return_of_hits_one_of_two_lt

end CollatzConjecture
