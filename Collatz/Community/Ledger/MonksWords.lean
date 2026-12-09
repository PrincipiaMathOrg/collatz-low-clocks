import Collatz.Ledger.MixedResiduesMore

/-! Integer branch words for the complete arithmetic-progression sufficiency proof.
A false letter is an inverse even branch, and a true letter an inverse odd branch.
All admissibility claims are proved from exact natural-number equations. -/

namespace CollatzConjecture.Monks

open Function

def oddCount : List Bool → ℕ
  | [] => 0
  | false :: w => oddCount w
  | true :: w => oddCount w + 1

def correction : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * correction w
  | true :: w => 2 * correction w + 3 ^ oddCount w

def Path : List Bool → ℕ → ℕ → Prop
  | [], a, x => a = x
  | false :: w, a, x => Even a ∧ Path w (a / 2) x
  | true :: w, a, x => ¬Even a ∧ Path w ((3 * a + 1) / 2) x

def wordPow (w : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => w ++ wordPow w k

@[simp] theorem oddCount_append (u v : List Bool) :
    oddCount (u ++ v) = oddCount u + oddCount v := by
  induction u with
  | nil => simp [oddCount]
  | cons b u ih => cases b <;> simp only [List.cons_append, oddCount, ih]; omega

@[simp] theorem oddCount_wordPow (w : List Bool) (k : ℕ) :
    oddCount (wordPow w k) = k * oddCount w := by
  induction k with
  | zero => simp [wordPow, oddCount]
  | succ k ih => simp [wordPow, ih, Nat.add_mul]; omega

theorem wordPow_add (w : List Bool) (a b : ℕ) :
    wordPow w (a + b) = wordPow w a ++ wordPow w b := by
  induction a with
  | zero => simp [wordPow]
  | succ a ih => simpa [wordPow, Nat.succ_add, List.append_assoc] using congrArg (w ++ ·) ih

theorem correction_append (u v : List Bool) :
    correction (u ++ v) =
      2 ^ u.length * correction v + 3 ^ oddCount v * correction u := by
  induction u with
  | nil => simp [correction]
  | cons b u ih =>
      cases b <;> simp [correction, ih, pow_add, pow_succ] <;> ring

theorem correction_zero_of_no_odd (w : List Bool) (h : oddCount w = 0) :
    correction w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      cases b with
      | false => simp only [oddCount] at h; simp [correction, ih h]
      | true => simp [oddCount] at h

theorem correction_not_dvd_three (w : List Bool) (h : 0 < oddCount w) :
    ¬3 ∣ correction w := by
  induction w with
  | nil => simp [oddCount] at h
  | cons b w ih =>
      cases b with
      | false =>
          have hc := ih h
          change ¬3 ∣ 2 * correction w
          exact fun hd => hc ((show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left hd)
      | true =>
          by_cases hz : oddCount w = 0
          · simp [correction, correction_zero_of_no_odd w hz, hz]
          · have hp : 0 < oddCount w := by omega
            have hc := ih hp
            intro hd
            have hp3 : 3 ∣ 3 ^ oddCount w := dvd_pow_self 3 (Nat.ne_of_gt hp)
            have hd2 : 3 ∣ 2 * correction w := (Nat.dvd_add_iff_left hp3).mpr hd
            exact hc ((show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left hd2)

theorem shortcut_pos {a : ℕ} (ha : 0 < a) : 0 < shortcutStep a := by
  by_cases he : Even a
  · rw [shortcutStep, ite_eq_left he]
    rw [Nat.even_iff] at he
    omega
  · rw [shortcutStep, ite_eq_right he]
    omega

theorem shortcut_iterate_pos {a : ℕ} (ha : 0 < a) (j : ℕ) :
    0 < shortcutStep^[j] a := by
  induction j with
  | zero => exact ha
  | succ j ih => rw [iterate_succ_apply']; exact shortcut_pos ih

theorem Path.iterate {w : List Bool} {a x : ℕ} (h : Path w a x) :
    shortcutStep^[w.length] a = x := by
  induction w generalizing a with
  | nil => simpa [Path] using h
  | cons b w ih =>
      cases b with
      | false =>
          obtain ⟨he, ht⟩ := h
          rw [List.length_cons, iterate_succ_apply, shortcutStep, ite_eq_left he]
          exact ih ht
      | true =>
          obtain ⟨he, ht⟩ := h
          rw [List.length_cons, iterate_succ_apply, shortcutStep, ite_eq_right he]
          exact ih ht

theorem Path.target_pos {w : List Bool} {a x : ℕ}
    (h : Path w a x) (ha : 0 < a) : 0 < x := by
  rw [← h.iterate]
  exact shortcut_iterate_pos ha _

theorem path_append_iff (u v : List Bool) (a x : ℕ) :
    Path (u ++ v) a x ↔ ∃ y, Path u a y ∧ Path v y x := by
  induction u generalizing a with
  | nil => simp [Path]
  | cons b u ih =>
      cases b <;> simp only [List.cons_append, Path, ih]
      all_goals
        constructor
        · rintro ⟨he, y, hu, hv⟩
          exact ⟨y, ⟨he, hu⟩, hv⟩
        · rintro ⟨y, ⟨he, hu⟩, hv⟩
          exact ⟨he, y, hu, hv⟩

theorem Path.equation {w : List Bool} {a x : ℕ} (h : Path w a x) :
    3 ^ oddCount w * a + correction w = 2 ^ w.length * x := by
  induction w generalizing a with
  | nil => simpa [oddCount, correction, Path] using h
  | cons b w ih =>
      cases b with
      | false =>
          obtain ⟨he, ht⟩ := h
          have ht' := ih ht
          have ha : a = 2 * (a / 2) := by rw [Nat.even_iff] at he; omega
          simp only [oddCount, correction, List.length_cons, pow_succ]
          rw [ha]
          nlinarith only [ht']
      | true =>
          obtain ⟨he, ht⟩ := h
          have ht' := ih ht
          have ha : 2 * ((3 * a + 1) / 2) = 3 * a + 1 := by
            rw [Nat.even_iff] at he
            omega
          have hs := congrArg (fun z : ℕ => 3 ^ oddCount w * z) ha
          simp only [oddCount, correction, List.length_cons, pow_succ]
          nlinarith only [ht', hs]

/-- A positive integral solution of the affine word equation is an actual path. -/
theorem path_of_equation (w : List Bool) (a x : ℕ) (ha : 0 < a)
    (h : 3 ^ oddCount w * a + correction w = 2 ^ w.length * x) :
    Path w a x := by
  induction w generalizing a with
  | nil => simpa [Path, oddCount, correction] using h
  | cons b w ih =>
      cases b with
      | false =>
          change 3 ^ oddCount w * a + 2 * correction w = 2 ^ (w.length + 1) * x at h
          have he : Even a := by
            apply ZMod.natCast_eq_zero_iff_even.mp
            have hm := congrArg (fun z : ℕ => (z : ZMod 2)) h
            push_cast at hm
            simpa only [show (3 : ZMod 2) = 1 by decide,
              show (2 : ZMod 2) = 0 by decide, one_pow, pow_succ,
              zero_mul, mul_zero, one_mul, add_zero] using hm
          have hr : a = 2 * (a / 2) := by rw [Nat.even_iff] at he; omega
          have hm : 0 < a / 2 := by rw [Nat.even_iff] at he; omega
          have ht : 3 ^ oddCount w * (a / 2) + correction w = 2 ^ w.length * x := by
            rw [hr, pow_succ] at h
            nlinarith only [h]
          exact ⟨he, ih _ hm ht⟩
      | true =>
          change 3 ^ (oddCount w + 1) * a +
            (2 * correction w + 3 ^ oddCount w) = 2 ^ (w.length + 1) * x at h
          have he : ¬Even a := by
            have hm := congrArg (fun z : ℕ => (z : ZMod 2)) h
            push_cast at hm
            simp only [show (3 : ZMod 2) = 1 by decide,
              show (2 : ZMod 2) = 0 by decide, one_pow, pow_succ,
              zero_mul, mul_zero, one_mul, zero_add] at hm
            intro he
            rw [he.natCast_zmod_two] at hm
            norm_num at hm
          have hr : 2 * ((3 * a + 1) / 2) = 3 * a + 1 := by
            rw [Nat.even_iff] at he
            omega
          have hm : 0 < (3 * a + 1) / 2 := by omega
          have hs := congrArg (fun z : ℕ => 3 ^ oddCount w * z) hr
          have ht : 3 ^ oddCount w * ((3 * a + 1) / 2) + correction w =
              2 ^ w.length * x := by
            rw [pow_succ, pow_succ] at h
            nlinarith only [h, hs]
          exact ⟨he, ih _ hm ht⟩

theorem Path.target_unit_three {w : List Bool} {a x : ℕ}
    (h : Path w a x) (hw : 0 < oddCount w) : ¬3 ∣ x := by
  intro hx
  have he := h.equation
  have hp : 3 ∣ 3 ^ oddCount w * a :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.ne_of_gt hw)) a
  have hr : 3 ∣ 2 ^ w.length * x := dvd_mul_of_dvd_right hx _
  have hc : 3 ∣ correction w :=
    (Nat.dvd_add_iff_right hp).mpr (he.symm ▸ hr)
  exact correction_not_dvd_three w hw hc

end CollatzConjecture.Monks
