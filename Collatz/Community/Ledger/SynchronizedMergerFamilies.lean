import Collatz.Community.Ledger.SynchronizedMergerTree

/-! Bounded preparation into four successive expanding odd shortcuts. -/

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace CollatzConjecture.SynchronizedMerger

open Finset Function

private def phaseTable : List ℕ := [0, 82, 81, 0, 80, 59, 0, 12, 79, 0, 58, 123, 0, 74, 11, 0, 78, 49, 0, 88, 57, 0, 122, 17, 0, 36, 73, 0, 10, 45, 0, 62, 77, 0, 48, 151, 0, 148, 87, 0, 56, 29, 0, 114, 121, 0, 16, 21, 0, 104, 35, 0, 72, 145, 0, 100, 9, 0, 44, 95, 0, 84, 61, 0, 76, 51, 0, 38, 47, 0, 150, 31, 0, 106, 147, 0, 86, 53, 0, 108, 55, 0, 28, 135, 0, 26, 113, 0, 120, 133, 0, 4, 15, 0, 20, 65, 0, 24, 103, 0, 34, 111, 0, 68, 71, 0, 144, 127, 0, 118, 99, 0, 8, 131, 0, 156, 43, 0, 94, 141, 0, 2, 83, 0, 60, 13, 0, 124, 75, 0, 50, 89, 0, 18, 37, 0, 46, 63, 0, 152, 149, 0, 30, 115, 0, 22, 105, 0, 146, 101, 0, 96, 85, 0, 52, 39, 0, 32, 107, 0, 54, 109, 0, 136, 27, 0, 134, 5, 0, 66, 25, 0, 112, 69, 0, 128, 119, 0, 132, 157, 0, 142, 3, 0, 14, 125, 0, 90, 19, 0, 64, 153, 0, 116, 23, 0, 102, 97, 0, 40, 33, 0, 110, 137, 0, 6, 67, 0, 70, 129, 0, 158, 143, 0, 126, 91, 0, 154, 117, 0, 98, 41, 0, 138, 7, 0, 130, 159, 0, 92, 155, 0, 42, 139, 0, 160, 93, 0, 140, 161, 0, 162, 1]

def phase (x : ℕ) : ℕ := phaseTable.getD (x % 243) 0

private theorem phase_certificate : ∀ r : Fin 243, r.val % 3 ≠ 0 →
    1 ≤ phase r.val ∧ phase r.val ≤ 162 ∧
      (2 ^ phase r.val * r.val) % 243 = 241 := by
  decide

theorem phase_spec {x : ℕ} (hu : x % 3 ≠ 0) :
    1 ≤ phase x ∧ phase x ≤ 162 ∧ (2 ^ phase x * x) % 243 = 241 := by
  have hr : (x % 243) % 3 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243)] using hu
  have h := phase_certificate ⟨x % 243, Nat.mod_lt _ (by decide)⟩ hr
  have hp : phase (x % 243) = phase x := by simp [phase]
  simp only [hp] at h
  refine ⟨h.1, h.2.1, ?_⟩
  simpa only [Nat.mul_mod, Nat.mod_mod] using h.2.2

def prepared (x : ℕ) : ℕ :=
  32 * ((2 ^ phase x * x) / 486) + 31

theorem double_iterate (j x : ℕ) :
    shortcutStep^[j] (2 ^ j * x) = x ∧ shortcutOddCount j (2 ^ j * x) = 0 := by
  induction j with
  | zero => simp [shortcutOddCount]
  | succ j ih =>
    have hp : 2 ^ (j + 1) * x = 2 * (2 ^ j * x) := by ring
    have he : Even (2 ^ (j + 1) * x) := by
      rw [hp, Nat.even_iff]
      omega
    have ht : shortcutStep (2 ^ (j + 1) * x) = 2 ^ j * x := by
      rw [shortcutStep, ite_eq_left he, hp]
      omega
    rw [iterate_succ_apply, shortcutOddCount, ht, ite_eq_left he]
    simpa using ih

theorem odd_predecessor {L x y : ℕ} (hL : 1 ≤ L) (hy : Odd y)
    (h : 3 * y + 1 = 2 ^ L * x) :
    shortcutStep^[L] y = x ∧ shortcutOddCount L y = 1 := by
  have hne : ¬Even y := Nat.not_even_iff_odd.mpr hy
  have hLeq : L - 1 + 1 = L := by omega
  have hp : 2 ^ L * x = 2 * (2 ^ (L - 1) * x) := by
    conv_lhs => rw [← hLeq, pow_succ]
    ring
  have ht : shortcutStep y = 2 ^ (L - 1) * x := by
    rw [shortcutStep, ite_eq_right hne, h, hp]
    omega
  have hd := double_iterate (L - 1) x
  have h1 : shortcutStep^[L - 1 + 1] y = x := by
    rw [iterate_succ_apply, ht, hd.1]
  have h2 : shortcutOddCount (L - 1 + 1) y = 1 := by
    rw [shortcutOddCount, ht, hd.2, ite_eq_right hne]
  simpa only [hLeq] using And.intro h1 h2

theorem four_prefix (t : ℕ) :
    shortcutStep^[4] (32 * t + 31) = 162 * t + 161 ∧
    shortcutOddCount 4 (32 * t + 31) = 4 ∧
    (∀ j < 5, Odd (shortcutStep^[j] (32 * t + 31))) := by
  have h0 : ¬Even (32 * t + 31) := by rw [Nat.even_iff]; omega
  have h1 : shortcutStep (32 * t + 31) = 48 * t + 47 := by
    rw [shortcutStep, ite_eq_right h0]; omega
  have he1 : ¬Even (48 * t + 47) := by rw [Nat.even_iff]; omega
  have h2 : shortcutStep (48 * t + 47) = 72 * t + 71 := by
    rw [shortcutStep, ite_eq_right he1]; omega
  have he2 : ¬Even (72 * t + 71) := by rw [Nat.even_iff]; omega
  have h3 : shortcutStep (72 * t + 71) = 108 * t + 107 := by
    rw [shortcutStep, ite_eq_right he2]; omega
  have he3 : ¬Even (108 * t + 107) := by rw [Nat.even_iff]; omega
  have h4 : shortcutStep (108 * t + 107) = 162 * t + 161 := by
    rw [shortcutStep, ite_eq_right he3]; omega
  have hc : shortcutOddCount 4 (32 * t + 31) = 4 := by
    simp only [shortcutOddCount, h0, h1, he1, h2, he2, h3, he3]
    decide
  have ht : shortcutStep^[4] (32 * t + 31) = 162 * t + 161 := by
    simp only [show 4 = 1 + (1 + (1 + 1)) by decide, iterate_add_apply,
      iterate_one, h1, h2, h3, h4]
  refine ⟨ht, hc, ?_⟩
  intro j hj
  interval_cases j <;>
    simp only [iterate_zero_apply, iterate_succ_apply', h1, h2, h3, h4] <;>
    rw [Nat.odd_iff] <;> omega

theorem prepared_spec {x : ℕ} (hu : x % 3 ≠ 0) :
    31 ≤ prepared x ∧
    243 * prepared x + 211 = 2 ^ (phase x + 4) * x ∧
    shortcutStep^[phase x + 4] (prepared x) = x ∧
    shortcutOddCount (phase x + 4) (prepared x) = 5 ∧
    (∀ j < 5, Odd (shortcutStep^[j] (prepared x))) := by
  obtain ⟨hL, hLtop, hm⟩ := phase_spec hu
  let t := (2 ^ phase x * x) / 486
  have he : (2 ^ phase x * x) % 2 = 0 := by
    have hp : 2 ^ phase x * x = 2 * (2 ^ (phase x - 1) * x) := by
      conv_lhs => rw [show phase x = (phase x - 1) + 1 by omega, pow_succ]
      ring
    rw [hp]
    omega
  have hp : 2 ^ phase x * x = 486 * t + 484 := by
    have hmod := Nat.mod_add_div (2 ^ phase x * x) 486
    have hmod' := Nat.mod_mod_of_dvd (2 ^ phase x * x) (by decide : 243 ∣ 486)
    have hmod'' := Nat.mod_mod_of_dvd (2 ^ phase x * x) (by decide : 2 ∣ 486)
    have hlt := Nat.mod_lt (2 ^ phase x * x) (by decide : 0 < 486)
    dsimp [t]
    omega
  have hn : prepared x = 32 * t + 31 := rfl
  have hf := four_prefix t
  have hy : Odd (162 * t + 161) := by rw [Nat.odd_iff]; omega
  have hodd := odd_predecessor hL hy (show 3 * (162 * t + 161) + 1 =
      2 ^ phase x * x by omega)
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [hn, pow_add]
    norm_num
    nlinarith [hp]
  · rw [iterate_add_apply, hn, hf.1, hodd.1]
  · rw [show phase x + 4 = 4 + phase x by omega, oddCount_add, hn, hf.1, hf.2.1,
      hodd.2]
  · simpa only [hn] using hf.2.2

theorem prepared_inj_on_phase {x y : ℕ} (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0)
    (hL : phase x = phase y) (h : prepared x = prepared y) : x = y := by
  have h1 := (prepared_spec hx).2.1
  have h2 := (prepared_spec hy).2.1
  rw [hL, h] at h1
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (h1.symm.trans h2)

end CollatzConjecture.SynchronizedMerger




/-! All-depth marked merger groups with common physical clocks and a narrow interval. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SynchronizedMerger

open Finset Function

/-- A finite group of actual trajectories, with all synchronization and height data. -/
def MarkedFamily (z k L : ℕ) (S : Finset ℕ) : Prop :=
  1 ≤ L ∧ L ≤ 162 ∧ 2 ^ k ≤ 162 * S.card ∧
  (∀ n ∈ S, 31 ≤ n ∧
    shortcutStep^[6 * k + L + 4] n = z ∧
    shortcutOddCount (6 * k + L + 4) n = k + 5 ∧
    (∀ j < 5, Odd (shortcutStep^[j] n)) ∧
    64 ^ k * z ≤ 16 * 3 ^ k * n ∧
    243 * 3 ^ k * n ≤ 2 ^ (L + 4) * 64 ^ k * z) ∧
  (∀ m ∈ S, ∀ n ∈ S, m ≤ n → z * (n - m) ≤ m)

theorem exists_large_phase (X : Finset ℕ) (hunit : ∀ x ∈ X, x % 3 ≠ 0) :
    ∃ L ∈ Icc 1 162, X.card ≤ 162 * (X.filter (fun x => phase x = L)).card := by
  let f := fun L => (X.filter (fun x => phase x = L)).card
  obtain ⟨L, hL, hmax⟩ := exists_max_image (Icc 1 162) f (by
    exact ⟨1, by norm_num⟩)
  refine ⟨L, hL, ?_⟩
  have hmaps : ∀ x ∈ X, phase x ∈ Icc 1 162 := by
    intro x hx
    have h := phase_spec (hunit x hx)
    exact mem_Icc.mpr ⟨h.1, h.2.1⟩
  calc
    X.card = ∑ L ∈ Icc 1 162, (X.filter (fun x => phase x = L)).card :=
      card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _i ∈ Icc 1 162, f L := by
      apply sum_le_sum
      intro i hi
      exact hmax i hi
    _ = 162 * (X.filter (fun x => phase x = L)).card := by simp [f]

private theorem narrow_interval {D P B z m n : ℕ}
    (hD : 0 < D) (hDP : D ≤ P) (hB : 32 ≤ B) (hz : 16 ≤ z)
    (hmn : m ≤ n)
    (hl : 61 * B * P * z + 32 * B * D ≤
      61 * D * (243 * m + 211) + 32 * B * P)
    (hu : D * (243 * n + 211) ≤ B * P * z) :
    z * (n - m) ≤ m := by
  have hscale : 32 * D ≤ B * P := by
    calc
      32 * D ≤ 32 * P := Nat.mul_le_mul_left _ hDP
      _ ≤ B * P := Nat.mul_le_mul_right _ hB
  have hzscale : 16 * (B * P) ≤ B * P * z := by
    nlinarith [Nat.mul_le_mul_left (B * P) hz]
  have hlow : 32 * B * P * z ≤ 61 * 243 * D * m := by
    nlinarith
  have hsub : n = m + (n - m) := by omega
  have hgap : 61 * 243 * D * (n - m) + 32 * B * D ≤ 32 * B * P := by
    nlinarith
  have hg := Nat.mul_le_mul_left z hgap
  have hf : (61 * 243 * D) * (z * (n - m)) ≤ (61 * 243 * D) * m := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hf (by positivity)

theorem exists_marked_family {z : ℕ} (hz : 16 ≤ z) (hu : z % 3 ≠ 0) (k : ℕ) :
    ∃ L S, MarkedFamily z k L S := by
  classical
  have htree := level_spec (by omega : 0 < z) hu k
  obtain ⟨L, hL, hcard⟩ := exists_large_phase (level z k) (fun x hx => (htree.2 x hx).2.1)
  let X := (level z k).filter (fun x => phase x = L)
  let S := X.image prepared
  have hxdata : ∀ x ∈ X, x % 3 ≠ 0 ∧ phase x = L ∧
      3 ^ k * x ≤ 64 ^ k * z ∧
      61 * 64 ^ k * z + 32 * 3 ^ k ≤ 61 * 3 ^ k * x + 32 * 64 ^ k := by
    intro x hx
    obtain ⟨hx, hphase⟩ := mem_filter.mp hx
    have ht := htree.2 x hx
    exact ⟨ht.2.1, hphase, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2⟩
  have hScard : S.card = X.card := by
    apply card_image_iff.mpr
    intro x hx y hy hxy
    exact prepared_inj_on_phase (hxdata x hx).1 (hxdata y hy).1
      ((hxdata x hx).2.1.trans (hxdata y hy).2.1.symm) hxy
  refine ⟨L, S, (mem_Icc.mp hL).1, (mem_Icc.mp hL).2, ?_, ?_, ?_⟩
  · rw [hScard, ← htree.1]
    exact hcard
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨hxu, hp, hupper, hlower⟩ := hxdata x hx
    have hprep := prepared_spec hxu
    have htraj := htree.2 x (mem_filter.mp hx).1
    have hB : 32 ≤ 2 ^ (phase x + 4) := by
      exact Nat.pow_le_pow_right (n := 2) (i := 5) (by decide)
        (by have := (phase_spec hxu).1; omega)
    have hxb : x ≤ 8 * prepared x := by
      have hm := Nat.mul_le_mul_right x hB
      nlinarith [hprep.1, hprep.2.1]
    have hP : 16 * 64 ^ k ≤ 64 ^ k * z := by
      nlinarith [Nat.mul_le_mul_left (64 ^ k) hz]
    have hlow : 64 ^ k * z ≤ 2 * 3 ^ k * x := by
      nlinarith only [hlower, hP, Nat.zero_le (3 ^ k), Nat.zero_le (3 ^ k * x)]
    have hnlow : 64 ^ k * z ≤ 16 * 3 ^ k * prepared x := by
      nlinarith [Nat.mul_le_mul_left (2 * 3 ^ k) hxb]
    refine ⟨hprep.1, ?_, ?_, ?_, hnlow, ?_⟩
    · rw [show 6 * k + L + 4 = 6 * k + (phase x + 4) by omega,
        iterate_add_apply, hprep.2.2.1, htraj.2.2.2.1]
    · rw [show 6 * k + L + 4 = (phase x + 4) + 6 * k by omega,
        oddCount_add, hprep.2.2.1, hprep.2.2.2.1, htraj.2.2.2.2.1]
      omega
    · exact hprep.2.2.2.2
    · have hm := Nat.mul_le_mul_left (2 ^ (phase x + 4)) hupper
      have he := congrArg (fun v => 3 ^ k * v) hprep.2.1
      rw [hp] at hm he
      nlinarith
  · intro m hm n hn hmn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
    obtain ⟨hxu, hpx, hux, hlx⟩ := hxdata x hx
    obtain ⟨hyu, hpy, huy, hly⟩ := hxdata y hy
    have h1 := (prepared_spec hxu).2.1
    have h2 := (prepared_spec hyu).2.1
    rw [hpx] at h1
    rw [hpy] at h2
    apply narrow_interval (D := 3 ^ k) (P := 64 ^ k) (B := 2 ^ (L + 4))
      (by positivity) (Nat.pow_le_pow_left (by decide) k)
      (Nat.pow_le_pow_right (n := 2) (i := 5) (by decide)
        (by have := (mem_Icc.mp hL).1; omega)) hz hmn
    · have hm := Nat.mul_le_mul_left (2 ^ (L + 4)) hlx
      rw [h1]
      nlinarith only [hm]
    · have hm := Nat.mul_le_mul_left (2 ^ (L + 4)) huy
      rw [h2]
      nlinarith only [hm]

end CollatzConjecture.SynchronizedMerger


namespace CollatzConjecture.SynchronizedMerger

/-- The actual shortcut orbits have a common future value. -/
def CommonFuture (root n : ℕ) : Prop :=
  ∃ i j : ℕ, shortcutStep^[i] n = shortcutStep^[j] root

theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  by_cases he : Even n
  · rw [shortcutStep, ite_eq_left he]
    rw [Nat.even_iff] at he
    omega
  · rw [shortcutStep, ite_eq_right he]
    omega

theorem shortcut_iterate_pos {n : ℕ} (hn : 0 < n) (t : ℕ) :
    0 < shortcutStep^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact shortcut_pos ih

/-- The exact single task: synchronized marked families, including every escaping component. -/
def Package : Prop :=
  (∀ z : ℕ, 16 ≤ z → z % 3 ≠ 0 → ∀ k : ℕ, ∃ L S, MarkedFamily z k L S) ∧
  (∀ root : ℕ, 0 < root → (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] root) →
    ∃ a : ℕ, 16 ≤ a ∧ CommonFuture root a ∧
      (∀ m : ℕ, 0 < m → CommonFuture root m → a ≤ m) ∧
      ∃ z : ℕ, 2 * a ≤ z ∧ z ≤ 3 * a + 1 ∧ z % 3 ≠ 0 ∧ CommonFuture root z ∧
        ∀ k : ℕ, ∃ L S, MarkedFamily z k L S ∧
          ∀ n ∈ S, ∀ t : ℕ, a ≤ shortcutStep^[t] n)

end CollatzConjecture.SynchronizedMerger
