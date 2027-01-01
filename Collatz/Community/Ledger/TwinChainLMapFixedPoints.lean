import Mathlib

/-! # Periodic fixed points of the twin-chain L-maps

Source n-30a7224137. The eight families `(A, C, q)` give expanding maps
`f(x) = (C x + q) / A` on `ℚ` (`C > A > 0`). Their fixed points `−q/(C − A)` lie in
`I = [−24/943, 1184/1319]`, with both endpoints attained (`endpoints`).

* `fixed_in_interval`: every fixed point of every nonempty composition of these maps lies in `I`
  (below `I` each map strictly decreases, above `I` each strictly increases);
* `int_fixed_zero`: an integer fixed point of any such composition is `0`.

The depth-13/14 extremal replay of the source is not part of this file. -/

namespace CollatzConjecture.TwinChainLMapFixedPoints

/-- The eight families `(A, C, q)`. -/
def fam : List (ℚ × ℚ × ℚ) :=
  [(27, 128, 0), (729, 2048, -1184), (27, 128, 0), (81, 2048, -584), (729, 4096, -2400),
   (81, 1024, 24), (81, 1024, 24), (729, 4096, -784)]

/-- The map `x ↦ (C x + q) / A`. -/
def f (t : ℚ × ℚ × ℚ) (x : ℚ) : ℚ := (t.2.1 * x + t.2.2) / t.1

/-- Composition `f_{t1} ∘ … ∘ f_{tn}`. -/
def comp : List (ℚ × ℚ × ℚ) → ℚ → ℚ
  | [], x => x
  | t :: w, x => f t (comp w x)

def lo : ℚ := -24 / 943
def hi : ℚ := 1184 / 1319

theorem fam_ok : ∀ t ∈ fam, 0 < t.1 ∧ t.1 < t.2.1 ∧
    (t.2.1 - t.1) * lo + t.2.2 ≤ 0 ∧ 0 ≤ (t.2.1 - t.1) * hi + t.2.2 := by
  intro t ht
  simp only [fam, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [lo, hi]

/-- Both endpoints of `I` are fixed points of single maps. -/
theorem endpoints : f (81, 1024, 24) lo = lo ∧ f (729, 2048, -1184) hi = hi := by
  norm_num [f, lo, hi]

theorem f_lt (t : ℚ × ℚ × ℚ) (ht : t ∈ fam) (y : ℚ) (hy : y < lo) : f t y < y := by
  obtain ⟨hA, hC, hlo, -⟩ := fam_ok t ht
  unfold f
  rw [div_lt_iff₀ hA]
  have := mul_lt_mul_of_pos_left hy (sub_pos.mpr hC)
  nlinarith

theorem lt_f (t : ℚ × ℚ × ℚ) (ht : t ∈ fam) (y : ℚ) (hy : hi < y) : y < f t y := by
  obtain ⟨hA, hC, -, hhi⟩ := fam_ok t ht
  unfold f
  rw [lt_div_iff₀ hA]
  have := mul_lt_mul_of_pos_left hy (sub_pos.mpr hC)
  nlinarith

theorem comp_below (w : List (ℚ × ℚ × ℚ)) (hw : ∀ t ∈ w, t ∈ fam) (x : ℚ) (hx : x < lo) :
    comp w x ≤ x ∧ comp w x < lo := by
  induction w with
  | nil => exact ⟨le_rfl, hx⟩
  | cons t w ih =>
    obtain ⟨h1, h2⟩ := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    have h3 := f_lt t (hw t (by simp)) _ h2
    exact ⟨(h3.trans_le h1).le, h3.trans h2⟩

theorem comp_above (w : List (ℚ × ℚ × ℚ)) (hw : ∀ t ∈ w, t ∈ fam) (x : ℚ) (hx : hi < x) :
    x ≤ comp w x ∧ hi < comp w x := by
  induction w with
  | nil => exact ⟨le_rfl, hx⟩
  | cons t w ih =>
    obtain ⟨h1, h2⟩ := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    have h3 := lt_f t (hw t (by simp)) _ h2
    exact ⟨(h1.trans_lt h3).le, h2.trans h3⟩

/-- Every periodic point of the family lies in `I`. -/
theorem fixed_in_interval (w : List (ℚ × ℚ × ℚ)) (hw : ∀ t ∈ w, t ∈ fam) (hne : w ≠ [])
    (x : ℚ) (hfix : comp w x = x) : lo ≤ x ∧ x ≤ hi := by
  obtain ⟨t, w', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hw' : ∀ s ∈ w', s ∈ fam := fun s hs => hw s (List.mem_cons_of_mem _ hs)
  have ht : t ∈ fam := hw t (by simp)
  simp only [comp] at hfix
  constructor
  · by_contra h
    push_neg at h
    obtain ⟨h1, h2⟩ := comp_below w' hw' x h
    have := f_lt t ht _ h2
    linarith
  · by_contra h
    push_neg at h
    obtain ⟨h1, h2⟩ := comp_above w' hw' x h
    have := lt_f t ht _ h2
    linarith

/-- An integer periodic point is `0`. -/
theorem int_fixed_zero (w : List (ℚ × ℚ × ℚ)) (hw : ∀ t ∈ w, t ∈ fam) (hne : w ≠ [])
    (n : ℤ) (hfix : comp w n = n) : n = 0 := by
  obtain ⟨h1, h2⟩ := fixed_in_interval w hw hne n hfix
  have a : (-1 : ℚ) < n := lt_of_lt_of_le (by norm_num [lo]) h1
  have b : (n : ℚ) < 1 := lt_of_le_of_lt h2 (by norm_num [hi])
  have a' : -1 < n := by exact_mod_cast a
  have b' : n < 1 := by exact_mod_cast b
  omega

#print axioms int_fixed_zero

end CollatzConjecture.TwinChainLMapFixedPoints
