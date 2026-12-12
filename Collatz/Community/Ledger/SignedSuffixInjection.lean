-- SignedSuffixInjection (part lean-b68206e2bc39).
-- Tail lemma: parity words that end at -2 are few.
-- On negative integers z = -y the shortcut map T(z) = z/2 (z even), (3z+1)/2 (z odd) becomes, in
-- magnitude, U y = y/2 (y even), (3y-1)/2 (y odd). A parity word read backwards from y = 2 (z = -2)
-- uses the inverse moves y |-> 2y and y |-> (2y+1)/3 (only when 3 | 2y+1). `back w` is the
-- predecessor reached by word w (head = the first forward step), or none if a move is not integral.
-- Results: every odd move is made from y >= 4, so it multiplies the magnitude by at most 3/4;
-- distinct words of one length give distinct predecessors (forward determinism); hence the number of
-- words of length l with h odd steps that end at -2, times 4^h, is at most 2 * 2^(l-h) * 3^h.
import Mathlib

namespace CollatzConjecture.SignedSuffixInjection

/-- One inverse move in magnitude: even (`false`) y |-> 2y, odd (`true`) y |-> (2y+1)/3. -/
def step : Bool → ℕ → Option ℕ
  | false, y => some (2 * y)
  | true, y => if (2 * y + 1) % 3 = 0 then some ((2 * y + 1) / 3) else none

/-- The predecessor of magnitude 2 (that is, of -2) along a parity word. -/
def back : List Bool → Option ℕ
  | [] => some 2
  | b :: w => (back w).bind (step b)

/-- The shortcut map on magnitudes of negative integers (the 3y-1 map). -/
def U (y : ℕ) : ℕ := if y % 2 = 0 then y / 2 else (3 * y - 1) / 2

theorem step_eq {b : Bool} {y x : ℕ} (h : step b y = some x) :
    (b = false ∧ x = 2 * y) ∨ (b = true ∧ 3 * x = 2 * y + 1) := by
  cases b with
  | false =>
    simp only [step, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | true =>
    simp only [step] at h
    split at h
    · simp only [Option.some.injEq] at h
      exact Or.inr ⟨rfl, by omega⟩
    · simp at h

theorem back_cons {b : Bool} {w : List Bool} {x : ℕ} (h : back (b :: w) = some x) :
    ∃ y, back w = some y ∧ step b y = some x := by
  simp only [back] at h
  cases hw : back w with
  | none => simp [hw] at h
  | some y =>
    rw [hw] at h
    exact ⟨y, rfl, h⟩

theorem step_U {b : Bool} {y x : ℕ} (h : step b y = some x) : U x = y := by
  rcases step_eq h with ⟨_, e⟩ | ⟨_, e⟩
  · unfold U; split <;> omega
  · unfold U; split <;> omega

/-- `back w` really is a predecessor: |w| steps of U lead back to 2. -/
theorem back_iterate {w : List Bool} {x : ℕ} (h : back w = some x) : U^[w.length] x = 2 := by
  induction w generalizing x with
  | nil => simp only [back, Option.some.injEq] at h; subst h; rfl
  | cons b w ih =>
    obtain ⟨y, hy, hs⟩ := back_cons h
    rw [List.length_cons, Function.iterate_succ_apply, step_U hs]
    exact ih hy

theorem back_ge {w : List Bool} {x : ℕ} (h : back w = some x) : 2 ≤ x := by
  induction w generalizing x with
  | nil => simp only [back, Option.some.injEq] at h; omega
  | cons b w ih =>
    obtain ⟨y, hy, hs⟩ := back_cons h
    have := ih hy
    rcases step_eq hs with ⟨_, e⟩ | ⟨_, e⟩ <;> omega

theorem count_add (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [List.count_cons] <;> omega

/-- Magnitude bound: x * 4^(odd moves) ≤ 2 * 2^(even moves) * 3^(odd moves). -/
theorem back_bound {w : List Bool} {x : ℕ} (h : back w = some x) :
    x * 4 ^ w.count true ≤ 2 * 2 ^ w.count false * 3 ^ w.count true := by
  induction w generalizing x with
  | nil => simp only [back, Option.some.injEq] at h; subst h; simp
  | cons b w ih =>
    obtain ⟨y, hy, hs⟩ := back_cons h
    have iy := ih hy
    have y2 := back_ge hy
    rcases step_eq hs with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · have c1 : List.count true (false :: w) = List.count true w := by simp [List.count_cons]
      have c2 : List.count false (false :: w) = List.count false w + 1 := by simp [List.count_cons]
      rw [c1, c2, e, pow_succ]
      have := Nat.mul_le_mul_left 2 iy
      calc 2 * y * 4 ^ List.count true w = 2 * (y * 4 ^ List.count true w) := by ring
        _ ≤ 2 * (2 * 2 ^ List.count false w * 3 ^ List.count true w) := this
        _ = 2 * (2 ^ List.count false w * 2) * 3 ^ List.count true w := by ring
    · have c1 : List.count true (true :: w) = List.count true w + 1 := by simp [List.count_cons]
      have c2 : List.count false (true :: w) = List.count false w := by simp [List.count_cons]
      rw [c1, c2, pow_succ, pow_succ]
      have four : 4 * x ≤ 3 * y := by omega
      calc x * (4 ^ List.count true w * 4) = (4 * x) * 4 ^ List.count true w := by ring
        _ ≤ (3 * y) * 4 ^ List.count true w := Nat.mul_le_mul_right _ four
        _ = 3 * (y * 4 ^ List.count true w) := by ring
        _ ≤ 3 * (2 * 2 ^ List.count false w * 3 ^ List.count true w) := Nat.mul_le_mul_left 3 iy
        _ = 2 * 2 ^ List.count false w * (3 ^ List.count true w * 3) := by ring

/-- Forward determinism: words of equal length with the same predecessor are equal. -/
theorem back_inj {w w' : List Bool} {x : ℕ} (h : back w = some x) (h' : back w' = some x)
    (len : w.length = w'.length) : w = w' := by
  induction w generalizing w' x with
  | nil => cases w' with
    | nil => rfl
    | cons _ _ => simp at len
  | cons b w ih => cases w' with
    | nil => simp at len
    | cons b' w' =>
      obtain ⟨y, hy, hs⟩ := back_cons h
      obtain ⟨y', hy', hs'⟩ := back_cons h'
      have same : b = b' ∧ y = y' := by
        rcases step_eq hs with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
          rcases step_eq hs' with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
          first | exact ⟨rfl, by omega⟩ | (exfalso; omega)
      obtain ⟨rfl, rfl⟩ := same
      rw [ih hy hy' (by simpa using len)]

/-- The tail lemma: for any set W of parity words of length l with h odd steps that end at -2,
`W.card * 4^h ≤ 2 * 2^(l-h) * 3^h`, i.e. `W.card ≤ 2 * 2^(l-h) * (3/4)^h`. -/
theorem card_bound (l h : ℕ) (W : Finset (List Bool))
    (hW : ∀ w ∈ W, w.length = l ∧ w.count true = h ∧ (back w).isSome) :
    W.card * 4 ^ h ≤ 2 * 2 ^ (l - h) * 3 ^ h := by
  set C := 2 * 2 ^ (l - h) * 3 ^ h
  have p4 : 0 < 4 ^ h := by positivity
  have bound : ∀ w ∈ W, (back w).getD 0 ∈ Finset.Icc 1 (C / 4 ^ h) := by
    intro w hw
    obtain ⟨hl, hc, hs⟩ := hW w hw
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    have b := back_bound hx
    have cf : w.count false = l - h := by have := count_add w; omega
    rw [hc, cf] at b
    rw [hx, Option.getD_some, Finset.mem_Icc]
    exact ⟨by have := back_ge hx; omega, (Nat.le_div_iff_mul_le p4).mpr b⟩
  have inj : Set.InjOn (fun w => (back w).getD 0) W := by
    intro w hw w' hw' e
    obtain ⟨hl, -, hs⟩ := hW w hw
    obtain ⟨hl', -, hs'⟩ := hW w' hw'
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp hs'
    simp only [hx, hx', Option.getD_some] at e
    subst e
    exact back_inj hx hx' (by omega)
  have card : W.card ≤ C / 4 ^ h := by
    have := Finset.card_le_card_of_injOn (fun w => (back w).getD 0) (by intro w hw; exact bound w hw) inj
    simpa [Nat.card_Icc] using this
  calc W.card * 4 ^ h ≤ C / 4 ^ h * 4 ^ h := Nat.mul_le_mul_right _ card
    _ ≤ C := Nat.div_mul_le_self C (4 ^ h)

/-- The same bound for the full set of words of length l with h odd steps ending at -2. -/
theorem words_bound (l h : ℕ) :
    ((Finset.univ : Finset (Fin l → Bool)).filter
        (fun f => (List.ofFn f).count true = h ∧ (back (List.ofFn f)).isSome)).card * 4 ^ h
      ≤ 2 * 2 ^ (l - h) * 3 ^ h := by
  have := card_bound l h (((Finset.univ : Finset (Fin l → Bool)).filter
      (fun f => (List.ofFn f).count true = h ∧ (back (List.ofFn f)).isSome)).image List.ofFn) (by
    intro w hw
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨f, ⟨hc, hs⟩, rfl⟩ := hw
    exact ⟨List.length_ofFn, hc, hs⟩)
  rwa [Finset.card_image_of_injective _ List.ofFn_injective] at this

#print axioms back_iterate
#print axioms back_bound
#print axioms back_inj
#print axioms card_bound
#print axioms words_bound
end CollatzConjecture.SignedSuffixInjection
