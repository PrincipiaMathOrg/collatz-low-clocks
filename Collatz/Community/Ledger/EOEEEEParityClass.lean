import Mathlib.Tactic.Ring

/- EOEEEE parity class exact (lean-effbf84ee2a3).

   For the shortcut map `T` (halve if even, `(3x+1)/2` if odd), the
   first six parities are exactly `E O E E E E` iff `x ≡ 42 (mod 64)`,
   and then `T^[6] x = (3x+2)/64 = 2 + 3k` for `x = 42 + 64k`.

   Buyer arms `B = 82 + 288h` and `9B-1` are also computed exactly:
   neither arm lies in the EOEEEE class (`B % 64 ∈ {18,50}`,
   `(9B-1) % 64 ∈ {33,1}`), and their first-six words are
   `EOEOOO`/`EOEOOE` and `OEOEOO`/`OEOEOE` according to the parity
   of `h`.  In particular the two arms differ already at the first
   parity (`B` even, `9B-1` odd).

   This is an exact arithmetic core only.  Identification with the
   least-bad Remaining support / forward-even cover at actual buyers,
   and any payment composition, remain explicit external links.
   No callback is discharged. -/

namespace EOEEEEParityClass

/-- Shortcut Collatz map. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem even_of_mod {x : Nat} (h : x % 2 = 0) : Even x :=
  Nat.even_iff.mpr h

theorem odd_of_mod {x : Nat} (h : x % 2 = 1) : Odd x :=
  Nat.odd_iff.mpr h

theorem T_of_even {x : Nat} (h : Even x) : T x = x / 2 := by
  unfold T
  rw [if_pos (Nat.even_iff.mp h)]

theorem T_of_odd {x : Nat} (h : Odd x) : T x = (3 * x + 1) / 2 := by
  have hx : x % 2 = 1 := Nat.odd_iff.mp h
  unfold T
  rw [if_neg (by omega)]

/-- The first six shortcut parities are `E O E E E E`. -/
def WordEOEEEE (x : Nat) : Prop :=
  Even x ∧ Odd (T x) ∧ Even (T^[2] x) ∧ Even (T^[3] x) ∧
    Even (T^[4] x) ∧ Even (T^[5] x)

/-- Iterates on the EOEEEE class, uniformly in `k`. -/
theorem iterates_of_class (k : Nat) :
    T (42 + 64 * k) = 21 + 32 * k ∧
    T^[2] (42 + 64 * k) = 32 + 48 * k ∧
    T^[3] (42 + 64 * k) = 16 + 24 * k ∧
    T^[4] (42 + 64 * k) = 8 + 12 * k ∧
    T^[5] (42 + 64 * k) = 4 + 6 * k ∧
    T^[6] (42 + 64 * k) = 2 + 3 * k := by
  have h1 : T (42 + 64 * k) = 21 + 32 * k := by
    rw [T_of_even (even_of_mod (by omega))]; omega
  have h2 : T^[2] (42 + 64 * k) = 32 + 48 * k := by
    show T (T (42 + 64 * k)) = _
    rw [h1, T_of_odd (odd_of_mod (by omega))]; omega
  have h3 : T^[3] (42 + 64 * k) = 16 + 24 * k := by
    show T (T^[2] (42 + 64 * k)) = _
    rw [h2, T_of_even (even_of_mod (by omega))]; omega
  have h4 : T^[4] (42 + 64 * k) = 8 + 12 * k := by
    show T (T^[3] (42 + 64 * k)) = _
    rw [h3, T_of_even (even_of_mod (by omega))]; omega
  have h5 : T^[5] (42 + 64 * k) = 4 + 6 * k := by
    show T (T^[4] (42 + 64 * k)) = _
    rw [h4, T_of_even (even_of_mod (by omega))]; omega
  have h6 : T^[6] (42 + 64 * k) = 2 + 3 * k := by
    show T (T^[5] (42 + 64 * k)) = _
    rw [h5, T_of_even (even_of_mod (by omega))]; omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Exact classification: EOEEEE iff `x % 64 = 42`. -/
theorem word_iff {x : Nat} : WordEOEEEE x ↔ x % 64 = 42 := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    obtain ⟨a, rfl⟩ := h0
    have e1 : T (a + a) = a := by rw [T_of_even ⟨a, rfl⟩]; omega
    rw [e1] at h1
    obtain ⟨b, hb⟩ := h1
    subst hb
    have e2 : T^[2] ((2 * b + 1) + (2 * b + 1)) = 3 * b + 2 := by
      show T (T ((2 * b + 1) + (2 * b + 1))) = _
      rw [e1, T_of_odd ⟨b, rfl⟩]; omega
    rw [e2] at h2
    obtain ⟨c, hc⟩ : ∃ c, b = 2 * c := by
      obtain ⟨w, hw⟩ := h2
      exact ⟨b / 2, by omega⟩
    subst hc
    have e3 : T^[3] ((2 * (2 * c) + 1) + (2 * (2 * c) + 1)) = 3 * c + 1 := by
      show T (T^[2] ((2 * (2 * c) + 1) + (2 * (2 * c) + 1))) = _
      rw [e2, T_of_even (even_of_mod (by omega))]; omega
    rw [e3] at h3
    obtain ⟨d, hd⟩ : ∃ d, c = 2 * d + 1 := by
      obtain ⟨w, hw⟩ := h3
      exact ⟨(c - 1) / 2, by omega⟩
    subst hd
    have e4 : T^[4] ((2 * (2 * (2 * d + 1)) + 1) +
        (2 * (2 * (2 * d + 1)) + 1)) = 3 * d + 2 := by
      show T (T^[3] ((2 * (2 * (2 * d + 1)) + 1) +
        (2 * (2 * (2 * d + 1)) + 1))) = _
      rw [e3, T_of_even (even_of_mod (by omega))]; omega
    rw [e4] at h4
    obtain ⟨e, he⟩ : ∃ e, d = 2 * e := by
      obtain ⟨w, hw⟩ := h4
      exact ⟨d / 2, by omega⟩
    subst he
    have e5 : T^[5] ((2 * (2 * (2 * (2 * e) + 1)) + 1) +
        (2 * (2 * (2 * (2 * e) + 1)) + 1)) = 3 * e + 1 := by
      show T (T^[4] ((2 * (2 * (2 * (2 * e) + 1)) + 1) +
        (2 * (2 * (2 * (2 * e) + 1)) + 1))) = _
      rw [e4, T_of_even (even_of_mod (by omega))]; omega
    rw [e5] at h5
    obtain ⟨f, hf⟩ : ∃ f, e = 2 * f + 1 := by
      obtain ⟨w, hw⟩ := h5
      exact ⟨(e - 1) / 2, by omega⟩
    subst hf
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, x = 42 + 64 * k := ⟨x / 64, by omega⟩
    subst hk
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := iterates_of_class k
    exact ⟨by first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [h1]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [h2]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega),
      by rw [h3]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [h4]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [h5]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega)⟩

/-- Sixth iterate on the class, in the stated closed form. -/
theorem sixth_of_class {x : Nat} (h : x % 64 = 42) :
    T^[6] x = (3 * x + 2) / 64 := by
  obtain ⟨k, hk⟩ : ∃ k, x = 42 + 64 * k := ⟨x / 64, by omega⟩
  subst hk
  rw [(iterates_of_class k).2.2.2.2.2]
  omega

/-- Sixth iterate from the word hypothesis alone. -/
theorem sixth_of_word {x : Nat} (h : WordEOEEEE x) :
    T^[6] x = (3 * x + 2) / 64 :=
  sixth_of_class (word_iff.mp h)

/-- Buyer lower arm residues: `B = 82 + 288h` is `18` or `50` mod 64,
never `42`; hence it never has word EOEEEE. -/
theorem buyer_not_word (h : Nat) : ¬ WordEOEEEE (82 + 288 * h) := by
  rw [word_iff]
  omega

/-- Buyer upper arm residues: `9B-1` is `33` or `1` mod 64, never `42`;
hence it never has word EOEEEE. -/
theorem upper_not_word (h : Nat) :
    ¬ WordEOEEEE (9 * (82 + 288 * h) - 1) := by
  rw [word_iff]
  omega

/-- The two buyer arms differ already at the first parity, and neither
lies in the EOEEEE class. -/
theorem buyer_arms_differ (h : Nat) :
    Even (82 + 288 * h) ∧ Odd (9 * (82 + 288 * h) - 1) ∧
    ¬ WordEOEEEE (82 + 288 * h) ∧
    ¬ WordEOEEEE (9 * (82 + 288 * h) - 1) :=
  ⟨even_of_mod (by omega), odd_of_mod (by omega), buyer_not_word h, upper_not_word h⟩

/-- Exact first-six word of the lower buyer arm, by parity of `h`:
`EOEOOO` for even `h`, `EOEOOE` for odd `h`.  Stated as the parity
conjunction of the six iterates. -/
theorem buyer_word_even (k : Nat) :
    Even (82 + 288 * (2 * k)) ∧ Odd (T (82 + 288 * (2 * k))) ∧
    Even (T^[2] (82 + 288 * (2 * k))) ∧
    Odd (T^[3] (82 + 288 * (2 * k))) ∧
    Odd (T^[4] (82 + 288 * (2 * k))) ∧
    Odd (T^[5] (82 + 288 * (2 * k))) := by
  have e1 : T (82 + 288 * (2 * k)) = 41 + 288 * k := by
    rw [T_of_even (even_of_mod (by omega))]; omega
  have e2 : T^[2] (82 + 288 * (2 * k)) = 62 + 432 * k := by
    show T (T (82 + 288 * (2 * k))) = _
    rw [e1, T_of_odd (odd_of_mod (by omega))]; omega
  have e3 : T^[3] (82 + 288 * (2 * k)) = 31 + 216 * k := by
    show T (T^[2] (82 + 288 * (2 * k))) = _
    rw [e2, T_of_even (even_of_mod (by omega))]; omega
  have e4 : T^[4] (82 + 288 * (2 * k)) = 47 + 324 * k := by
    show T (T^[3] (82 + 288 * (2 * k))) = _
    rw [e3, T_of_odd (odd_of_mod (by omega))]; omega
  have e5 : T^[5] (82 + 288 * (2 * k)) = 71 + 486 * k := by
    show T (T^[4] (82 + 288 * (2 * k))) = _
    rw [e4, T_of_odd (odd_of_mod (by omega))]; omega
  exact ⟨by first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e1]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e2]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega),
    by rw [e3]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e4]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e5]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega)⟩

theorem buyer_word_odd (k : Nat) :
    Even (82 + 288 * (2 * k + 1)) ∧ Odd (T (82 + 288 * (2 * k + 1))) ∧
    Even (T^[2] (82 + 288 * (2 * k + 1))) ∧
    Odd (T^[3] (82 + 288 * (2 * k + 1))) ∧
    Odd (T^[4] (82 + 288 * (2 * k + 1))) ∧
    Even (T^[5] (82 + 288 * (2 * k + 1))) := by
  have e1 : T (82 + 288 * (2 * k + 1)) = 185 + 288 * k := by
    rw [T_of_even (even_of_mod (by omega))]; omega
  have e2 : T^[2] (82 + 288 * (2 * k + 1)) = 278 + 432 * k := by
    show T (T (82 + 288 * (2 * k + 1))) = _
    rw [e1, T_of_odd (odd_of_mod (by omega))]; omega
  have e3 : T^[3] (82 + 288 * (2 * k + 1)) = 139 + 216 * k := by
    show T (T^[2] (82 + 288 * (2 * k + 1))) = _
    rw [e2, T_of_even (even_of_mod (by omega))]; omega
  have e4 : T^[4] (82 + 288 * (2 * k + 1)) = 209 + 324 * k := by
    show T (T^[3] (82 + 288 * (2 * k + 1))) = _
    rw [e3, T_of_odd (odd_of_mod (by omega))]; omega
  have e5 : T^[5] (82 + 288 * (2 * k + 1)) = 314 + 486 * k := by
    show T (T^[4] (82 + 288 * (2 * k + 1))) = _
    rw [e4, T_of_odd (odd_of_mod (by omega))]; omega
  exact ⟨by first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e1]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e2]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega),
    by rw [e3]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e4]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e5]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega)⟩

/-- Exact first-six word of the upper buyer arm, by parity of `h`:
`OEOEOO` for even `h`, `OEOEOE` for odd `h`. -/
theorem upper_word_even (k : Nat) :
    Odd (9 * (82 + 288 * (2 * k)) - 1) ∧
    Even (T (9 * (82 + 288 * (2 * k)) - 1)) ∧
    Odd (T^[2] (9 * (82 + 288 * (2 * k)) - 1)) ∧
    Even (T^[3] (9 * (82 + 288 * (2 * k)) - 1)) ∧
    Odd (T^[4] (9 * (82 + 288 * (2 * k)) - 1)) ∧
    Odd (T^[5] (9 * (82 + 288 * (2 * k)) - 1)) := by
  have e1 : T (9 * (82 + 288 * (2 * k)) - 1) = 1106 + 7776 * k := by
    rw [T_of_odd (odd_of_mod (by omega))]; omega
  have e2 : T^[2] (9 * (82 + 288 * (2 * k)) - 1) = 553 + 3888 * k := by
    show T (T (9 * (82 + 288 * (2 * k)) - 1)) = _
    rw [e1, T_of_even (even_of_mod (by omega))]; omega
  have e3 : T^[3] (9 * (82 + 288 * (2 * k)) - 1) = 830 + 5832 * k := by
    show T (T^[2] (9 * (82 + 288 * (2 * k)) - 1)) = _
    rw [e2, T_of_odd (odd_of_mod (by omega))]; omega
  have e4 : T^[4] (9 * (82 + 288 * (2 * k)) - 1) = 415 + 2916 * k := by
    show T (T^[3] (9 * (82 + 288 * (2 * k)) - 1)) = _
    rw [e3, T_of_even (even_of_mod (by omega))]; omega
  have e5 : T^[5] (9 * (82 + 288 * (2 * k)) - 1) = 623 + 4374 * k := by
    show T (T^[4] (9 * (82 + 288 * (2 * k)) - 1)) = _
    rw [e4, T_of_odd (odd_of_mod (by omega))]; omega
  exact ⟨by first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e1]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e2]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega),
    by rw [e3]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e4]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e5]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega)⟩

theorem upper_word_odd (k : Nat) :
    Odd (9 * (82 + 288 * (2 * k + 1)) - 1) ∧
    Even (T (9 * (82 + 288 * (2 * k + 1)) - 1)) ∧
    Odd (T^[2] (9 * (82 + 288 * (2 * k + 1)) - 1)) ∧
    Even (T^[3] (9 * (82 + 288 * (2 * k + 1)) - 1)) ∧
    Odd (T^[4] (9 * (82 + 288 * (2 * k + 1)) - 1)) ∧
    Even (T^[5] (9 * (82 + 288 * (2 * k + 1)) - 1)) := by
  have e1 : T (9 * (82 + 288 * (2 * k + 1)) - 1) = 4994 + 7776 * k := by
    rw [T_of_odd (odd_of_mod (by omega))]; omega
  have e2 : T^[2] (9 * (82 + 288 * (2 * k + 1)) - 1) = 2497 + 3888 * k := by
    show T (T (9 * (82 + 288 * (2 * k + 1)) - 1)) = _
    rw [e1, T_of_even (even_of_mod (by omega))]; omega
  have e3 : T^[3] (9 * (82 + 288 * (2 * k + 1)) - 1) = 3746 + 5832 * k := by
    show T (T^[2] (9 * (82 + 288 * (2 * k + 1)) - 1)) = _
    rw [e2, T_of_odd (odd_of_mod (by omega))]; omega
  have e4 : T^[4] (9 * (82 + 288 * (2 * k + 1)) - 1) = 1873 + 2916 * k := by
    show T (T^[3] (9 * (82 + 288 * (2 * k + 1)) - 1)) = _
    rw [e3, T_of_even (even_of_mod (by omega))]; omega
  have e5 : T^[5] (9 * (82 + 288 * (2 * k + 1)) - 1) = 2810 + 4374 * k := by
    show T (T^[4] (9 * (82 + 288 * (2 * k + 1)) - 1)) = _
    rw [e4, T_of_odd (odd_of_mod (by omega))]; omega
  exact ⟨by first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e1]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e2]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega),
    by rw [e3]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e4]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega), by rw [e5]; first | exact even_of_mod (by omega) | exact odd_of_mod (by omega)⟩

#print axioms word_iff
#print axioms sixth_of_word
#print axioms buyer_arms_differ
#print axioms buyer_word_even
#print axioms buyer_word_odd
#print axioms upper_word_even
#print axioms upper_word_odd

end EOEEEEParityClass
