import Mathlib
import Collatz.Community.Ledger.TriplingSparseInverseWords

/-!
# Sparse forward-prefix cutoff: the inverse-tail ratio telescope (n-9fa73689eb, n-a212fd502d)

Inverse words `w : List Bool` act by `inverse` (`false` = D : x ↦ 2x, `true` = I : x ↦ (2x-1)/3),
from `TriplingSparseInverseWords`. For a signed point `x < 0` and a second point `y`, the ratio
`R(x,y) = (y-x)/(-x)` is preserved by D and divided by `1 + 1/(2a)` by an I with input `-a`
(`ratio_identity`, exact). If the I-input magnitudes are distinct naturals `a ≥ 4`,
`a ≡ 1 mod 3`, the sixth power of the total loss is at most `3k+1`, `k` = number of I letters
(`prod_loss_le`, `ratio_pow_le`), so `R_start^6 > 3k+1` forces `R_end > 1` and a positive end
(`end_positive`). The exact cutoffs `Δ^6 > 3e₀+1`, `Δ = 2^(j-127)(3/2)^ℓ`, `e₀ = ℓ+127-j`, hold
for `j ≤ 1`, `ℓ + j ≥ 220` (`cutoff_nat`, `cutoff_rat`) and fail at `(0,219)`, `(1,218)`
(`cutoff_sharp`). Distinctness of the I-inputs is a hypothesis here (the note's cycle argument).
-/

set_option exponentiation.threshold 4000

namespace CollatzConjecture.TriplingSparseForwardCutoff

open CollatzConjecture.TriplingSparseInverseWords

/-- One loss factor: `(1 + 1/(2a))^6 ≤ a/(a-3)` for every rational `a > 3`. -/
theorem loss_factor_le (a : ℚ) (ha : 3 < a) :
    (1 + 1/(2*a))^6 ≤ a/(a-3) := by
  have a0 : 0 < a := by linarith
  have e : (1:ℚ) + 1/(2*a) = (2*a+1)/(2*a) := by field_simp
  rw [e, div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
  have key : a*(2*a)^6 - (2*a+1)^6*(a-3)
      = 336*a^5+560*a^4+420*a^3+168*a^2+35*a+3 := by ring
  have : 0 ≤ 336*a^5+560*a^4+420*a^3+168*a^2+35*a+3 := by positivity
  nlinarith

/-- A finset of naturals `≥ 4`, `≡ 1 mod 3`, all below `a ≡ 1 mod 3`, has `3·card + 4 ≤ a`. -/
theorem card_bound (s : Finset ℕ) (a : ℕ) (ha : a % 3 = 1) (ha4 : 4 ≤ a)
    (hs : ∀ x ∈ s, 4 ≤ x ∧ x % 3 = 1) (lt : ∀ x ∈ s, x < a) :
    3 * s.card + 4 ≤ a := by
  have : s.card ≤ (Finset.range ((a-4)/3)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x-4)/3)
    · intro x hx
      have h1 := hs x hx
      have h2 := lt x hx
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro x hx y hy hxy
      have h1 := hs x hx
      have h2 := hs y hy
      simp only at hxy
      omega
  simp only [Finset.card_range] at this
  omega

/-- The telescope: distinct I-input magnitudes `a ≥ 4`, `a ≡ 1 mod 3` lose at most a factor
`3k+1` in the sixth power. -/
theorem prod_loss_le (s : Finset ℕ) (hs : ∀ a ∈ s, 4 ≤ a ∧ a % 3 = 1) :
    ∏ a ∈ s, ((1:ℚ) + 1/(2*(a:ℚ)))^6 ≤ 3 * (s.card:ℚ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have ha := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ x ∈ s, 4 ≤ x ∧ x % 3 = 1 :=
      fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have nm : a ∉ s := fun h => lt_irrefl a (lt a h)
    rw [Finset.prod_insert nm, Finset.card_insert_of_notMem nm]
    have cb := card_bound s a ha.2 ha.1 hs' lt
    have ih' := ih hs'
    have a4 : (4:ℚ) ≤ a := by exact_mod_cast ha.1
    have cbq : (3:ℚ) * s.card + 4 ≤ a := by exact_mod_cast cb
    have f := loss_factor_le (a:ℚ) (by linarith)
    have ppos : 0 ≤ ∏ x ∈ s, ((1:ℚ) + 1/(2*(x:ℚ)))^6 :=
      Finset.prod_nonneg (fun x _ => by positivity)
    calc ((1:ℚ) + 1/(2*(a:ℚ)))^6 * ∏ x ∈ s, ((1:ℚ) + 1/(2*(x:ℚ)))^6
        ≤ ((a:ℚ)/(a-3)) * (3 * (s.card:ℚ) + 1) :=
          mul_le_mul f ih' ppos (div_nonneg (by linarith) (by linarith))
      _ ≤ 3 * ((s.card + 1 : ℕ) : ℚ) + 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        push_cast
        nlinarith

/-- The I-input magnitudes of an inverse word started at `x`: for each I letter, `-(input)`. -/
def ins : List Bool → ℚ → List ℚ
  | [], _ => []
  | false::w, x => ins w x
  | true::w, x => (-(inverse w x)) :: ins w x

theorem ins_length (w : List Bool) (x : ℚ) : (ins w x).length = odds w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ins, odds, ih]

/-- Inverse words keep negative points negative. -/
theorem inverse_neg (w : List Bool) (x : ℚ) (hx : x < 0) : inverse w x < 0 := by
  induction w with
  | nil => simpa [inverse] using hx
  | cons b w ih => cases b <;> simp only [inverse] <;> linarith

/-- Inverse words preserve the order of two points. -/
theorem inverse_lt (w : List Bool) (x y : ℚ) (h : x < y) : inverse w x < inverse w y := by
  have d := displacement w y x
  have p3 : 0 < (3:ℚ)^(odds w) := by positivity
  have p2 : 0 < (2:ℚ)^w.length := by positivity
  have : 0 < (3:ℚ)^(odds w) * (inverse w y - inverse w x) := by
    rw [d]; exact mul_pos p2 (by linarith)
  have := (pos_of_mul_pos_right this p3.le)
  linarith

/-- Exact ratio identity: start ratio = end ratio × product of loss factors `1 + 1/(2a)`. -/
theorem ratio_identity (w : List Bool) (x y : ℚ) (hx : x < 0) :
    (inverse w y - inverse w x) / (-(inverse w x)) *
      ((ins w x).map (fun a => 1 + 1/(2*a))).prod = (y - x) / (-x) := by
  induction w with
  | nil => simp [inverse, ins]
  | cons b w ih =>
    have n := inverse_neg w x hx
    cases b
    · simp only [inverse, ins]
      rw [← ih]
      congr 1
      have n2 : inverse w x ≠ 0 := by linarith
      field_simp
      try ring
    · simp only [inverse, ins, List.map_cons, List.prod_cons]
      rw [← ih]
      have n1 : (2 * inverse w x - 1) ≠ 0 := by linarith
      have n2 : inverse w x ≠ 0 := by linarith
      field_simp
      try ring

/-- `R_start^6 ≤ (3k+1) · R_end^6` when the I-inputs are distinct naturals `≥ 4`, `≡ 1 mod 3`. -/
theorem ratio_pow_le (w : List Bool) (x y : ℚ) (hx : x < 0) (L : List ℕ)
    (hL : ins w x = L.map (fun n : ℕ => (n:ℚ))) (nd : L.Nodup)
    (hgood : ∀ n ∈ L, 4 ≤ n ∧ n % 3 = 1) :
    ((y - x) / (-x))^6 ≤ (3 * (odds w : ℚ) + 1) *
      ((inverse w y - inverse w x) / (-(inverse w x)))^6 := by
  rw [← ratio_identity w x y hx, hL, List.map_map, mul_pow]
  have len : L.length = odds w := by
    rw [← ins_length w x, hL, List.length_map]
  have P : (((L.map ((fun a : ℚ => 1 + 1/(2*a)) ∘ (fun n : ℕ => (n:ℚ)))).prod))^6
      = ∏ a ∈ L.toFinset, ((1:ℚ) + 1/(2*(a:ℚ)))^6 := by
    rw [Finset.prod_pow, List.prod_toFinset _ nd]
    rfl
  have B := prod_loss_le L.toFinset (fun a ha => hgood a (List.mem_toFinset.mp ha))
  rw [List.toFinset_card_of_nodup nd, len] at B
  rw [P]
  have r0 : 0 ≤ ((inverse w y - inverse w x) / (-(inverse w x)))^6 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left B r0]

/-- If `R_start^6 > 3k+1` and `x < y`, the end ratio exceeds one and `inverse w y > 0`. -/
theorem end_positive (w : List Bool) (x y : ℚ) (hx : x < 0) (hxy : x < y) (L : List ℕ)
    (hL : ins w x = L.map (fun n : ℕ => (n:ℚ))) (nd : L.Nodup)
    (hgood : ∀ n ∈ L, 4 ≤ n ∧ n % 3 = 1)
    (big : (3 * (odds w : ℚ) + 1) < ((y - x) / (-x))^6) :
    1 < (inverse w y - inverse w x) / (-(inverse w x)) ∧ 0 < inverse w y := by
  have h := ratio_pow_le w x y hx L hL nd hgood
  have n := inverse_neg w x hx
  have l := inverse_lt w x y hxy
  set R := (inverse w y - inverse w x) / (-(inverse w x)) with hR
  have Rpos : 0 < R := div_pos (by linarith) (by linarith)
  have kpos : (0:ℚ) < 3 * (odds w : ℚ) + 1 := by positivity
  have R6 : 1 < R^6 := by
    by_contra hc
    have hc := le_of_not_gt hc
    nlinarith
  have R1 : 1 < R := by
    by_contra hc
    have hc := le_of_not_gt hc
    have : R^6 ≤ 1 := pow_le_one₀ Rpos.le hc
    linarith
  refine ⟨R1, ?_⟩
  have : -(inverse w x) < inverse w y - inverse w x := by
    rw [hR, lt_div_iff₀ (by linarith)] at R1; linarith
  linarith

/-- `(3e₀+1)·2^(6e₀) < 3^(6ℓ)`, `e₀ = ℓ+127-j`, for `j ≤ 1`, `ℓ + j ≥ 220`. -/
theorem cutoff_nat (j ℓ : ℕ) (hj : j ≤ 1) (hℓ : 220 ≤ ℓ + j) :
    (3 * (ℓ + 127 - j) + 1) * 2^(6 * (ℓ + 127 - j)) < 3^(6 * ℓ) := by
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = (220 - j) + d := ⟨ℓ - (220 - j), by omega⟩
  induction d with
  | zero =>
    interval_cases j <;> norm_num
  | succ d ih =>
    have e1 : 220 - j + (d+1) + 127 - j = (220 - j + d + 127 - j) + 1 := by omega
    have e2 : 6 * (220 - j + (d+1)) = 6 * (220 - j + d) + 6 := by omega
    rw [e1, e2, pow_add, Nat.mul_add 6 _ 1, pow_add]
    have ih' := ih (by omega)
    set E := 220 - j + d + 127 - j
    set P := 2^(6*E)
    set Q := 3^(6 * (220 - j + d))
    have : (3 * (E + 1) + 1) * (P * 2^(6*1)) ≤ ((3 * E + 1) * P) * 3^6 := by
      have : (3 * (E + 1) + 1) * 64 ≤ (3 * E + 1) * 729 := by omega
      calc (3 * (E + 1) + 1) * (P * 2^(6*1)) = ((3 * (E + 1) + 1) * 64) * P := by ring
        _ ≤ ((3 * E + 1) * 729) * P := Nat.mul_le_mul_right _ this
        _ = ((3 * E + 1) * P) * 3^6 := by ring
    calc (3 * (E + 1) + 1) * (P * 2^(6*1)) ≤ ((3 * E + 1) * P) * 3^6 := this
      _ < Q * 3^6 := Nat.mul_lt_mul_of_pos_right ih' (by norm_num)

/-- Sharpness: the criterion fails at `(0,219)` and `(1,218)`. -/
theorem cutoff_sharp :
    ¬ ((3 * (219 + 127 - 0) + 1) * 2^(6 * (219 + 127 - 0)) < 3^(6 * 219)) ∧
    ¬ ((3 * (218 + 127 - 1) + 1) * 2^(6 * (218 + 127 - 1)) < 3^(6 * 218)) := by
  norm_num

/-- Rational form: `3e₀+1 < Δ^6`, `Δ = 2^j (3/2)^ℓ / 2^127`, for `j ≤ 1`, `ℓ + j ≥ 220`. -/
theorem cutoff_rat (j ℓ : ℕ) (hj : j ≤ 1) (hℓ : 220 ≤ ℓ + j) :
    (3 * ((ℓ + 127 - j : ℕ) : ℚ) + 1) < ((2:ℚ)^j * (3/2)^ℓ / 2^127)^6 := by
  have h := cutoff_nat j ℓ hj hℓ
  have hE : ℓ + 127 = (ℓ + 127 - j) + j := by omega
  have h2 : (2:ℚ)^ℓ * 2^127 = 2^(ℓ + 127 - j) * 2^j := by
    rw [← pow_add, ← pow_add, ← hE]
  have e : (2:ℚ)^j * (3/2)^ℓ / 2^127 = 3^ℓ / 2^(ℓ + 127 - j) := by
    calc (2:ℚ)^j * (3/2)^ℓ / 2^127 = 2^j * 3^ℓ / (2^ℓ * 2^127) := by
          rw [div_pow]; field_simp
      _ = 2^j * 3^ℓ / (2^(ℓ + 127 - j) * 2^j) := by rw [h2]
      _ = 3^ℓ / 2^(ℓ + 127 - j) := by field_simp
  rw [e, div_pow, lt_div_iff₀ (by positivity), ← pow_mul, ← pow_mul]
  have hq : (((3 * (ℓ + 127 - j) + 1) * 2^(6 * (ℓ + 127 - j)) : ℕ) : ℚ)
      < ((3^(6*ℓ) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  rw [mul_comm (ℓ + 127 - j) 6, mul_comm ℓ 6]
  exact hq

end CollatzConjecture.TriplingSparseForwardCutoff
