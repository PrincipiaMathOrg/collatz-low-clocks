import Mathlib

/-!
# Drop-(P)(D), tau = 1, o < 2: completeness and the actual licence equation

Part lean-b7787b17fbbf (n-a7908ea7f2, setup n-4b343ed185). Companion to the landed
`Tau1SolvabilityIngredients`, `Tau1LowOddCongruences`, `Tau1LowOddFiniteTable`.

The finite table of `Tau1LowOddFiniteTable` lists 10 priced tau=1 types with `o < 2`, but did
not prove that the list is complete, nor that its `alpha81` is the alpha of the licence. Here:

* `complete`: every `(o, v, r, e)` with `o < 2`, `r ≤ 3`, the e-congruences (E) of
  n-4b343ed185 (`r = 1`: e even; `r = 2`: `e ≡ 0 mod 6`; `r = 3`: `e ≡ 6 mod 18`) and
  the tau=1 price `2^(o+v+r+e) < 3^(r+o)` has `e = 0` and `(o, v, r)` among the 8 shapes
  that give the 10 typed words of the table.
* `licence_unsolvable`: for EVERY word `w` over {E = false, O = true} with fewer than two
  odd letters, whose letters match the parities of the actual orbit of `x0 ≡ 8 mod 9`
  (i.e. `x0 = 9c - 1`), with `r ≤ 3`, (E) and the price, and every `q`, `h` and beta term
  `betan` with `3^(r+2+q+o) ∣ 3^r * betan` (the note's `v3(beta) = 2+q+o`), the upper-arm
  landing equation (1) `3^r (alpha + betan + 1) = 2^r (2^e (737 + 2592 h) + 1)` with
  `alpha = run w x0` (the word steps `a ↦ (3a+1)/2`, `a ↦ a/2`) has no solution.
  This is the o<2 part of the note, with no table or script assumed.

Not covered (stated as is): `r ≥ 4` (the note bounds it by a union sum; priced o<2 types do exist there
for large r), `o ≥ 2` (DP sums `S_solv`, explicit hypotheses in the landed slice), tau ≥ 2,
and either row-314 callback.
-/

namespace Tau1LowOddLicence

/-- The e-congruences (E) of n-4b343ed185 for `r ≤ 3` (`r = 0`: no condition). -/
def EC (r e : ℕ) : Prop := (r = 1 → e % 2 = 0) ∧ (r = 2 → e % 6 = 0) ∧ (r = 3 → e % 18 = 6)

instance (r e : ℕ) : Decidable (EC r e) := by unfold EC; infer_instance

theorem priced_bounded {o v r e : ℕ} (ho : o < 2) (hr : r ≤ 3)
    (hp : 2 ^ (o + v + r + e) < 3 ^ (r + o)) : o + v + r + e < 7 := by
  have h1 : 3 ^ (r + o) ≤ 3 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_contra hc
  replace hc : 7 ≤ o + v + r + e := by omega
  have h2 : 2 ^ 7 ≤ 2 ^ (o + v + r + e) := Nat.pow_le_pow_right (by norm_num) hc
  have h3 : (2:ℕ) ^ 7 = 128 := by norm_num
  have h4 : (3:ℕ) ^ 4 = 81 := by norm_num
  omega

/-- The shapes `(o, v, r)`; with the two orders OE, EO of `o = v = 1` they are the 10 types. -/
def table : List (ℕ × ℕ × ℕ) :=
  [(0,0,1), (0,0,2), (0,1,2), (1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2)]

theorem table_bound {o v r : ℕ} (h : (o, v, r) ∈ table) : o + v ≤ 2 := by
  simp only [table, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  omega

theorem complete {o v r e : ℕ} (ho : o < 2) (hr : r ≤ 3) (hE : EC r e)
    (hp : 2 ^ (o + v + r + e) < 3 ^ (r + o)) : e = 0 ∧ (o, v, r) ∈ table := by
  have hb := priced_bounded ho hr hp
  have hv : v < 7 := by omega
  have he : e < 7 := by omega
  unfold EC at hE
  revert hE hp
  interval_cases o <;> interval_cases v <;> interval_cases r <;> interval_cases e <;> decide

/-- One word letter: O (`true`) is `a ↦ (3a+1)/2`, E (`false`) is `a ↦ a/2`. -/
def step (b : Bool) (a : ℤ) : ℤ := if b then (3 * a + 1) / 2 else a / 2

/-- The word applied left to right. -/
def run : List Bool → ℤ → ℤ
  | [], a => a
  | b :: w, a => run w (step b a)

/-- Each letter matches the parity of the current value: the word is the actual parity
word of the orbit. -/
def Consistent : List Bool → ℤ → Prop
  | [], _ => True
  | b :: w, a => a % 2 = (if b then 1 else 0) ∧ Consistent w (step b a)

theorem length_eq (w : List Bool) : w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [List.length_cons, List.count_cons] <;> simp
    all_goals omega

theorem words_le_two (w : List Bool) (h : w.length ≤ 2) :
    w = [] ∨ w = [false] ∨ w = [true] ∨ w = [false, false] ∨ w = [false, true] ∨
      w = [true, false] ∨ w = [true, true] := by
  match w, h with
  | [], _ => simp
  | [a], _ => cases a <;> simp
  | [a, b], _ => cases a <;> cases b <;> simp
  | _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega

/-- **The o<2 upper-arm licence equation is unsolvable** (r ≤ 3, (E), tau = 1). -/
theorem licence_unsolvable (w : List Bool) (x0 : ℤ) (r e q : ℕ) (betan h : ℤ)
    (hx0 : x0 % 9 = 8) (hw : w.count true < 2) (hcons : Consistent w x0)
    (hr : r ≤ 3) (hE : EC r e)
    (hp : 2 ^ (w.length + r + e) < 3 ^ (r + w.count true))
    (hbeta : (3 : ℤ) ^ (r + 2 + q + w.count true) ∣ 3 ^ r * betan)
    (heq : (3 : ℤ) ^ r * (run w x0 + betan + 1) = 2 ^ r * (2 ^ e * (737 + 2592 * h) + 1)) :
    False := by
  have hlen := length_eq w
  have hp' : 2 ^ (w.count true + w.count false + r + e) < 3 ^ (r + w.count true) := by
    rw [← hlen]; exact hp
  obtain ⟨rfl, hmem⟩ := complete hw hr hE hp'
  obtain ⟨k, hk⟩ := (pow_dvd_pow (3 : ℤ)
    (show min 4 (r + 2 + w.count true) ≤ r + 2 + q + w.count true by omega)).trans hbeta
  generalize ho : w.count true = o at hk hmem hw hlen
  generalize hv : w.count false = v at hmem hlen
  have hov := table_bound hmem
  have hl2 : w.length ≤ 2 := by omega
  have hv2 : v ≤ 2 := by omega
  clear hbeta hp hp' hE hlen
  rcases words_le_two w hl2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals interval_cases o <;> interval_cases v <;> interval_cases r
  all_goals first
    | exact absurd ho (by decide)
    | exact absurd hv (by decide)
    | exact absurd hmem (by decide)
    | trivial
    | skip
  all_goals simp only [Consistent, run, step, ↓reduceIte, Bool.false_eq_true, and_true]
    at hcons heq
  all_goals norm_num at hk heq
  all_goals omega

#print axioms complete
#print axioms licence_unsolvable

end Tau1LowOddLicence
