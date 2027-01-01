import Collatz.Community.Ledger.ShortcutBasics

/-!
# Doors: the predecessors of `y` along a parity word are one residue class mod `3^d`

Notation of mergers-direct §2. `T = shortcutStep`. A *word* is `u : List Bool`, read forward from
the start: letter `i` is `true` when the `i`-th iterate is odd. `e = u.length`, `d = dOf u` is the
number of `true` letters, and

  `sOf u = ∑_{i : u_i = true} 3^(#true letters after i) * 2^i`

(recursively `sOf (true :: u) = 3^(dOf u) + 2 sOf u`, `sOf (false :: u) = 2 sOf u`), so that on the
cylinder of `u`, `2^e T^e m = 3^d m + s_u` (`affine`). This is the brief's
`c_w = ∑ 3^(k-1-i) 2^(q_i)` with `q_i` the position of the `i`-th odd letter.

* `affine`: `2^e T^[e] m = 3^d m + s_u` for `u = parityWord e m`.
* **Lemma D0** (`door_iff`): for `y ≥ 1`,
  `3^d ∣ 2^e y - s_u` (in `ℤ`) ⟺ `∃ m ≥ 1, parityWord e m = u ∧ T^[e] m = y`;
  the predecessor is then unique, `3^d m + s_u = 2^e y` (`door_unique`).
* **Theorem D′** (`classMin_iff_doors`): `n ≥ 1` is the least positive element of its meeting
  class iff for every `j` and every word `u`, every natural `m` with
  `3^d m + s_u = 2^e T^[j] n` satisfies `n ≤ m`.
-/

namespace CollatzConjecture
namespace MergerDoors

open Function

/-- The parity word of length `e` of `m`, first letter first. -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | e + 1, m => (m % 2 == 1) :: parityWord e (shortcutStep m)

/-- Number of odd letters. -/
def dOf : List Bool → ℕ
  | [] => 0
  | b :: u => (if b then 1 else 0) + dOf u

/-- The affine constant `s_u`. -/
def sOf : List Bool → ℕ
  | [] => 0
  | true :: u => 3 ^ dOf u + 2 * sOf u
  | false :: u => 2 * sOf u

theorem length_parityWord (e m : ℕ) : (parityWord e m).length = e := by
  induction e generalizing m with
  | zero => rfl
  | succ e ih => simp [parityWord, ih]

theorem dOf_eq_count (u : List Bool) : dOf u = u.count true := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [dOf, ih]; omega

/-- The affine form of `e` steps on the cylinder of the word: `2^e T^e m = 3^d m + s_u`. -/
theorem affine (e m : ℕ) :
    2 ^ e * shortcutStep^[e] m = 3 ^ dOf (parityWord e m) * m + sOf (parityWord e m) := by
  induction e generalizing m with
  | zero => simp [parityWord, dOf, sOf]
  | succ e ih =>
    rw [iterate_succ_apply, pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc, ih]
    have h2 := two_mul_shortcutStep m
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have hb : (m % 2 == 1) = false := by simp [h]
      simp only [parityWord, hb, dOf, sOf]
      rw [h] at h2; simp only [ite_true] at h2
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      calc 2 * (3 ^ dOf (parityWord e (shortcutStep m)) * shortcutStep m +
            sOf (parityWord e (shortcutStep m)))
          = 3 ^ dOf (parityWord e (shortcutStep m)) * (2 * shortcutStep m) +
            2 * sOf (parityWord e (shortcutStep m)) := by ring
        _ = _ := by rw [h2]
    · have hb : (m % 2 == 1) = true := by simp [h]
      simp only [parityWord, hb, dOf, sOf]
      rw [h] at h2; simp only [show (1 = 0) = False by decide, ite_false] at h2
      simp only [ite_true]
      calc 2 * (3 ^ dOf (parityWord e (shortcutStep m)) * shortcutStep m +
            sOf (parityWord e (shortcutStep m)))
          = 3 ^ dOf (parityWord e (shortcutStep m)) * (2 * shortcutStep m) +
            2 * sOf (parityWord e (shortcutStep m)) := by ring
        _ = _ := by rw [h2]; ring

private theorem coprime_three_pow_two (d : ℕ) : IsCoprime ((3 : ℤ) ^ d) 2 :=
  IsCoprime.pow_left ⟨1, -1, by norm_num⟩

/-- Backward construction: a congruence gives a positive predecessor with the given word. -/
theorem exists_of_dvd (u : List Bool) :
    ∀ y : ℕ, 1 ≤ y → ((3 : ℤ) ^ dOf u ∣ 2 ^ u.length * (y : ℤ) - sOf u) →
      ∃ m, 1 ≤ m ∧ parityWord u.length m = u ∧ shortcutStep^[u.length] m = y := by
  induction u with
  | nil => intro y hy _; exact ⟨y, hy, rfl, rfl⟩
  | cons b u ih =>
    intro y hy hd
    obtain ⟨k, hk⟩ := hd
    -- reduce to the tail condition
    have tail : (3 : ℤ) ^ dOf u ∣ 2 ^ u.length * (y : ℤ) - sOf u := by
      apply (coprime_three_pow_two (dOf u)).dvd_of_dvd_mul_right
      cases b
      · refine ⟨k, ?_⟩
        simp only [dOf, sOf, List.length_cons, Bool.false_eq_true, ite_false, Nat.zero_add,
          pow_succ] at hk
        push_cast at hk
        linear_combination hk
      · refine ⟨3 * k + 1, ?_⟩
        simp only [dOf, sOf, List.length_cons, ite_true, pow_succ] at hk
        rw [show 1 + dOf u = dOf u + 1 by ring, pow_succ] at hk
        push_cast at hk
        linear_combination hk
    obtain ⟨m', hm'1, hw, hT⟩ := ih y hy tail
    have aff := affine u.length m'
    rw [hw, hT] at aff
    cases b
    · refine ⟨2 * m', by omega, ?_, ?_⟩
      · simp only [List.length_cons, parityWord, shortcutStep_two_mul, hw]
        simp
      · rw [List.length_cons, iterate_succ_apply, shortcutStep_two_mul, hT]
    · -- here `2 m' = 3k + 1`
      simp only [dOf, sOf, List.length_cons, ite_true, pow_succ] at hk
      rw [show 1 + dOf u = dOf u + 1 by ring, pow_succ] at hk
      have aff' : (2 : ℤ) ^ u.length * y = 3 ^ dOf u * m' + sOf u := by exact_mod_cast aff
      have h3 : (3 : ℤ) ^ dOf u * (2 * m') = 3 ^ dOf u * (3 * k + 1) := by
        push_cast at hk
        linear_combination hk - 2 * aff'
      have hpos : (3 : ℤ) ^ dOf u ≠ 0 := pow_ne_zero _ (by norm_num)
      have h4 : (2 : ℤ) * m' = 3 * k + 1 := mul_left_cancel₀ hpos h3
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
      have h5 : 2 * m' = 3 * m + 1 := by exact_mod_cast h4
      have hodd : m % 2 = 1 := by omega
      have hstep : shortcutStep m = m' := by
        rw [shortcutStep_of_mod_two_eq_one hodd]; omega
      refine ⟨m, by omega, ?_, ?_⟩
      · simp only [List.length_cons, parityWord, hstep, hw, hodd]
        simp
      · rw [List.length_cons, iterate_succ_apply, hstep, hT]

/-- **Lemma D0.** For `y ≥ 1` and a word `u` (length `e`, `d` odd letters), `y` has a predecessor
along `u` iff `2^e y ≡ s_u (mod 3^d)`. -/
theorem door_iff (u : List Bool) {y : ℕ} (hy : 1 ≤ y) :
    ((3 : ℤ) ^ dOf u ∣ 2 ^ u.length * (y : ℤ) - sOf u) ↔
      ∃ m, 1 ≤ m ∧ parityWord u.length m = u ∧ shortcutStep^[u.length] m = y := by
  refine ⟨exists_of_dvd u y hy, ?_⟩
  rintro ⟨m, -, hw, hT⟩
  have aff := affine u.length m
  rw [hw, hT] at aff
  refine ⟨m, ?_⟩
  have : ((2 ^ u.length * y : ℕ) : ℤ) = ((3 ^ dOf u * m + sOf u : ℕ) : ℤ) := by rw [aff]
  push_cast at this
  linear_combination this

/-- The predecessor along a word is the explicit `m = (2^e y - s_u) / 3^d`. -/
theorem door_unique {u : List Bool} {m y : ℕ} (hw : parityWord u.length m = u)
    (hT : shortcutStep^[u.length] m = y) : 3 ^ dOf u * m + sOf u = 2 ^ u.length * y := by
  have aff := affine u.length m
  rw [hw, hT] at aff
  exact aff.symm

/-- A natural solution of the door equation is a genuine predecessor along the word. -/
theorem door_of_eq {u : List Bool} {m y : ℕ} (hy : 1 ≤ y)
    (h : 3 ^ dOf u * m + sOf u = 2 ^ u.length * y) :
    1 ≤ m ∧ parityWord u.length m = u ∧ shortcutStep^[u.length] m = y := by
  have hd : (3 : ℤ) ^ dOf u ∣ 2 ^ u.length * (y : ℤ) - sOf u :=
    ⟨m, by
      have : ((3 ^ dOf u * m + sOf u : ℕ) : ℤ) = ((2 ^ u.length * y : ℕ) : ℤ) := by rw [h]
      push_cast at this
      linear_combination -this⟩
  obtain ⟨m', hm'1, hw, hT⟩ := (door_iff u hy).mp hd
  have e := door_unique hw hT
  have : 3 ^ dOf u * m = 3 ^ dOf u * m' := by omega
  have hm : m = m' := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) _) this
  subst hm
  exact ⟨hm'1, hw, hT⟩

/-- **Theorem D′.** `n ≥ 1` is the least positive element of its class iff every door image of
every orbit point `T^[j] n` is at least `n`. -/
theorem classMin_iff_doors {n : ℕ} (hn : 1 ≤ n) :
    (∀ x, 1 ≤ x → ShortcutMeets n x → n ≤ x) ↔
      ∀ (j : ℕ) (u : List Bool) (m : ℕ),
        3 ^ dOf u * m + sOf u = 2 ^ u.length * shortcutStep^[j] n → n ≤ m := by
  constructor
  · intro H j u m h
    have hy : 1 ≤ shortcutStep^[j] n := shortcutIterate_pos hn j
    obtain ⟨hm1, -, hT⟩ := door_of_eq hy h
    exact H m hm1 ⟨j, u.length, hT.symm⟩
  · rintro H x hx ⟨j, k, hjk⟩
    apply H j (parityWord k x) x
    rw [length_parityWord]
    have := affine k x
    rw [← hjk] at this
    exact this.symm

/-! ## Small cases, checked by evaluation in the kernel -/

/-- One odd letter: `y` has an odd parent iff `y ≡ 2 (mod 3)`. -/
example : ∀ y < 40, 1 ≤ y →
    ((3 ∣ 2 * y + 2) ↔ ∃ m < 30, parityWord 1 m = [true] ∧ shortcutStep m = y) := by
  decide

/-- `s_u` in closed form on three words: `[1,1] ↦ 3 + 2`, `[0,1] ↦ 2`, `[1,0,1] ↦ 3 + 4`. -/
example : sOf [true, true] = 5 ∧ sOf [false, true] = 2 ∧ sOf [true, false, true] = 7 ∧
    dOf [true, false, true] = 2 := by decide

/-- Word `[1,1]`: `y` has a predecessor along two odd steps iff `4y ≡ 5 (mod 9)`. -/
example : ∀ y < 30, 1 ≤ y →
    ((9 ∣ 4 * y + 4) ↔ ∃ m < 130, parityWord 2 m = [true, true] ∧ shortcutStep^[2] m = y) := by
  decide +kernel

/-- Word `[0,1]`: `4y ≡ 2 (mod 3)`. -/
example : ∀ y < 30, 1 ≤ y →
    ((3 ∣ 4 * y + 1) ↔ ∃ m < 130, parityWord 2 m = [false, true] ∧ shortcutStep^[2] m = y) := by
  decide +kernel

end MergerDoors
end CollatzConjecture

#print axioms CollatzConjecture.MergerDoors.door_iff
#print axioms CollatzConjecture.MergerDoors.classMin_iff_doors
