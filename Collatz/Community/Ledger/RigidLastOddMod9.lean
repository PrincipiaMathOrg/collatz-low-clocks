import Mathlib

/-!
# Rigid last-odd support of `c_W` modulo 9

For a parity word `W` of length `L` with odd steps at positions `i_0 < … < i_(d-1)`, the affine
constant of `T^L` is `c_W = Σ_s 3^(d-1-s) * 2^(i_s)` (n-dd543b0a6c). Here `cW` folds that sum over
the list of odd positions.

* `cW_mod9`: for `d ≥ 2` (a list `l ++ [a, b]`, so `i_(d-2) = a` and `i_last = b`),
  `c_W ≡ 4 * 2^b` (mod 9) when `a ≡ b` (mod 2) and `c_W ≡ 7 * 2^b` (mod 9) otherwise. So `c_W`
  mod 9 always lies in `2^(i_last) * {4, 7}`.
* `support_mem`: `c_W % 9 ∈ support (i_last % 6)`, where
  `support r` is `{4,7}, {5,8}, {1,7}, {2,5}, {1,4}, {2,8}` for `r = 0, …, 5`.
* `support_card`, `support_units`: each support is exactly 2 of the 6 unit classes mod 9.
* `count_off_support`: words with a fixed `i_last % 6` never hit a class outside its support.
* `split_of_two_le`: every position list with `d ≥ 2` has the form `l ++ [a, b]`.

Nothing here is about live localization itself; this is the exact mod-9 rigidity only.
-/

namespace CollatzConjecture.RigidLastOddMod9

/-- `c_W = Σ_s 3^(d-1-s) * 2^(i_s)` for the odd positions `i_0, …, i_(d-1)` of a word. -/
def cW (ps : List ℕ) : ℕ := ps.foldl (fun acc i => 3*acc+2^i) 0

theorem cW_append (l : List ℕ) (i : ℕ) : cW (l ++ [i]) = 3*cW l+2^i := by
  unfold cW
  rw [List.foldl_append]
  rfl

theorem cW_two (l : List ℕ) (a b : ℕ) : cW (l ++ [a, b]) = 9*cW l+3*2^a+2^b := by
  have e : l ++ [a, b] = (l ++ [a]) ++ [b] := by simp
  rw [e,cW_append,cW_append]
  ring

private theorem pow2_mod3 (n : ℕ) : (2^n % 3 = 1 ∧ n % 2 = 0) ∨ (2^n % 3 = 2 ∧ n % 2 = 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    generalize 2^n = X at *
    omega

private theorem pow2_mod9 (n : ℕ) :
    (2^n % 9 = 1 ∧ n % 6 = 0) ∨ (2^n % 9 = 2 ∧ n % 6 = 1) ∨ (2^n % 9 = 4 ∧ n % 6 = 2) ∨
    (2^n % 9 = 8 ∧ n % 6 = 3) ∨ (2^n % 9 = 7 ∧ n % 6 = 4) ∨ (2^n % 9 = 5 ∧ n % 6 = 5) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    generalize 2^n = X at *
    omega

/-- The exact mod-9 value of `c_W` for `d ≥ 2`. -/
theorem cW_mod9 (l : List ℕ) (a b : ℕ) :
    cW (l ++ [a, b]) % 9 = (if a % 2 = b % 2 then 4 else 7) * 2^b % 9 := by
  rw [cW_two]
  have ha := pow2_mod3 a
  have hb := pow2_mod3 b
  generalize cW l = C
  generalize 2^a = X at *
  generalize 2^b = Y at *
  split_ifs with h <;> omega

/-- `c_W` mod 9 lies in `2^(i_last) * {4, 7}`. -/
theorem cW_mod9_mem (l : List ℕ) (a b : ℕ) :
    cW (l ++ [a, b]) % 9 = 4*2^b % 9 ∨ cW (l ++ [a, b]) % 9 = 7*2^b % 9 := by
  rw [cW_mod9]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two classes hit when `i_last ≡ r (mod 6)`. -/
def support (r : ℕ) : Finset ℕ :=
  if r = 0 then {4, 7} else if r = 1 then {5, 8} else if r = 2 then {1, 7} else
  if r = 3 then {2, 5} else if r = 4 then {1, 4} else {2, 8}

theorem support_mem (l : List ℕ) (a b : ℕ) : cW (l ++ [a, b]) % 9 ∈ support (b % 6) := by
  have h := cW_mod9_mem l a b
  have hb := pow2_mod9 b
  generalize cW (l ++ [a, b]) % 9 = r at *
  generalize 2^b = Y at *
  rcases hb with ⟨hY,hr⟩ | ⟨hY,hr⟩ | ⟨hY,hr⟩ | ⟨hY,hr⟩ | ⟨hY,hr⟩ | ⟨hY,hr⟩ <;>
    rw [hr] <;> simp [support] <;> omega

theorem support_card (r : ℕ) (hr : r < 6) : (support r).card = 2 := by
  interval_cases r <;> decide

/-- Each support consists of units mod 9 (classes prime to 3). -/
theorem support_units (r x : ℕ) (hx : x ∈ support r) : x % 3 ≠ 0 ∧ x < 9 := by
  unfold support at hx
  split_ifs at hx <;> simp only [Finset.mem_insert,Finset.mem_singleton] at hx <;> omega

/-- With `i_last % 6` fixed, no word hits a class mod 9 outside the support. -/
theorem count_off_support (F : Finset (List ℕ × ℕ × ℕ)) (r x : ℕ)
    (hF : ∀ w ∈ F, w.2.2 % 6 = r) (hx : x ∉ support r) :
    (F.filter (fun w => cW (w.1 ++ [w.2.1, w.2.2]) % 9 = x)).card = 0 := by
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro w hw h
  apply hx
  rw [← h,← hF w hw]
  exact support_mem _ _ _

/-- Every list of odd positions with `d ≥ 2` ends in `[i_(d-2), i_last]`. -/
theorem split_of_two_le (ps : List ℕ) (h : 2 ≤ ps.length) : ∃ l a b, ps = l ++ [a, b] := by
  have rr : ps = ps.reverse.reverse := (List.reverse_reverse ps).symm
  rcases hr : ps.reverse with _ | ⟨b, _ | ⟨a, l⟩⟩
  · have := congrArg List.length hr
    rw [List.length_reverse] at this
    simp only [List.length_nil] at this
    omega
  · have := congrArg List.length hr
    rw [List.length_reverse] at this
    simp only [List.length_cons,List.length_nil] at this
    omega
  · refine ⟨l.reverse, a, b, ?_⟩
    rw [rr, hr]
    simp

#print axioms cW_mod9
#print axioms support_mem
#print axioms support_card
#print axioms support_units
#print axioms count_off_support
#print axioms split_of_two_le
end CollatzConjecture.RigidLastOddMod9
