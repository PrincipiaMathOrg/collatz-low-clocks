import Mathlib

/-!
# No exact coincidence between a dilated word map and a word map (struct-RAW item 2)

Setting (y = W + 1/3 coordinates). For `h ≥ 1` the one-step map is
`f_h(y) = (3/2^h)·y + 1/3`; for a word `π = [h₁, …, hₙ]` (head outermost)
`ψ_π = f_{h₁} ∘ ⋯ ∘ f_{hₙ}`; the dilation is `A_κ(y) = 4^κ·y`.

* `psi_eq`: closed form `ψ_π(y) = 3^n/2^S · y + d_π/(3·2^S)` with `S = Σ h`, `d_π ∈ ℕ`.
* `rigid`: if `2^x·ψ_π = 2^y·ψ_{π'}` as maps `ℚ → ℚ` (all letters `≥ 1`) then `x = y` and `π = π'`.
* `no_exact_coincidence`: for `κ ≥ 1`, `A_κ ∘ ψ_π ≠ ψ_{π'}` (outer order), for all words.
* `f_comp_dilate`, `psi_concat_comp_dilate`: the inner order has trivial solutions,
  `f_h ∘ A_κ = f_{h−2κ}` for `h > 2κ` (so `ψ_{π·h} ∘ A_κ = ψ_{π·(h−2κ)}`).

Proof of `rigid` (critic-279 item 2): peel the innermost letter. `d_{π·h} = 2^h (d_π + 3^{|π|})`
with `d_π` even, so `d_π + 3^{|π|}` is odd; the 2-adic valuations of the linear and constant
parts force equal length, equal last letter and equal `d`, and the induction ends at `2^x = 2^y`.

Relevance: rules out the exact recurrence `A_κ ∘ ψ_π = ψ_{π'}` (reduced map `T' = id`), i.e. a
linear-growth mechanism for the conductor-`3^k` Syracuse collision energy `J_m(A_κ)`.
Non-identity exact recurrences are not excluded. Mathlib only.
-/

namespace CollatzConjecture.SyracNoExactCoincidence

/-- One step `f_h(y) = (3/2^h) y + 1/3`. -/
def f (h : ℕ) (y : ℚ) : ℚ := 3 / 2 ^ h * y + 1 / 3

/-- `ψ_π = f_{h₁} ∘ ⋯ ∘ f_{hₙ}`, head outermost. -/
def psi : List ℕ → ℚ → ℚ
  | [] => id
  | h :: π => f h ∘ psi π

/-- Dilation `A_κ(y) = 4^κ y`. -/
def A (κ : ℕ) (y : ℚ) : ℚ := 4 ^ κ * y

/-- Numerator of the constant term. -/
def d : List ℕ → ℕ
  | [] => 0
  | h :: π => 3 * d π + 2 ^ (h + π.sum)

theorem psi_eq (π : List ℕ) (y : ℚ) :
    psi π y = 3 ^ π.length / 2 ^ π.sum * y + (d π : ℚ) / (3 * 2 ^ π.sum) := by
  induction π with
  | nil => simp [psi, d]
  | cons h π ih =>
    simp only [psi, Function.comp, ih, f, d, List.sum_cons, List.length_cons]
    push_cast
    field_simp
    ring

theorem d_concat (π : List ℕ) (h : ℕ) : d (π ++ [h]) = 2 ^ h * (d π + 3 ^ π.length) := by
  induction π with
  | nil => simp [d]
  | cons g π ih =>
    simp only [List.cons_append, d, ih, List.sum_append, List.sum_cons, List.sum_nil,
      List.length_cons]
    ring

theorem d_even (π : List ℕ) (hπ : ∀ h ∈ π, 1 ≤ h) : Even (d π) := by
  induction π with
  | nil => simp [d]
  | cons h π ih =>
    simp only [d]
    have h1 : 1 ≤ h := hπ h (by simp)
    refine (Even.mul_left (ih fun g hg => hπ g (by simp [hg])) 3).add ?_
    exact (Nat.even_pow' (by omega)).2 even_two

/-- Uniqueness of `2^a · odd`. -/
theorem two_pow_mul_odd_inj {a b u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b =>
      exfalso
      have : Even (2 ^ 0 * u) := by rw [h, pow_succ]; exact ⟨2 ^ b * v, by ring⟩
      simp [Nat.not_even_iff_odd.2 hu] at this
  | succ a ih =>
    cases b with
    | zero =>
      exfalso
      have : Even (2 ^ 0 * v) := by rw [← h, pow_succ]; exact ⟨2 ^ a * u, by ring⟩
      simp [Nat.not_even_iff_odd.2 hv] at this
    | succ b =>
      have : 2 ^ a * u = 2 ^ b * v := by
        rw [pow_succ, pow_succ] at h
        have : 2 * (2 ^ a * u) = 2 * (2 ^ b * v) := by linarith
        omega
      obtain ⟨h1, h2⟩ := ih this
      exact ⟨by omega, h2⟩

theorem odd_three_pow (n : ℕ) : Odd (3 ^ n) := Odd.pow (by decide)

/-- Integer core: `2^(x+S')·3^n = 2^(y+S)·3^n'` and `2^(x+S')·d = 2^(y+S)·d'` force `x = y`, `π = π'`. -/
theorem rigid_nat (k : ℕ) : ∀ (π π' : List ℕ) (x y : ℕ), π.length = k →
    (∀ h ∈ π, 1 ≤ h) → (∀ h ∈ π', 1 ≤ h) →
    2 ^ (x + π'.sum) * 3 ^ π.length = 2 ^ (y + π.sum) * 3 ^ π'.length →
    2 ^ (x + π'.sum) * d π = 2 ^ (y + π.sum) * d π' → x = y ∧ π = π' := by
  induction k with
  | zero =>
    intro π π' x y hk _ _ h1 _
    have hπ : π = [] := List.eq_nil_of_length_eq_zero hk
    subst hπ
    obtain ⟨he, h3⟩ := two_pow_mul_odd_inj (odd_three_pow _) (odd_three_pow _) h1
    have hl : π'.length = 0 := Nat.pow_right_injective (le_refl 2) (by simpa using h3.symm)
    have : π' = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    simp at he
    exact ⟨he, rfl⟩
  | succ k ih =>
    intro π π' x y hk hπ hπ' h1 h2
    obtain ⟨m, h, rfl⟩ : ∃ m h, π = m ++ [h] := by
      rcases List.eq_nil_or_concat π with h | ⟨m, h, hm⟩
      · subst h; simp at hk
      · exact ⟨m, h, by rw [hm, List.concat_eq_append]⟩
    rcases List.eq_nil_or_concat π' with hnil | ⟨m', h', hm'⟩
    · exfalso
      subst hnil
      obtain ⟨_, h3⟩ := two_pow_mul_odd_inj (odd_three_pow _) (odd_three_pow _) h1
      simp at h3
    · rw [List.concat_eq_append] at hm'
      subst hm'
      simp only [List.length_append, List.length_singleton, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero] at h1 h2 hk
      obtain ⟨hE, h3⟩ := two_pow_mul_odd_inj (odd_three_pow _) (odd_three_pow _) h1
      have hl : m.length = m'.length := by
        have := Nat.pow_right_injective (le_refl 2) (by simpa using h3)
        simpa using this
      rw [d_concat, d_concat, ← hl, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add] at h2
      have hev : Even (d m) := d_even m fun g hg => hπ g (by simp [hg])
      have hev' : Even (d m') := d_even m' fun g hg => hπ' g (by simp [hg])
      obtain ⟨hE2, hc⟩ := two_pow_mul_odd_inj (hev.add_odd (odd_three_pow _))
        (hev'.add_odd (odd_three_pow _)) h2
      have hh : h = h' := by omega
      subst hh
      have hd : d m = d m' := by omega
      obtain ⟨hxy, hm⟩ := ih m m' x y (by omega) (fun g hg => hπ g (by simp [hg]))
        (fun g hg => hπ' g (by simp [hg]))
        (by rw [← hl]; congr 2; omega)
        (by rw [hd]; congr 2; omega)
      exact ⟨hxy, by rw [hm]⟩

/-- Rigidity: `2^x·ψ_π = 2^y·ψ_{π'}` as maps (letters `≥ 1`) forces `x = y` and `π = π'`. -/
theorem rigid (π π' : List ℕ) (hπ : ∀ h ∈ π, 1 ≤ h) (hπ' : ∀ h ∈ π', 1 ≤ h) (x y : ℕ)
    (hEq : ∀ z : ℚ, 2 ^ x * psi π z = 2 ^ y * psi π' z) : x = y ∧ π = π' := by
  have e0 := hEq 0
  have e1 := hEq 1
  simp only [psi_eq, mul_zero, zero_add, mul_one] at e0 e1
  have ea : (2 : ℚ) ^ x * (3 ^ π.length / 2 ^ π.sum) = 2 ^ y * (3 ^ π'.length / 2 ^ π'.sum) := by
    have := e1; rw [mul_add, mul_add, e0] at this; linarith
  apply rigid_nat π.length π π' x y rfl hπ hπ'
  · have : ((2 ^ (x + π'.sum) * 3 ^ π.length : ℕ) : ℚ) = ((2 ^ (y + π.sum) * 3 ^ π'.length : ℕ) : ℚ) := by
      push_cast
      rw [pow_add, pow_add]
      field_simp at ea
      linarith
    exact_mod_cast this
  · have : ((2 ^ (x + π'.sum) * d π : ℕ) : ℚ) = ((2 ^ (y + π.sum) * d π' : ℕ) : ℚ) := by
      push_cast
      rw [pow_add, pow_add]
      field_simp at e0
      linarith
    exact_mod_cast this

/-- struct-RAW item 2 (outer order): for `κ ≥ 1`, `A_κ ∘ ψ_π ≠ ψ_{π'}` for all words with letters `≥ 1`. -/
theorem no_exact_coincidence (κ : ℕ) (hκ : 1 ≤ κ) (π π' : List ℕ) (hπ : ∀ h ∈ π, 1 ≤ h)
    (hπ' : ∀ h ∈ π', 1 ≤ h) : A κ ∘ psi π ≠ psi π' := by
  intro hEq
  have := rigid π π' hπ hπ' (2 * κ) 0 fun z => by
    have := congrFun hEq z
    simp only [Function.comp, A] at this
    rw [pow_mul]; norm_num; exact this
  omega

/-- Inner order has trivial solutions: `f_h ∘ A_κ = f_{h−2κ}` for `2κ ≤ h`. -/
theorem f_comp_dilate (h κ : ℕ) (hh : 2 * κ ≤ h) : f h ∘ A κ = f (h - 2 * κ) := by
  funext y
  simp only [Function.comp, f, A]
  obtain ⟨t, rfl⟩ : ∃ t, h = 2 * κ + t := ⟨h - 2 * κ, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, pow_mul]
  field_simp
  ring

theorem psi_concat (π : List ℕ) (h : ℕ) : psi (π ++ [h]) = psi π ∘ f h := by
  induction π with
  | nil => rfl
  | cons g π ih => simp [psi, ih, Function.comp_assoc]

/-- `ψ_{π·h} ∘ A_κ = ψ_{π·(h−2κ)}` for `2κ < h`: an exact inner coincidence of two words. -/
theorem psi_concat_comp_dilate (π : List ℕ) (h κ : ℕ) (hh : 2 * κ < h) :
    psi (π ++ [h]) ∘ A κ = psi (π ++ [h - 2 * κ]) := by
  rw [psi_concat, psi_concat, Function.comp_assoc, f_comp_dilate h κ hh.le]

end CollatzConjecture.SyracNoExactCoincidence
