import Collatz.Community.Ledger.ShortcutBasics

/-!
# No finite meeting cover for two arms with different powers of three

Let two arms `f, g : ℕ → ℕ` become affine on a ball: `T^E₁ (f (h₀ + 2^D s)) = A + 3^p s` and
`T^E₂ (g (h₀ + 2^D s)) = B + 3^q s` with `p ≠ q`. Then no finite list of class meetings
`T^i (f x) = T^j (g x)`, each on a class `x ≡ res (mod 2^dep)` above a cutoff, covers the ball
(`no_finite_cover`). The clocks `i, j` of each class are arbitrary: equal or not, and larger or
smaller than its depth. A whole class `h (mod 2^M)` inside the ball avoids every listed class.

* `branch`: at every depth `n` some class `r (mod 2^n)` keeps the two powers of three apart.
  This is `LagRuleAndFiniteCoverObstruction.exists_nondecreasing_gap_branch`, proved again
  here on `ShortcutBasics` so that this module stays small.
* `no_meet`: `A + 3^p s = T^d (B + 3^q s)` cannot hold for all large `s` when `p ≠ q`,
  because the slopes `3^p 2^d` and `3^(o+q)` differ.
* `no_finite_cover`: the general statement. The Row 314 case with equal clocks is
  `LagRuleAndFiniteCoverObstruction.no_finite_classwide_merged_cover`.

`UniversalAffineMerger.universal_dyadic_triadic_open_dense` puts a meeting class inside every
ball. With `no_finite_cover`, meeting classes are dense but finitely many never cover.

Instances:
* `pair_cover`: the pair `(t, 9t+2)` on all `t`.
* `line_cover`: the pair `(w, 9w+2)` with `w = 638 + 729 q` from
  `PowerHeightReduction.line_iff`, on all `q`. A paper form is Lemma 2 of n-d4ac2bc99f.
* `minus_cover`: the arms `3^a U - 1` and `3^c U - 7` on odd `U`, for `c ≥ 2` and `a ≠ c`.
* `tower_cover`: the tower-core pair `(3^M U - 1, 9U - 7)` of `DyadicLiftTowerRenormalize`
  (`pairL M U`, `pairR U`) on odd `U`, for every `M ≠ 2`. `DyadicLiftTowerSync.tower_sync`
  gives one meeting class at each `M`.
* `core_cover`: the two values `3^(3m) s - 1` and `9 · 3^(2m) s - 7` that
  `DyadicLiftTowerCore.tower_core` compares for `w = 2^(3m) s - 1`, on odd `s`, for `m ≠ 2`.

A meeting on a class transfers every shortcut-invariant label along that class. These
theorems show that such meetings alone never settle these comparisons for all parameters.
They say nothing about the labels on the classes that are left.
-/

namespace CollatzConjecture.AffinePairCover

open Function

theorem odd_three_pow (p : ℕ) : 3 ^ p % 2 = 1 := by
  rw [Nat.pow_mod]
  norm_num

/-- One shortcut step on `A + 3^p (b + 2t)` when `A + 3^p b` is even. -/
theorem step_even {A p b : ℕ} (h : (A + 3 ^ p * b) % 2 = 0) (t : ℕ) :
    shortcutStep (A + 3 ^ p * (b + 2 * t)) = (A + 3 ^ p * b) / 2 + 3 ^ p * t := by
  have e : A + 3 ^ p * (b + 2 * t) = (A + 3 ^ p * b) + 2 * (3 ^ p * t) := by ring
  rw [e]
  generalize A + 3 ^ p * b = X at h ⊢
  generalize 3 ^ p * t = Y
  rw [show X + 2 * Y = 2 * (X / 2 + Y) by omega, shortcutStep_two_mul]

/-- One shortcut step on `A + 3^p (b + 2t)` when `A + 3^p b` is odd. -/
theorem step_odd {A p b : ℕ} (h : (A + 3 ^ p * b) % 2 = 1) (t : ℕ) :
    shortcutStep (A + 3 ^ p * (b + 2 * t)) = (3 * ((A + 3 ^ p * b) / 2) + 2) + 3 ^ (p + 1) * t := by
  have e : A + 3 ^ p * (b + 2 * t) = (A + 3 ^ p * b) + 2 * (3 ^ p * t) := by ring
  have e3 : 3 ^ (p + 1) * t = 3 * (3 ^ p * t) := by ring
  rw [e, e3]
  generalize A + 3 ^ p * b = X at h ⊢
  generalize 3 ^ p * t = Y
  rw [show X + 2 * Y = 2 * (X / 2 + Y) + 1 by omega, shortcutStep_two_mul_add_one]
  ring

/-- The form after one step on the class `b (mod 2)`: the power of three goes up by one
exactly when `C + 3^k b` is odd. -/
theorem form (C k b : ℕ) : ∃ C₁ k₁,
    (k₁ = k ∧ (C + 3 ^ k * b) % 2 = 0 ∨ k₁ = k + 1 ∧ (C + 3 ^ k * b) % 2 = 1) ∧
      ∀ t, shortcutStep (C + 3 ^ k * (b + 2 * t)) = C₁ + 3 ^ k₁ * t := by
  rcases Nat.mod_two_eq_zero_or_one (C + 3 ^ k * b) with e | e
  · exact ⟨_, k, .inl ⟨rfl, e⟩, step_even e⟩
  · exact ⟨_, k + 1, .inr ⟨rfl, e⟩, step_odd e⟩

/-- **Branch lemma.** For two forms `A + 3^p s` and `B + 3^q s` with `p ≠ q`, at every depth
`n` some class `r (mod 2^n)` keeps the two powers of three different after `n` steps. -/
theorem branch (n : ℕ) : ∀ A B p q : ℕ, p ≠ q →
    ∃ r A' B' p' q' : ℕ, r < 2 ^ n ∧ p' ≠ q' ∧
      (∀ s, shortcutStep^[n] (A + 3 ^ p * (r + 2 ^ n * s)) = A' + 3 ^ p' * s) ∧
      (∀ s, shortcutStep^[n] (B + 3 ^ q * (r + 2 ^ n * s)) = B' + 3 ^ q' * s) := by
  induction n with
  | zero =>
    intro A B p q h
    exact ⟨0, A, B, p, q, by norm_num, h, fun s => by simp, fun s => by simp⟩
  | succ n ih =>
    intro A B p q h
    have key : ∀ b : ℕ, b < 2 → ∀ A₁ B₁ p₁ q₁ : ℕ, p₁ ≠ q₁ →
        (∀ t, shortcutStep (A + 3 ^ p * (b + 2 * t)) = A₁ + 3 ^ p₁ * t) →
        (∀ t, shortcutStep (B + 3 ^ q * (b + 2 * t)) = B₁ + 3 ^ q₁ * t) →
        ∃ r A' B' p' q' : ℕ, r < 2 ^ (n + 1) ∧ p' ≠ q' ∧
          (∀ s, shortcutStep^[n + 1] (A + 3 ^ p * (r + 2 ^ (n + 1) * s)) = A' + 3 ^ p' * s) ∧
          (∀ s, shortcutStep^[n + 1] (B + 3 ^ q * (r + 2 ^ (n + 1) * s)) = B' + 3 ^ q' * s) := by
      intro b hb A₁ B₁ p₁ q₁ hne hA hB
      obtain ⟨r, A', B', p', q', hr, hne', h₁, h₂⟩ := ih A₁ B₁ p₁ q₁ hne
      have e : ∀ s, b + 2 * r + 2 ^ (n + 1) * s = b + 2 * (r + 2 ^ n * s) := by
        intro s
        rw [pow_succ]
        ring
      refine ⟨b + 2 * r, A', B', p', q', by rw [pow_succ]; omega, hne', fun s => ?_, fun s => ?_⟩
      · rw [iterate_succ_apply, e, hA, h₁]
      · rw [iterate_succ_apply, e, hB, h₂]
    have oA := odd_three_pow p
    have oB := odd_three_pow q
    obtain ⟨A₀, a₀, ha₀, fA₀⟩ := form A p 0
    obtain ⟨A₁, a₁, ha₁, fA₁⟩ := form A p 1
    obtain ⟨B₀, b₀, hb₀, fB₀⟩ := form B q 0
    obtain ⟨B₁, b₁, hb₁, fB₁⟩ := form B q 1
    simp only [mul_zero, add_zero, mul_one] at ha₀ ha₁ hb₀ hb₁
    by_cases c : a₀ ≠ b₀
    · exact key 0 (by norm_num) A₀ B₀ a₀ b₀ c fA₀ fB₀
    · exact key 1 (by norm_num) A₁ B₁ a₁ b₁ (by omega) fA₁ fB₁

/-- **Slopes.** If `A + 3^p s = T^d (B + 3^q s)` for every `s ≥ s₀`, then `p = q`. On a class
`s ≡ s₀ (mod 2^d)` the left slope is `3^p 2^d` and the right slope is a power of three. -/
theorem no_meet {A B p q d s₀ : ℕ} (hpq : p ≠ q)
    (h : ∀ s, s₀ ≤ s → A + 3 ^ p * s = shortcutStep^[d] (B + 3 ^ q * s)) : False := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e₀ := h s₀ le_rfl
    have e₁ := h (s₀ + 1) (by omega)
    simp only [iterate_zero, id_eq] at e₀ e₁
    have a₁ : A + 3 ^ p * (s₀ + 1) = A + 3 ^ p * s₀ + 3 ^ p := by ring
    have b₁ : B + 3 ^ q * (s₀ + 1) = B + 3 ^ q * s₀ + 3 ^ q := by ring
    have : 3 ^ p = 3 ^ q := by omega
    exact hpq (Nat.pow_right_injective (by norm_num : 2 ≤ 3) this)
  · have e : ∀ u, A + 3 ^ p * (s₀ + 2 ^ d * u) =
        shortcutStep^[d] (B + 3 ^ q * s₀) +
          3 ^ shortcutOddCount d (B + 3 ^ q * s₀) * (3 ^ q * u) := by
      intro u
      rw [h _ (by omega),
        show B + 3 ^ q * (s₀ + 2 ^ d * u) = (B + 3 ^ q * s₀) + 2 ^ d * (3 ^ q * u) by ring,
        shortcutIterate_add_two_pow_mul]
    have e₀ := e 0
    have e₁ := e 1
    simp only [mul_zero, add_zero, mul_one] at e₀ e₁
    have a₁ : A + 3 ^ p * (s₀ + 2 ^ d) = A + 3 ^ p * s₀ + 3 ^ p * 2 ^ d := by ring
    have key : 3 ^ p * 2 ^ d = 3 ^ shortcutOddCount d (B + 3 ^ q * s₀) * 3 ^ q := by omega
    have ev : (3 ^ p * 2 ^ d) % 2 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [show 3 ^ p * 2 ^ (k + 1) = 2 * (3 ^ p * 2 ^ k) by ring]
      omega
    have od : (3 ^ shortcutOddCount d (B + 3 ^ q * s₀) * 3 ^ q) % 2 = 1 := by
      rw [Nat.mul_mod, odd_three_pow, odd_three_pow]
    omega

/-- A class `res (mod 2^dep)`, with clocks `i` on the first arm and `j` on the second, and a
cutoff `low` on the class parameter. -/
structure Cell where
  res : ℕ
  dep : ℕ
  i : ℕ
  j : ℕ
  low : ℕ

/-- The two arms meet on the class above its cutoff: `T^i (f x) = T^j (g x)` for every
`x = res + 2^dep t` with `t ≥ low`. -/
def Cell.Meets (f g : ℕ → ℕ) (c : Cell) : Prop :=
  ∀ t, c.low ≤ t → shortcutStep^[c.i] (f (c.res + 2 ^ c.dep * t)) =
    shortcutStep^[c.j] (g (c.res + 2 ^ c.dep * t))

/-- A common bound for the depths and clocks of a list of cells. -/
def bound : List Cell → ℕ
  | [] => 0
  | c :: l => c.dep + c.i + c.j + bound l

theorem le_bound {l : List Cell} {c : Cell} (h : c ∈ l) : c.dep + c.i + c.j ≤ bound l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [bound]
      omega
    · have := ih h
      simp only [bound]
      omega

/-- **No finite meeting cover.** Suppose that on the ball `h₀ + 2^D s` the first arm is
`A + 3^p s` after `E₁` steps and the second arm is `B + 3^q s` after `E₂` steps, with `p ≠ q`.
Then for every finite list of class meetings (any clocks, any cutoffs) there is a class
`h (mod 2^M)` inside the ball that meets none of the listed classes. -/
theorem no_finite_cover {f g : ℕ → ℕ} {h₀ D E₁ E₂ A B p q : ℕ} (hpq : p ≠ q)
    (hf : ∀ s, shortcutStep^[E₁] (f (h₀ + 2 ^ D * s)) = A + 3 ^ p * s)
    (hg : ∀ s, shortcutStep^[E₂] (g (h₀ + 2 ^ D * s)) = B + 3 ^ q * s)
    (cells : List Cell) (hc : ∀ c ∈ cells, c.Meets f g) :
    ∃ h M, D ≤ M ∧ h % 2 ^ D = h₀ % 2 ^ D ∧
      ∀ c ∈ cells, ∀ s, (h + 2 ^ M * s) % 2 ^ c.dep ≠ c.res % 2 ^ c.dep := by
  obtain ⟨r, A', B', p', q', -, hne, h₁, h₂⟩ := branch (bound cells) A B p q hpq
  refine ⟨h₀ + 2 ^ D * r, D + bound cells, by omega, Nat.add_mul_mod_self_left _ _ _, ?_⟩
  intro c hcm s hmod
  have hb := le_bound hcm
  have hx : ∀ u, h₀ + 2 ^ D * (r + 2 ^ bound cells * u) =
      (h₀ + 2 ^ D * r) + 2 ^ (D + bound cells) * u := by
    intro u
    rw [pow_add]
    ring
  obtain ⟨k, hk⟩ : 2 ^ c.dep ∣ 2 ^ (D + bound cells) := Nat.pow_dvd_pow 2 (by omega)
  have base : (h₀ + 2 ^ D * r) % 2 ^ c.dep = c.res % 2 ^ c.dep := by
    rw [← hmod, hk, mul_assoc, Nat.add_mul_mod_self_left]
  have res : ∀ u, (h₀ + 2 ^ D * (r + 2 ^ bound cells * u)) % 2 ^ c.dep = c.res % 2 ^ c.dep := by
    intro u
    rw [hx, hk, mul_assoc, Nat.add_mul_mod_self_left, base]
  have meet : ∀ u, c.res + 2 ^ c.dep * c.low ≤ u →
      shortcutStep^[c.i] (f (h₀ + 2 ^ D * (r + 2 ^ bound cells * u))) =
        shortcutStep^[c.j] (g (h₀ + 2 ^ D * (r + 2 ^ bound cells * u))) := by
    intro u hu
    have p₁ : 1 ≤ 2 ^ bound cells := Nat.one_le_two_pow
    have p₂ : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have a₁ : 1 * u ≤ 2 ^ bound cells * u := Nat.mul_le_mul_right u p₁
    have a₂ : 1 * (r + 2 ^ bound cells * u) ≤ 2 ^ D * (r + 2 ^ bound cells * u) :=
      Nat.mul_le_mul_right _ p₂
    have hle : c.res ≤ h₀ + 2 ^ D * (r + 2 ^ bound cells * u) := by omega
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp (res u).symm
    have e : h₀ + 2 ^ D * (r + 2 ^ bound cells * u) = c.res + 2 ^ c.dep * t := by omega
    have hlow : 2 ^ c.dep * c.low ≤ 2 ^ c.dep * t := by omega
    rw [e]
    exact hc c hcm t (Nat.le_of_mul_le_mul_left hlow (Nat.two_pow_pos _))
  have hL : ∀ u, shortcutStep^[bound cells + E₁] (f (h₀ + 2 ^ D * (r + 2 ^ bound cells * u))) =
      A' + 3 ^ p' * u := by
    intro u
    rw [iterate_add_apply, hf, h₁]
  have hR : ∀ u, shortcutStep^[bound cells + E₂] (g (h₀ + 2 ^ D * (r + 2 ^ bound cells * u))) =
      B' + 3 ^ q' * u := by
    intro u
    rw [iterate_add_apply, hg, h₂]
  rcases le_total (E₂ + c.i) (E₁ + c.j) with hij | hij
  · apply no_meet hne (d := (E₁ + c.j) - (E₂ + c.i)) (s₀ := c.res + 2 ^ c.dep * c.low)
    intro u hu
    have m := congrArg (shortcutStep^[bound cells + E₁ - c.i]) (meet u hu)
    rw [← iterate_add_apply, ← iterate_add_apply,
      show bound cells + E₁ - c.i + c.i = bound cells + E₁ by omega,
      show bound cells + E₁ - c.i + c.j = ((E₁ + c.j) - (E₂ + c.i)) + (bound cells + E₂) by omega,
      hL, iterate_add_apply shortcutStep ((E₁ + c.j) - (E₂ + c.i)) (bound cells + E₂), hR] at m
    exact m
  · apply no_meet hne.symm (d := (E₂ + c.i) - (E₁ + c.j)) (s₀ := c.res + 2 ^ c.dep * c.low)
    intro u hu
    have m := congrArg (shortcutStep^[bound cells + E₂ - c.j]) (meet u hu)
    rw [← iterate_add_apply, ← iterate_add_apply,
      show bound cells + E₂ - c.j + c.j = bound cells + E₂ by omega,
      show bound cells + E₂ - c.j + c.i = ((E₂ + c.i) - (E₁ + c.j)) + (bound cells + E₁) by omega,
      hR, iterate_add_apply shortcutStep ((E₂ + c.i) - (E₁ + c.j)) (bound cells + E₁), hL] at m
    exact m.symm

/-- **The pair `(t, 9t+2)`.** No finite list of class meetings covers all `t`. -/
theorem pair_cover (cells : List Cell)
    (hc : ∀ c ∈ cells, c.Meets (fun t => t) (fun t => 9 * t + 2)) :
    ∃ h M, ∀ c ∈ cells, ∀ s, (h + 2 ^ M * s) % 2 ^ c.dep ≠ c.res % 2 ^ c.dep := by
  obtain ⟨h, M, -, -, H⟩ := no_finite_cover (h₀ := 0) (D := 0) (E₁ := 0) (E₂ := 0) (A := 0)
    (p := 0) (B := 2) (q := 2) (by norm_num) (fun s => by simp) (fun s => by simp; ring) cells hc
  exact ⟨h, M, H⟩

/-- **The line pair of `PowerHeightReduction.line_iff`.** With `w = 638 + 729 q`, no finite
list of class meetings of `w` and `9w + 2` covers all `q`. -/
theorem line_cover (cells : List Cell)
    (hc : ∀ c ∈ cells, c.Meets (fun q => 638 + 729 * q) (fun q => 9 * (638 + 729 * q) + 2)) :
    ∃ h M, ∀ c ∈ cells, ∀ s, (h + 2 ^ M * s) % 2 ^ c.dep ≠ c.res % 2 ^ c.dep := by
  obtain ⟨h, M, -, -, H⟩ := no_finite_cover (h₀ := 0) (D := 0) (E₁ := 0) (E₂ := 0) (A := 638)
    (p := 6) (B := 5744) (q := 8) (by norm_num) (fun s => by simp) (fun s => by simp; ring)
    cells hc
  exact ⟨h, M, H⟩

/-- **Arms `3^a U - 1` and `3^c U - 7` on odd `U`.** For `c ≥ 2` and `a ≠ c`, no finite list
of class meetings covers the odd `U`: some class `h (mod 2^M)` of odd numbers is missed. -/
theorem minus_cover (a c : ℕ) (hc2 : 2 ≤ c) (hac : a ≠ c) (cells : List Cell)
    (hc : ∀ x ∈ cells, x.Meets (fun U => 3 ^ a * U - 1) (fun U => 3 ^ c * U - 7)) :
    ∃ h M, ∀ s, (h + 2 ^ M * s) % 2 = 1 ∧
      ∀ x ∈ cells, (h + 2 ^ M * s) % 2 ^ x.dep ≠ x.res % 2 ^ x.dep := by
  have hf : ∀ s, shortcutStep^[1] ((fun U => 3 ^ a * U - 1) (1 + 2 ^ 1 * s)) =
      (3 ^ a - 1) / 2 + 3 ^ a * s := by
    intro s
    have ha := odd_three_pow a
    have e₁ : 3 ^ a * (1 + 2 ^ 1 * s) = 3 ^ a + 2 * (3 ^ a * s) := by ring
    have e : 3 ^ a * (1 + 2 ^ 1 * s) - 1 = 2 * ((3 ^ a - 1) / 2 + 3 ^ a * s) := by
      rw [e₁]
      generalize 3 ^ a * s = Y
      generalize 3 ^ a = X at ha ⊢
      omega
    rw [iterate_one]
    show shortcutStep (3 ^ a * (1 + 2 ^ 1 * s) - 1) = _
    rw [e, shortcutStep_two_mul]
  have hg : ∀ s, shortcutStep^[1] ((fun U => 3 ^ c * U - 7) (1 + 2 ^ 1 * s)) =
      (3 ^ c - 7) / 2 + 3 ^ c * s := by
    intro s
    have hc' := odd_three_pow c
    have h9 : 9 ≤ 3 ^ c := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) hc2
    have e₁ : 3 ^ c * (1 + 2 ^ 1 * s) = 3 ^ c + 2 * (3 ^ c * s) := by ring
    have e : 3 ^ c * (1 + 2 ^ 1 * s) - 7 = 2 * ((3 ^ c - 7) / 2 + 3 ^ c * s) := by
      rw [e₁]
      generalize 3 ^ c * s = Y
      generalize 3 ^ c = X at hc' h9 ⊢
      omega
    rw [iterate_one]
    show shortcutStep (3 ^ c * (1 + 2 ^ 1 * s) - 7) = _
    rw [e, shortcutStep_two_mul]
  obtain ⟨h, M, hM, hh, H⟩ := no_finite_cover (h₀ := 1) (D := 1) hac hf hg cells hc
  refine ⟨h, M, fun s => ⟨?_, fun x hx => H x hx s⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  rw [show h + 2 ^ (k + 1) * s = h + 2 * (2 ^ k * s) by ring, Nat.add_mul_mod_self_left]
  simpa using hh

/-- **The tower-core pair of `DyadicLiftTowerRenormalize`.** For `M ≠ 2`, no finite list of
class meetings of `pairL M U = 3^M U - 1` and `pairR U = 9U - 7` covers the odd `U`. -/
theorem tower_cover (M : ℕ) (hM : M ≠ 2) (cells : List Cell)
    (hc : ∀ x ∈ cells, x.Meets (fun U => 3 ^ M * U - 1) (fun U => 9 * U - 7)) :
    ∃ h N, ∀ s, (h + 2 ^ N * s) % 2 = 1 ∧
      ∀ x ∈ cells, (h + 2 ^ N * s) % 2 ^ x.dep ≠ x.res % 2 ^ x.dep := by
  have e : (fun U : ℕ => 9 * U - 7) = (fun U => 3 ^ 2 * U - 7) := by
    funext U
    norm_num
  rw [e] at hc
  exact minus_cover M 2 le_rfl hM cells hc

/-- **The tower core of `DyadicLiftTowerCore`.** For `w = 2^(3m) s - 1` the two compared
values are `3^(3m) s - 1` and `9 · 3^(2m) s - 7` (`DyadicLiftTowerCore.tower_core`). For
`m ≠ 2`, no finite list of class meetings of these two arms covers the odd `s`. -/
theorem core_cover (m : ℕ) (hm : m ≠ 2) (cells : List Cell)
    (hc : ∀ x ∈ cells, x.Meets (fun s => 3 ^ (3 * m) * s - 1) (fun s => 9 * 3 ^ (2 * m) * s - 7)) :
    ∃ h N, ∀ s, (h + 2 ^ N * s) % 2 = 1 ∧
      ∀ x ∈ cells, (h + 2 ^ N * s) % 2 ^ x.dep ≠ x.res % 2 ^ x.dep := by
  have e : (fun s : ℕ => 9 * 3 ^ (2 * m) * s - 7) = (fun s => 3 ^ (2 * m + 2) * s - 7) := by
    funext s
    rw [pow_add]
    ring_nf
  rw [e] at hc
  exact minus_cover (3 * m) (2 * m + 2) (by omega) (by omega) cells hc

end CollatzConjecture.AffinePairCover

#print axioms CollatzConjecture.AffinePairCover.branch
#print axioms CollatzConjecture.AffinePairCover.no_meet
#print axioms CollatzConjecture.AffinePairCover.no_finite_cover
#print axioms CollatzConjecture.AffinePairCover.pair_cover
#print axioms CollatzConjecture.AffinePairCover.line_cover
#print axioms CollatzConjecture.AffinePairCover.minus_cover
#print axioms CollatzConjecture.AffinePairCover.tower_cover
#print axioms CollatzConjecture.AffinePairCover.core_cover
