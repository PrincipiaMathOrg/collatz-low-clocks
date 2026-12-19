import Collatz.Community.Ledger.AffinePairCover
import Collatz.Community.Ledger.DyadicLiftTowerRenormalize

/-!
# Meetings on arithmetic progressions: two arms with different powers of three

This strengthens `AffinePairCover.no_finite_cover` from dyadic classes to arithmetic
progressions of any modulus. Let two arms `f, g` become `A + 3^p s` after `E₁` steps and
`B + 3^q s` after `E₂` steps on the ball `h₀ + 2^D s`, with `p ≠ q`. A `Cell` is a progression
`res + m t` (`m ≥ 1`, `t ≥ low`) with clocks `i, j`. It meets when `T^i f = T^j g` on it.

* `no_finite_cover`: for every finite list of meeting cells, some class `h (mod 2^M)` inside
  the ball contains no point of any listed progression. Only the clocks enter `M`, not the
  moduli.
* `odd_modulus`: the arms meet on no progression whose modulus is odd, `m = 1` included.
  A meeting needs a dyadic class.
* `lift`: a meeting of the tower-core pair at level `M` on `U = 8^k (res + m t)` is a meeting
  at level `M + k` on the progression `9^k res + 9^k m t`, at the same clocks
  (`DyadicLiftTowerRenormalize.renorm_left`, `renorm_right`).
* `tower_cover`: at every level `M ≠ 2`, finitely many meeting progressions never cover the
  odd `U`. By `lift` this includes meetings brought up from lower levels through
  `DyadicLiftTowerRenormalize.compare_iff`.
* `line_cover`: the pair `(w, 9w+2)`, `w = 638 + 729 q`, of `PowerHeightReduction.line_iff`.

A meeting transfers every shortcut-invariant label along its progression. These theorems
say that such meetings alone never settle the comparisons for all parameters. They say nothing
about the labels on the points that are left.
-/

namespace CollatzConjecture.AffineProgressionCover

open Function
open AffinePairCover (branch odd_three_pow)
open DyadicLiftTowerRenormalize (pairL pairR renorm_left renorm_right)

/-- **Slopes.** If `A + 3^p m s = T^d (B + 3^q m s)` for all `s ≥ s₀` with `m ≥ 1`, then
`p = q`. -/
theorem no_meet {A B p q d s₀ m : ℕ} (hm : 0 < m) (hpq : p ≠ q)
    (h : ∀ s, s₀ ≤ s → A + 3 ^ p * m * s = shortcutStep^[d] (B + 3 ^ q * m * s)) : False := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e₀ := h s₀ le_rfl
    have e₁ := h (s₀ + 1) (by omega)
    simp only [iterate_zero, id_eq] at e₀ e₁
    have a₁ : A + 3 ^ p * m * (s₀ + 1) = A + 3 ^ p * m * s₀ + 3 ^ p * m := by ring
    have b₁ : B + 3 ^ q * m * (s₀ + 1) = B + 3 ^ q * m * s₀ + 3 ^ q * m := by ring
    have k : 3 ^ p * m = 3 ^ q * m := by omega
    exact hpq (Nat.pow_right_injective (by norm_num : 2 ≤ 3) (Nat.eq_of_mul_eq_mul_right hm k))
  · have e : ∀ u, A + 3 ^ p * m * (s₀ + 2 ^ d * u) =
        shortcutStep^[d] (B + 3 ^ q * m * s₀) +
          3 ^ shortcutOddCount d (B + 3 ^ q * m * s₀) * (3 ^ q * m * u) := by
      intro u
      rw [h _ (by omega),
        show B + 3 ^ q * m * (s₀ + 2 ^ d * u) = (B + 3 ^ q * m * s₀) + 2 ^ d * (3 ^ q * m * u) by
          ring,
        shortcutIterate_add_two_pow_mul]
    have e₀ := e 0
    have e₁ := e 1
    simp only [mul_zero, add_zero, mul_one] at e₀ e₁
    have a₁ : A + 3 ^ p * m * (s₀ + 2 ^ d) = A + 3 ^ p * m * s₀ + 3 ^ p * m * 2 ^ d := by ring
    have key : 3 ^ p * m * 2 ^ d =
        3 ^ shortcutOddCount d (B + 3 ^ q * m * s₀) * (3 ^ q * m) := by omega
    have key₂ : (3 ^ p * 2 ^ d) * m =
        (3 ^ shortcutOddCount d (B + 3 ^ q * m * s₀) * 3 ^ q) * m := by
      rw [show (3 ^ p * 2 ^ d) * m = 3 ^ p * m * 2 ^ d by ring, key]
      ring
    have key₃ := Nat.eq_of_mul_eq_mul_right hm key₂
    have ev : (3 ^ p * 2 ^ d) % 2 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [show 3 ^ p * 2 ^ (k + 1) = 2 * (3 ^ p * 2 ^ k) by ring]
      omega
    have od : (3 ^ shortcutOddCount d (B + 3 ^ q * m * s₀) * 3 ^ q) % 2 = 1 := by
      rw [Nat.mul_mod, odd_three_pow, odd_three_pow]
    omega

/-- A progression `res + modulus * t` with `t ≥ low`, with clocks `i` on the first arm and
`j` on the second. -/
structure Cell where
  res : ℕ
  modulus : ℕ
  i : ℕ
  j : ℕ
  low : ℕ

/-- The two arms meet on the progression: `T^i (f x) = T^j (g x)` for every
`x = res + modulus * t` with `t ≥ low`, and the modulus is positive. -/
def Cell.Meets (f g : ℕ → ℕ) (c : Cell) : Prop :=
  0 < c.modulus ∧ ∀ t, c.low ≤ t → shortcutStep^[c.i] (f (c.res + c.modulus * t)) =
    shortcutStep^[c.j] (g (c.res + c.modulus * t))

/-- A common bound for the clocks of a list of cells. -/
def clocks : List Cell → ℕ
  | [] => 0
  | c :: l => c.i + c.j + clocks l

theorem le_clocks {l : List Cell} {c : Cell} (h : c ∈ l) : c.i + c.j ≤ clocks l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [clocks]
      omega
    · have := ih h
      simp only [clocks]
      omega

/-- **No finite cover by meeting progressions.** Suppose that on the ball `h₀ + 2^D s` the
first arm is `A + 3^p s` after `E₁` steps and the second arm is `B + 3^q s` after `E₂` steps,
with `p ≠ q`. Then for every finite list of meeting progressions there is a class
`h (mod 2^M)` inside the ball that contains no point of any listed progression. -/
theorem no_finite_cover {f g : ℕ → ℕ} {h₀ D E₁ E₂ A B p q : ℕ} (hpq : p ≠ q)
    (hf : ∀ s, shortcutStep^[E₁] (f (h₀ + 2 ^ D * s)) = A + 3 ^ p * s)
    (hg : ∀ s, shortcutStep^[E₂] (g (h₀ + 2 ^ D * s)) = B + 3 ^ q * s)
    (cells : List Cell) (hc : ∀ c ∈ cells, c.Meets f g) :
    ∃ h M, D ≤ M ∧ h % 2 ^ D = h₀ % 2 ^ D ∧
      ∀ c ∈ cells, ∀ s, (h + 2 ^ M * s) % c.modulus ≠ c.res % c.modulus := by
  obtain ⟨r, A', B', p', q', -, hne, h₁, h₂⟩ := branch (clocks cells) A B p q hpq
  refine ⟨h₀ + 2 ^ D * r, D + clocks cells, by omega, Nat.add_mul_mod_self_left _ _ _, ?_⟩
  intro c hcm s hmod
  obtain ⟨hm, hmeet⟩ := hc c hcm
  have hb := le_clocks hcm
  have hx : ∀ u, h₀ + 2 ^ D * (r + 2 ^ clocks cells * (s + c.modulus * u)) =
      (h₀ + 2 ^ D * r + 2 ^ (D + clocks cells) * s) +
        c.modulus * (2 ^ (D + clocks cells) * u) := by
    intro u
    rw [pow_add]
    ring
  have res : ∀ u, (h₀ + 2 ^ D * (r + 2 ^ clocks cells * (s + c.modulus * u))) % c.modulus =
      c.res % c.modulus := by
    intro u
    rw [hx, Nat.add_mul_mod_self_left, hmod]
  have meet : ∀ u, c.res + c.modulus * c.low ≤ u →
      shortcutStep^[c.i] (f (h₀ + 2 ^ D * (r + 2 ^ clocks cells * (s + c.modulus * u)))) =
        shortcutStep^[c.j] (g (h₀ + 2 ^ D * (r + 2 ^ clocks cells * (s + c.modulus * u)))) := by
    intro u hu
    have p₁ : 1 ≤ 2 ^ clocks cells := Nat.one_le_two_pow
    have p₂ : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have a₀ : 1 * u ≤ c.modulus * u := Nat.mul_le_mul_right u hm
    have a₁ : 1 * (s + c.modulus * u) ≤ 2 ^ clocks cells * (s + c.modulus * u) :=
      Nat.mul_le_mul_right _ p₁
    have a₂ : 1 * (r + 2 ^ clocks cells * (s + c.modulus * u)) ≤
        2 ^ D * (r + 2 ^ clocks cells * (s + c.modulus * u)) :=
      Nat.mul_le_mul_right _ p₂
    have hle : c.res ≤ h₀ + 2 ^ D * (r + 2 ^ clocks cells * (s + c.modulus * u)) := by omega
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp (res u).symm
    have e : h₀ + 2 ^ D * (r + 2 ^ clocks cells * (s + c.modulus * u)) =
        c.res + c.modulus * t := by omega
    have hlow : c.modulus * c.low ≤ c.modulus * t := by omega
    rw [e]
    exact hmeet t (Nat.le_of_mul_le_mul_left hlow hm)
  have hL : ∀ u, shortcutStep^[clocks cells + E₁]
      (f (h₀ + 2 ^ D * (r + 2 ^ clocks cells * (s + c.modulus * u)))) =
        A' + 3 ^ p' * (s + c.modulus * u) := by
    intro u
    rw [iterate_add_apply, hf, h₁]
  have hR : ∀ u, shortcutStep^[clocks cells + E₂]
      (g (h₀ + 2 ^ D * (r + 2 ^ clocks cells * (s + c.modulus * u)))) =
        B' + 3 ^ q' * (s + c.modulus * u) := by
    intro u
    rw [iterate_add_apply, hg, h₂]
  have fl : ∀ u, A' + 3 ^ p' * s + 3 ^ p' * c.modulus * u = A' + 3 ^ p' * (s + c.modulus * u) := by
    intro u
    ring
  have fr : ∀ u, B' + 3 ^ q' * s + 3 ^ q' * c.modulus * u = B' + 3 ^ q' * (s + c.modulus * u) := by
    intro u
    ring
  rcases le_total (E₂ + c.i) (E₁ + c.j) with hij | hij
  · apply no_meet hm hne (A := A' + 3 ^ p' * s) (B := B' + 3 ^ q' * s)
      (d := (E₁ + c.j) - (E₂ + c.i)) (s₀ := c.res + c.modulus * c.low)
    intro u hu
    have m := congrArg (shortcutStep^[clocks cells + E₁ - c.i]) (meet u hu)
    rw [← iterate_add_apply, ← iterate_add_apply,
      show clocks cells + E₁ - c.i + c.i = clocks cells + E₁ by omega,
      show clocks cells + E₁ - c.i + c.j =
        ((E₁ + c.j) - (E₂ + c.i)) + (clocks cells + E₂) by omega,
      hL, iterate_add_apply shortcutStep ((E₁ + c.j) - (E₂ + c.i)) (clocks cells + E₂), hR] at m
    rw [fl, fr]
    exact m
  · apply no_meet hm hne.symm (A := B' + 3 ^ q' * s) (B := A' + 3 ^ p' * s)
      (d := (E₂ + c.i) - (E₁ + c.j)) (s₀ := c.res + c.modulus * c.low)
    intro u hu
    have m := congrArg (shortcutStep^[clocks cells + E₂ - c.j]) (meet u hu)
    rw [← iterate_add_apply, ← iterate_add_apply,
      show clocks cells + E₂ - c.j + c.j = clocks cells + E₂ by omega,
      show clocks cells + E₂ - c.j + c.i =
        ((E₂ + c.i) - (E₁ + c.j)) + (clocks cells + E₁) by omega,
      hR, iterate_add_apply shortcutStep ((E₂ + c.i) - (E₁ + c.j)) (clocks cells + E₁), hL] at m
    rw [fl, fr]
    exact m.symm

/-- Every dyadic class `h (mod 2^M)` meets every progression with odd modulus. -/
theorem exists_shift (h M Q res : ℕ) (hQ : Q % 2 = 1) : ∃ s, (h + 2 ^ M * s) % Q = res % Q := by
  have co : Nat.Coprime (2 ^ M) Q :=
    Nat.Coprime.pow_left M (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ))
  obtain ⟨k, hk₁, hk₂⟩ := Nat.chineseRemainder co h res
  have hK₁ : (k + 2 ^ M * (Q * h)) % 2 ^ M = h % 2 ^ M := by
    rw [Nat.add_mul_mod_self_left]
    exact hk₁
  have hK₂ : (k + 2 ^ M * (Q * h)) % Q = res % Q := by
    rw [show 2 ^ M * (Q * h) = Q * (2 ^ M * h) by ring, Nat.add_mul_mod_self_left]
    exact hk₂
  have p₁ : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have p₂ : 1 * h ≤ Q * h := Nat.mul_le_mul_right h (by omega)
  have p₃ : 1 * (Q * h) ≤ 2 ^ M * (Q * h) := Nat.mul_le_mul_right _ p₁
  have hle : h ≤ k + 2 ^ M * (Q * h) := by omega
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hle).mp hK₁.symm
  refine ⟨s, ?_⟩
  rw [show h + 2 ^ M * s = k + 2 ^ M * (Q * h) by omega]
  exact hK₂

/-- **No meeting on an odd modulus.** Under the hypotheses of `no_finite_cover`, the two
arms meet on no progression with odd modulus, the whole of `ℕ` above a cutoff included. -/
theorem odd_modulus {f g : ℕ → ℕ} {h₀ D E₁ E₂ A B p q : ℕ} (hpq : p ≠ q)
    (hf : ∀ s, shortcutStep^[E₁] (f (h₀ + 2 ^ D * s)) = A + 3 ^ p * s)
    (hg : ∀ s, shortcutStep^[E₂] (g (h₀ + 2 ^ D * s)) = B + 3 ^ q * s)
    (c : Cell) (hodd : c.modulus % 2 = 1) : ¬ c.Meets f g := by
  intro hc
  obtain ⟨h, M, -, -, H⟩ := no_finite_cover hpq hf hg [c] (by simpa using hc)
  obtain ⟨s, hs⟩ := exists_shift h M c.modulus c.res hodd
  exact H c (List.mem_singleton_self c) s hs

/-- **Lift between tower levels.** A meeting of the tower-core pair at level `M` on
`U = 8^k (res + m t)` is a meeting at level `M + k` on `9^k res + 9^k m t`, at the same
clocks. -/
theorem lift {M k i j res m low : ℕ} (hm : 0 < m) (hres : 1 ≤ res)
    (h : ∀ t, low ≤ t → shortcutStep^[i] (pairL M (8 ^ k * (res + m * t))) =
      shortcutStep^[j] (pairR (8 ^ k * (res + m * t)))) :
    Cell.Meets (fun U => 3 ^ (M + k) * U - 1) (fun U => 9 * U - 7)
      ⟨9 ^ k * res, 9 ^ k * m, i, j, low⟩ := by
  refine ⟨by positivity, fun t ht => ?_⟩
  have hs : 1 ≤ res + m * t := by omega
  have e := congrArg (shortcutStep^[3 * k]) (h t ht)
  rw [← iterate_add_apply, ← iterate_add_apply, add_comm (3 * k) i, add_comm (3 * k) j,
    iterate_add_apply shortcutStep i (3 * k), iterate_add_apply shortcutStep j (3 * k),
    renorm_left M k _ hs, renorm_right k _ hs] at e
  show shortcutStep^[i] (3 ^ (M + k) * (9 ^ k * res + 9 ^ k * m * t) - 1) =
    shortcutStep^[j] (9 * (9 ^ k * res + 9 ^ k * m * t) - 7)
  rw [show 9 ^ k * res + 9 ^ k * m * t = 9 ^ k * (res + m * t) by ring]
  exact e

/-- **Arms `3^a U - 1` and `3^c U - 7` on odd `U`.** For `c ≥ 2` and `a ≠ c`, no finite list
of meeting progressions covers the odd `U`. -/
theorem minus_cover (a c : ℕ) (hc2 : 2 ≤ c) (hac : a ≠ c) (cells : List Cell)
    (hc : ∀ x ∈ cells, x.Meets (fun U => 3 ^ a * U - 1) (fun U => 3 ^ c * U - 7)) :
    ∃ h M, ∀ s, (h + 2 ^ M * s) % 2 = 1 ∧
      ∀ x ∈ cells, (h + 2 ^ M * s) % x.modulus ≠ x.res % x.modulus := by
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

/-- **The tower-core pair at a fixed level.** For `M ≠ 2`, no finite list of meeting
progressions of `3^M U - 1` and `9U - 7` covers the odd `U`. The list may contain the
progressions that `lift` brings up from lower levels. -/
theorem tower_cover (M : ℕ) (hM : M ≠ 2) (cells : List Cell)
    (hc : ∀ x ∈ cells, x.Meets (fun U => 3 ^ M * U - 1) (fun U => 9 * U - 7)) :
    ∃ h N, ∀ s, (h + 2 ^ N * s) % 2 = 1 ∧
      ∀ x ∈ cells, (h + 2 ^ N * s) % x.modulus ≠ x.res % x.modulus := by
  have e : (fun U : ℕ => 9 * U - 7) = (fun U => 3 ^ 2 * U - 7) := by
    funext U
    norm_num
  rw [e] at hc
  exact minus_cover M 2 le_rfl hM cells hc

/-- **The line pair of `PowerHeightReduction.line_iff`.** With `w = 638 + 729 q`, no finite
list of meeting progressions of `w` and `9w + 2` covers all `q`. -/
theorem line_cover (cells : List Cell)
    (hc : ∀ c ∈ cells, c.Meets (fun q => 638 + 729 * q) (fun q => 9 * (638 + 729 * q) + 2)) :
    ∃ h M, ∀ c ∈ cells, ∀ s, (h + 2 ^ M * s) % c.modulus ≠ c.res % c.modulus := by
  obtain ⟨h, M, -, -, H⟩ := no_finite_cover (h₀ := 0) (D := 0) (E₁ := 0) (E₂ := 0) (A := 638)
    (p := 6) (B := 5744) (q := 8) (by norm_num) (fun s => by simp) (fun s => by simp; ring)
    cells hc
  exact ⟨h, M, H⟩

end CollatzConjecture.AffineProgressionCover

#print axioms CollatzConjecture.AffineProgressionCover.no_meet
#print axioms CollatzConjecture.AffineProgressionCover.no_finite_cover
#print axioms CollatzConjecture.AffineProgressionCover.exists_shift
#print axioms CollatzConjecture.AffineProgressionCover.odd_modulus
#print axioms CollatzConjecture.AffineProgressionCover.lift
#print axioms CollatzConjecture.AffineProgressionCover.minus_cover
#print axioms CollatzConjecture.AffineProgressionCover.tower_cover
#print axioms CollatzConjecture.AffineProgressionCover.line_cover
