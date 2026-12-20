import Mathlib

/-!
# Shortcut cycles in a band: lifts, two-sum distinctness and the counting inequality

A formalization of the combinatorial core of @anton's note n-683328858e ("for each fixed
`R < 6`, only finitely many primitive positive cycles of the shortcut map have
`max x ≤ R min x`"). It does not prove `NoNontrivialCycle`, and it does not use the
Diophantine input of the note (Chudnovsky, arXiv:2611.30820, Corollary 1.2): that input, the
size bounds and the final asymptotics are a later stage.

Odd states of a positive cycle: `2^(e n) x (n+1) = 3 x n + 1`, period `k`, all `e n ≥ 1`.
Put `A i = e 0 + ⋯ + e (i-1)`, `p / q = A k / k` in lowest terms with `3/2 < p/q < 2`, and
`D i = q A i - p i` (this is `q (A_i - iρ)`), rotated so that `0 ≤ D ≤ W`. In the note's
notation `u_i = rr i / q`, `b_i = bb i`, `t = tt j = j p mod q`, `S = W / q`.

* Sturmian facts (`rr`, `bb`): `q bb i + rr i = p + rr (i+1)`, `bb ∈ {1,2}`, a `1` is followed
  by a `2`, and a window of length `n` has at least `((2q - p) n - (q - 1)) / q` ones.
* `rpow_two_div_pair_eq`: `2^(t₁/q) + 2^(t₂/q) = 2^(t₃/q) + 2^(t₄/q)` with all `t < q`
  forces `{t₁, t₂} = {t₃, t₄}` (Eisenstein for `X^q - 2`).
* Counting: words with isolated marked pairs (`card_constrainedWords_mul_le`), the pair counts
  `3` and `7`, and the grouping inequality `card_sq_le_groups`.
* Lifts (`beta`, `ff = 1 + beta`, `yy = ff · x (· + j)`) for the admissible shifts `adm`
  (`j < q`, `t j + W < 2q`): `yy_step` is the note's (1),
  `2^(bb i) y (i+1) = 3 y i + f i`, and `beta_mono_of_bb_one` rules out `(2,1)` at `b = 1`.
* `BandCycle.two_sum`: at any date the sums `y j₁ + y j₂` over unordered pairs of admissible
  shifts are distinct (backward propagation by divisibility by three, then the lap sum).
* `BandCycle.window_eq`: equal difference words on a window of length `L` with `4X < 3^L`
  give equal differences at its end (3-adic coding).
* `BandCycle.card_adm`: there are at least `min q (2q - W)` admissible shifts.
* `BandCycle.band_count`: `N² ≤ G (N + Dc)` for the `N` admissible lifts, where `G` counts
  prefix bit words and `Dc` counts suffix difference words, both with the constraints at the
  dates with `bb = 1`.
-/

namespace CollatzConjecture.CycleBand

/-! ## Sturmian (Beatty) facts -/

/-- `rr p q i = (-(p*i)) mod q`, in `[0, q)`. -/
def rr (p q i : ℕ) : ℕ := (q - p * i % q) % q

/-- `bb p q i = ⌈(i+1)p/q⌉ - ⌈ip/q⌉`, written through `rr`. -/
def bb (p q i : ℕ) : ℕ := (p + rr p q (i + 1) - rr p q i) / q

theorem rr_lt {p q : ℕ} (hq : 0 < q) (i : ℕ) : rr p q i < q := Nat.mod_lt _ hq

theorem dvd_mul_add_rr {p q : ℕ} (hq : 0 < q) (i : ℕ) : q ∣ p * i + rr p q i := by
  unfold rr
  have h1 : p * i % q < q := Nat.mod_lt _ hq
  have h2 := Nat.div_add_mod (p * i) q
  rcases Nat.eq_zero_or_pos (p * i % q) with h | h
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact Nat.dvd_of_mod_eq_zero h
  · rw [Nat.mod_eq_of_lt (by omega : q - p * i % q < q)]
    exact ⟨p * i / q + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

theorem rr_unique {p q i r : ℕ} (hq : 0 < q) (hr : r < q) (h : q ∣ p * i + r) :
    rr p q i = r := by
  have h' := dvd_mul_add_rr (p := p) hq i
  have hm : p * i + rr p q i ≡ p * i + r [MOD q] := by
    unfold Nat.ModEq
    rw [(Nat.dvd_iff_mod_eq_zero).1 h', (Nat.dvd_iff_mod_eq_zero).1 h]
  have := Nat.ModEq.add_left_cancel' (p * i) hm
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt (rr_lt hq i), Nat.mod_eq_of_lt hr] at this

theorem q_mul_bb_add {p q : ℕ} (hq : 0 < q) (i : ℕ) :
    q * bb p q i + rr p q i = p + rr p q (i + 1) := by
  obtain ⟨a, ha⟩ := dvd_mul_add_rr (p := p) hq i
  obtain ⟨b, hb⟩ := dvd_mul_add_rr (p := p) hq (i + 1)
  have r0 := rr_lt (p := p) hq i
  rw [Nat.mul_add, Nat.mul_one] at hb
  have hab : a ≤ b := by
    by_contra hc
    have : q * (b + 1) ≤ q * a := Nat.mul_le_mul_left q (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hs : p + rr p q (i + 1) - rr p q i = q * (b - a) := by
    rw [Nat.mul_sub]
    omega
  unfold bb
  rw [hs, Nat.mul_div_cancel_left _ hq, Nat.mul_sub]
  have : q * a ≤ q * b := Nat.mul_le_mul_left q hab
  omega

theorem rr_add_mul {p q : ℕ} (hq : 0 < q) (i c : ℕ) : rr p q (i + q * c) = rr p q i := by
  apply rr_unique hq (rr_lt hq i)
  have h := dvd_mul_add_rr (p := p) hq i
  have e : p * (i + q * c) + rr p q i = (p * i + rr p q i) + q * (p * c) := by ring
  rw [e]
  exact dvd_add h (dvd_mul_right _ _)

theorem bb_eq_one_or_two {p q : ℕ} (h1 : 3 * q < 2 * p) (h2 : p < 2 * q) (i : ℕ) :
    bb p q i = 1 ∨ bb p q i = 2 := by
  have hq : 0 < q := by omega
  have e := q_mul_bb_add (p := p) hq i
  have r0 := rr_lt (p := p) hq i
  have r1 := rr_lt (p := p) hq (i + 1)
  rcases (by omega : bb p q i = 0 ∨ bb p q i = 1 ∨ bb p q i = 2 ∨ 3 ≤ bb p q i)
    with h | h | h | h
  · rw [h] at e; omega
  · exact Or.inl h
  · exact Or.inr h
  · have : q * 3 ≤ q * bb p q i := Nat.mul_le_mul_left q h
    omega

theorem bb_succ_of_eq_one {p q : ℕ} (h1 : 3 * q < 2 * p) (h2 : p < 2 * q) {i : ℕ}
    (h : bb p q i = 1) : bb p q (i + 1) = 2 := by
  have hq : 0 < q := by omega
  have e1 := q_mul_bb_add (p := p) hq i
  have e2 := q_mul_bb_add (p := p) hq (i + 1)
  have r0 := rr_lt (p := p) hq i
  rcases bb_eq_one_or_two h1 h2 (i + 1) with h' | h'
  · rw [h] at e1; rw [h'] at e2; omega
  · exact h'

theorem q_mul_sum_bb {p q : ℕ} (hq : 0 < q) (a n : ℕ) :
    q * (∑ l ∈ Finset.range n, bb p q (a + l)) + rr p q a = p * n + rr p q (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := q_mul_bb_add (p := p) hq (a + n)
    rw [Finset.sum_range_succ, Nat.mul_add, ← Nat.add_assoc a n 1, Nat.mul_add p n 1,
      Nat.mul_one]
    omega

/-- Lower bound on the number of dates with `bb = 1` in a window of length `n`. -/
theorem ones_lower {p q : ℕ} (h1 : 3 * q < 2 * p) (h2 : p < 2 * q) (a n : ℕ) :
    (2 * q - p) * n ≤ q * ((Finset.range n).filter fun l => bb p q (a + l) = 1).card + (q - 1) := by
  have hq : 0 < q := by omega
  have key := q_mul_sum_bb (p := p) hq a n
  have r1 := rr_lt (p := p) hq (a + n)
  have hsum : (∑ l ∈ Finset.range n, bb p q (a + l)) +
      ((Finset.range n).filter fun l => bb p q (a + l) = 1).card = 2 * n := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => 2)]
    · simp [mul_comm]
    · intro l _
      rcases bb_eq_one_or_two h1 h2 (a + l) with h | h <;> simp [h]
  set S := ∑ l ∈ Finset.range n, bb p q (a + l)
  set O := ((Finset.range n).filter fun l => bb p q (a + l) = 1).card
  zify [h2.le, hq] at *
  nlinarith

/-! ## Independence of the powers `2^(t/q)` -/

section Indep

open Polynomial

/-- `X^q - 2` is irreducible over `ℚ` for `q > 0` (Eisenstein at `2`, then Gauss's lemma). -/
theorem irreducible_X_pow_sub_two_rat {q : ℕ} (hq : 0 < q) :
    Irreducible (X ^ q - C (2 : ℚ)) := by
  have hmon : (X ^ q - C (2 : ℤ)).Monic := monic_X_pow_sub_C 2 hq.ne'
  have hdeg : (X ^ q - C (2 : ℤ)).natDegree = q := by rw [natDegree_X_pow_sub_C]
  have hE : (X ^ q - C (2 : ℤ)).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro n hn
      rw [hdeg] at hn
      rw [Ideal.mem_span_singleton]
      by_cases h0 : n = 0
      · subst h0
        simp [coeff_X_pow, hq.ne]
      · simp [coeff_X_pow, hn.ne, h0]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [coeff_X_pow, hq.ne]
  have hprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  have hirr : Irreducible (X ^ q - C (2 : ℤ)) :=
    hE.irreducible hprime hmon.isPrimitive (by omega)
  have hQ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).1 hirr
  have hmap : map (Int.castRingHom ℚ) (X ^ q - C (2 : ℤ)) = X ^ q - C (2 : ℚ) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    rfl
  rwa [hmap] at hQ

/-- Two-sum distinctness: for exponents below `q`, a sum of two powers `2^(t/q)` determines
the pair of exponents up to order. -/
theorem rpow_two_div_pair_eq {q t₁ t₂ t₃ t₄ : ℕ} (h₁ : t₁ < q) (h₂ : t₂ < q) (h₃ : t₃ < q)
    (h₄ : t₄ < q)
    (h : (2 : ℝ) ^ ((t₁ : ℝ) / q) + (2 : ℝ) ^ ((t₂ : ℝ) / q) =
      (2 : ℝ) ^ ((t₃ : ℝ) / q) + (2 : ℝ) ^ ((t₄ : ℝ) / q)) :
    (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃) := by
  have hq : 0 < q := by omega
  set α : ℝ := (2 : ℝ) ^ ((q : ℝ)⁻¹) with hα
  have hpow : ∀ t : ℕ, (2 : ℝ) ^ ((t : ℝ) / q) = α ^ t := by
    intro t
    rw [hα, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_eq_inv_mul]
  rw [hpow, hpow, hpow, hpow] at h
  have hmin : minpoly ℚ α = X ^ q - C 2 := by
    refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_two_rat hq) ?_
      (monic_X_pow_sub_C _ hq.ne')).symm
    simp [hα, Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 2) hq.ne']
  set p : ℚ[X] := X ^ t₁ + X ^ t₂ - (X ^ t₃ + X ^ t₄) with hp
  have hpα : aeval α p = 0 := by
    simp [hp, h]
  have hpdeg : p.degree < q := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    have a1 : m ≠ t₁ := by omega
    have a2 : m ≠ t₂ := by omega
    have a3 : m ≠ t₃ := by omega
    have a4 : m ≠ t₄ := by omega
    simp [hp, coeff_X_pow, a1, a2, a3, a4]
  have hp0 : p = 0 := by
    by_contra hne
    have := minpoly.degree_le_of_ne_zero ℚ α hne hpα
    rw [hmin, degree_X_pow_sub_C hq] at this
    exact absurd (lt_of_le_of_lt this hpdeg) (lt_irrefl _)
  have key : ∀ m, (if m = t₁ then (1 : ℕ) else 0) + (if m = t₂ then 1 else 0)
      = (if m = t₃ then 1 else 0) + (if m = t₄ then 1 else 0) := by
    intro m
    have := congrArg (fun r : ℚ[X] => r.coeff m) hp0
    simp only [hp, coeff_sub, coeff_add, coeff_X_pow, coeff_zero] at this
    exact_mod_cast (sub_eq_zero.1 this)
  have e1 := key t₁
  have e2 := key t₂
  split_ifs at e1 e2 <;> omega

end Indep

/-! ## Counting words with isolated marked pairs -/

/-- Words of length `n` over `α` whose letters at every marked position `i` (with `i + 1 < n`)
and at `i + 1` are related by `rel`. -/
def constrainedWords {α : Type*} [Fintype α] [DecidableEq α] (rel : α → α → Prop) [DecidableRel rel]
    (mark : ℕ → Prop) [DecidablePred mark] (n : ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun v => ∀ i : Fin n, ∀ h : i.val + 1 < n, mark i.val → rel (v i) (v ⟨i.val + 1, h⟩)

/-- The number of marked positions `l` with `l + 1 < n`. -/
def markCount (mark : ℕ → Prop) [DecidablePred mark] (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun l => l + 1 < n ∧ mark l).card

theorem markCount_zero (mark : ℕ → Prop) [DecidablePred mark] : markCount mark 0 = 0 := by
  simp [markCount]

/-- Splitting off position `0`: the marks shift down by one, and position `0` contributes
exactly when it is marked and `1 < n + 1`. -/
theorem markCount_succ (mark : ℕ → Prop) [DecidablePred mark] (n : ℕ) :
    markCount mark (n + 1) =
      markCount (fun l => mark (l + 1)) n + if 0 < n ∧ mark 0 then 1 else 0 := by
  unfold markCount
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : mark (i + 1) <;> simp [h]
  · by_cases h : mark 0 <;> simp [h]

/-- Splitting off the first letter (no constraint used at position `0`). -/
theorem card_constrainedWords_succ_le {α : Type*} [Fintype α] [DecidableEq α]
    (rel : α → α → Prop) [DecidableRel rel] (mark : ℕ → Prop) [DecidablePred mark] (n : ℕ) :
    (constrainedWords rel mark (n + 1)).card ≤
      Fintype.card α * (constrainedWords rel (fun l => mark (l + 1)) n).card := by
  rw [← Finset.card_univ, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun v : Fin (n + 1) → α => (v 0, Fin.tail v))
  · intro v hv
    simp only [Finset.mem_coe, constrainedWords, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at hv ⊢
    intro i h hm
    have e : (⟨i.val + 1, h⟩ : Fin n).succ = ⟨i.succ.val + 1, by simp; omega⟩ :=
      Fin.ext (by simp)
    have := hv i.succ (by simp; omega) (by simpa using hm)
    simp only [Fin.tail, e]
    exact this
  · intro v _ w _ hvw
    simp only [Prod.mk.injEq] at hvw
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail w, hvw.1, hvw.2]

/-- Splitting off the first two letters when position `0` is marked: the pair `(v 0, v 1)` is
`rel`-related, and the rest is constrained by the marks shifted down by two. -/
theorem card_constrainedWords_two_le {α : Type*} [Fintype α] [DecidableEq α]
    (rel : α → α → Prop) [DecidableRel rel] (mark : ℕ → Prop) [DecidablePred mark] (n : ℕ)
    (h0 : mark 0) :
    (constrainedWords rel mark (n + 2)).card ≤
      (Finset.univ.filter fun pr : α × α => rel pr.1 pr.2).card *
        (constrainedWords rel (fun l => mark (l + 1 + 1)) n).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn
    (fun v : Fin (n + 2) → α => ((v 0, Fin.tail v 0), Fin.tail (Fin.tail v)))
  · intro v hv
    simp only [Finset.mem_coe, constrainedWords, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at hv ⊢
    refine ⟨?_, ?_⟩
    · have := hv 0 (by simp) (by simpa using h0)
      convert this using 2
      simp only [Fin.tail]
      congr 1
    · intro i h hm
      have e : (⟨i.val + 1, h⟩ : Fin n).succ.succ = ⟨i.succ.succ.val + 1, by simp; omega⟩ :=
        Fin.ext (by simp)
      have := hv i.succ.succ (by simp; omega) (by simpa using hm)
      simp only [Fin.tail, e]
      exact this
  · intro v _ w _ hvw
    simp only [Prod.mk.injEq] at hvw
    obtain ⟨⟨h0, h1⟩, h2⟩ := hvw
    have ht : Fin.tail v = Fin.tail w := by
      rw [← Fin.cons_self_tail (Fin.tail v), ← Fin.cons_self_tail (Fin.tail w), h1, h2]
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail w, h0, ht]

/-- Marked positions are isolated, so the pairs `{l, l+1}` are disjoint: the count is a product
over pairs (|rel| choices) and single positions (|α| choices). -/
theorem card_constrainedWords_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    (rel : α → α → Prop) [DecidableRel rel] (mark : ℕ → Prop) [DecidablePred mark]
    (hiso : ∀ l, mark l → ¬ mark (l + 1)) (n : ℕ) :
    (constrainedWords rel mark n).card * Fintype.card α ^ (2 * markCount mark n) ≤
      (Finset.univ.filter fun pr : α × α => rel pr.1 pr.2).card ^ markCount mark n *
        Fintype.card α ^ n := by
  induction n using Nat.strong_induction_on generalizing mark with
  | _ n ih =>
  rcases n with _ | n
  · rw [markCount_zero]
    simp only [mul_zero, pow_zero, mul_one]
    calc (constrainedWords rel mark 0).card ≤ Fintype.card (Fin 0 → α) := Finset.card_le_univ _
      _ = 1 := by simp
  · by_cases hc : 0 < n ∧ mark 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h1 : ¬ mark 1 := hiso 0 hc.2
      have hm : markCount mark (k + 1 + 1) = markCount (fun l => mark (l + 1 + 1)) k + 1 := by
        rw [markCount_succ, ite_eq_left hc, markCount_succ, ite_eq_right (by simp [h1])]
      have hcard := card_constrainedWords_two_le rel mark k hc.2
      have hk := ih k (by omega) (fun l => mark (l + 1 + 1)) (fun l hl => hiso (l + 1 + 1) hl)
      rw [hm]
      set a := Fintype.card α
      set r := (Finset.univ.filter fun pr : α × α => rel pr.1 pr.2).card
      set m := markCount (fun l => mark (l + 1 + 1)) k
      calc (constrainedWords rel mark (k + 1 + 1)).card * a ^ (2 * (m + 1))
          ≤ (r * (constrainedWords rel (fun l => mark (l + 1 + 1)) k).card) * a ^ (2 * (m + 1)) :=
            Nat.mul_le_mul_right _ hcard
        _ = r * a ^ 2 * ((constrainedWords rel (fun l => mark (l + 1 + 1)) k).card * a ^ (2 * m)) := by
            ring
        _ ≤ r * a ^ 2 * (r ^ m * a ^ k) := Nat.mul_le_mul_left _ hk
        _ = r ^ (m + 1) * a ^ (k + 1 + 1) := by ring
    · have hm : markCount mark (n + 1) = markCount (fun l => mark (l + 1)) n := by
        rw [markCount_succ, ite_eq_right hc, add_zero]
      have hcard := card_constrainedWords_succ_le rel mark n
      have hn := ih n (by omega) (fun l => mark (l + 1)) (fun l hl => hiso (l + 1) hl)
      rw [hm]
      set a := Fintype.card α
      set r := (Finset.univ.filter fun pr : α × α => rel pr.1 pr.2).card
      set m := markCount (fun l => mark (l + 1)) n
      calc (constrainedWords rel mark (n + 1)).card * a ^ (2 * m)
          ≤ (a * (constrainedWords rel (fun l => mark (l + 1)) n).card) * a ^ (2 * m) :=
            Nat.mul_le_mul_right _ hcard
        _ = a * ((constrainedWords rel (fun l => mark (l + 1)) n).card * a ^ (2 * m)) := by ring
        _ ≤ a * (r ^ m * a ^ n) := Nat.mul_le_mul_left _ hn
        _ = r ^ m * a ^ (n + 1) := by ring

theorem card_bool_le_pairs :
    (Finset.univ.filter fun pr : Bool × Bool => pr.1 ≤ pr.2).card = 3 := by
  decide

/-- Allowed pairs of differences of two `≤`-pairs of bits, coded in `Fin 3` as `d + 1`. -/
def diffRel (a b : Fin 3) : Prop := ¬ ((a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2))

instance : DecidableRel diffRel := fun a b => by unfold diffRel; infer_instance

theorem card_diffRel_pairs :
    (Finset.univ.filter fun pr : Fin 3 × Fin 3 => diffRel pr.1 pr.2).card = 7 := by
  decide

/-- Grouping (Cauchy–Schwarz) inequality. -/
theorem card_sq_le_groups {ι β γ : Type*} [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
    (S : Finset ι) (pre : ι → β) (suf : ι → ι → γ) (D : Finset γ)
    (hD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pre x = pre y → suf x y ∈ D)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S, x ≠ y → x' ≠ y' → pre x = pre y →
      pre x' = pre y' → suf x y = suf x' y' → x = x' ∧ y = y') :
    S.card ^ 2 ≤ (S.image pre).card * (S.card + D.card) := by
  set T := S.image pre with hT
  set P := (S ×ˢ S).filter (fun p : ι × ι => pre p.1 = pre p.2) with hP
  -- `S` is the disjoint union of the prefix fibres
  have hS : S.card = ∑ g ∈ T, (S.filter fun x => pre x = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem pre hx)
  -- pairs with equal prefix, counted fibre by fibre
  have hPsum : P.card = ∑ g ∈ T, (S.filter fun x => pre x = g).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ι × ι => pre p.1) (t := T)]
    · apply Finset.sum_congr rfl
      intro g _
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨x, y⟩
      simp only [hP, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, rfl⟩
        exact ⟨⟨hx, rfl⟩, hy, hxy.symm⟩
      · rintro ⟨⟨hx, rfl⟩, hy, hyx⟩
        exact ⟨⟨⟨hx, hy⟩, hyx.symm⟩, rfl⟩
    · intro p hp
      simp only [hP, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_image_of_mem pre hp.1.1
  -- diagonal pairs inject into `S`, off-diagonal pairs inject into `D` via `suf`
  have hPle : P.card ≤ S.card + D.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := P) (fun p : ι × ι => p.1 = p.2)]
    apply add_le_add
    · apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        simp only [hP, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1.1
      · intro p hp q hq hpq
        simp only [hP, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
        exact Prod.ext hpq (by rw [← hp.2, ← hq.2]; exact hpq)
    · apply Finset.card_le_card_of_injOn (fun p : ι × ι => suf p.1 p.2)
      · intro p hp
        simp only [hP, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact hD _ hp.1.1.1 _ hp.1.1.2 hp.2 hp.1.2
      · intro p hp q hq hpq
        simp only [hP, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
        obtain ⟨h1, h2⟩ := hinj _ hp.1.1.1 _ hp.1.1.2 _ hq.1.1.1 _ hq.1.1.2 hp.2 hq.2 hp.1.2
          hq.1.2 hpq
        exact Prod.ext h1 h2
  calc S.card ^ 2 = (∑ g ∈ T, (S.filter fun x => pre x = g).card) ^ 2 := by rw [← hS]
    _ ≤ T.card * ∑ g ∈ T, (S.filter fun x => pre x = g).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = T.card * P.card := by rw [hPsum]
    _ ≤ T.card * (S.card + D.card) := Nat.mul_le_mul_left _ hPle

/-! ## The lifts -/
open Finset

/-- Exponent sums `A i = e 0 + ⋯ + e (i-1)`. -/
def A (e : ℕ → ℕ) (i : ℕ) : ℕ := ∑ l ∈ range i, e l

/-- `D i = q A i - p i`: `q` times the deviation of `A i` from `i ρ`, `ρ = p/q`. -/
def D (e : ℕ → ℕ) (p q i : ℕ) : ℤ := (q : ℤ) * A e i - (p : ℤ) * i

/-- The residue `j p mod q` attached to the shift `j`. -/
def tt (p q j : ℕ) : ℕ := j * p % q

/-- The lift bit `β j i = (t j + D (i+j) - rr i)/q`. -/
def beta (e : ℕ → ℕ) (p q j i : ℕ) : ℤ := ((tt p q j : ℤ) + D e p q (i + j) - rr p q i) / q

/-- The lift factor `f = 1 + β = 2^β`. -/
def ff (e : ℕ → ℕ) (p q j i : ℕ) : ℤ := 1 + beta e p q j i

/-- The lifted state `y j i = f j i · x (i + j)`. -/
def yy (x e : ℕ → ℕ) (p q j i : ℕ) : ℤ := ff e p q j i * x (i + j)

theorem A_succ (e : ℕ → ℕ) (i : ℕ) : A e (i + 1) = A e i + e i := by
  simp [A, sum_range_succ]

theorem D_succ (e : ℕ → ℕ) (p q n : ℕ) :
    D e p q (n + 1) = D e p q n + (q : ℤ) * e n - p := by
  simp only [D, A_succ]; push_cast; ring

theorem A_add_period {e : ℕ → ℕ} {k : ℕ} (he : ∀ i, e (i + k) = e i) (i : ℕ) :
    A e (i + k) = A e i + A e k := by
  induction i with
  | zero => simp [A]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega, A_succ, ih, A_succ, he]; ring

theorem D_add_period {e : ℕ → ℕ} {k p q : ℕ} (he : ∀ i, e (i + k) = e i)
    (hpq : p * k = q * A e k) (i : ℕ) : D e p q (i + k) = D e p q i := by
  simp only [D, A_add_period he]
  have : (p : ℤ) * k = q * A e k := by exact_mod_cast hpq
  push_cast; linear_combination -this

theorem num_dvd {e : ℕ → ℕ} {p q : ℕ} (hq : 0 < q) (j i : ℕ) :
    (q : ℤ) ∣ (tt p q j : ℤ) + D e p q (i + j) - rr p q i := by
  have h1 : (q : ℤ) ∣ (j * p : ℤ) - (tt p q j : ℤ) := by
    have := Nat.div_add_mod (j * p) q
    refine ⟨((j * p / q : ℕ) : ℤ), ?_⟩
    simp only [tt]
    have h' : ((j * p : ℕ) : ℤ) = (q : ℤ) * ((j * p / q : ℕ) : ℤ) + ((j * p % q : ℕ) : ℤ) := by
      exact_mod_cast this.symm
    push_cast at h' ⊢; linarith
  have h2 : (q : ℤ) ∣ (p * i : ℤ) + (rr p q i : ℤ) := by exact_mod_cast dvd_mul_add_rr hq i
  have h3 : (tt p q j : ℤ) + D e p q (i + j) - rr p q i =
      (q : ℤ) * A e (i + j) - ((j * p : ℤ) - (tt p q j : ℤ)) - ((p * i : ℤ) + (rr p q i : ℤ)) := by
    simp only [D]; push_cast; ring
  rw [h3]
  exact dvd_sub (dvd_sub (dvd_mul_right _ _) h1) h2

theorem q_mul_beta {e : ℕ → ℕ} {p q : ℕ} (hq : 0 < q) (j i : ℕ) :
    (q : ℤ) * beta e p q j i = (tt p q j : ℤ) + D e p q (i + j) - rr p q i := by
  unfold beta
  exact Int.mul_ediv_cancel' (num_dvd hq j i)

/-- Under `0 ≤ D ≤ W` and `t j + W < 2q`, the lift bit is `0` or `1`. -/
theorem beta_zero_or_one {e : ℕ → ℕ} {p q j : ℕ} {W : ℤ} (hq : 0 < q)
    (hD0 : ∀ n, 0 ≤ D e p q n) (hDW : ∀ n, D e p q n ≤ W)
    (hadm : (tt p q j : ℤ) + W < 2 * q) (i : ℕ) :
    beta e p q j i = 0 ∨ beta e p q j i = 1 := by
  have h := q_mul_beta (e := e) (p := p) hq j i
  have hr : (rr p q i : ℤ) < q := by exact_mod_cast rr_lt hq i
  have hr0 : (0 : ℤ) ≤ rr p q i := by positivity
  have ht0 : (0 : ℤ) ≤ tt p q j := by positivity
  have h0 := hD0 (i + j)
  have h1 := hDW (i + j)
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have lo : -1 < beta e p q j i := by
    by_contra hc; have hc' := not_lt.mp hc; nlinarith
  have hi : beta e p q j i < 2 := by
    by_contra hc; have hc' := not_lt.mp hc; nlinarith
  omega

/-- Exponent form of the lifted step: `bb i + β j (i+1) = e (i+j) + β j i`. -/
theorem bb_add_beta {e : ℕ → ℕ} {p q : ℕ} (hq : 0 < q) (j i : ℕ) :
    (bb p q i : ℤ) + beta e p q j (i + 1) = e (i + j) + beta e p q j i := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  apply mul_left_cancel₀ hqz
  have h1 := q_mul_beta (e := e) (p := p) hq j (i + 1)
  have h2 := q_mul_beta (e := e) (p := p) hq j i
  have h3 : (q : ℤ) * bb p q i + rr p q i = p + rr p q (i + 1) := by
    exact_mod_cast q_mul_bb_add hq i
  have h4 := D_succ e p q (i + j)
  rw [show i + 1 + j = i + j + 1 by omega] at h1
  rw [mul_add, mul_add, h1, h2, h4]
  linarith

/-- At a date with `bb = 1` the bit cannot drop: `(2,1)` is impossible. -/
theorem beta_mono_of_bb_one {e : ℕ → ℕ} {p q : ℕ} (hq : 0 < q) (he : ∀ i, 1 ≤ e i)
    {j i : ℕ} (hb : bb p q i = 1) : beta e p q j i ≤ beta e p q j (i + 1) := by
  have h := bb_add_beta (e := e) (p := p) hq j i
  have := he (i + j)
  rw [hb, Nat.cast_one] at h
  have : (1 : ℤ) ≤ e (i + j) := by exact_mod_cast this
  linarith

/-- The lifted Collatz step `2^(bb i) y j (i+1) = 3 y j i + f j i`. -/
theorem yy_step {x e : ℕ → ℕ} {p q j : ℕ} {W : ℤ} (hq : 0 < q)
    (hD0 : ∀ n, 0 ≤ D e p q n) (hDW : ∀ n, D e p q n ≤ W)
    (hadm : (tt p q j : ℤ) + W < 2 * q)
    (hedge : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) (i : ℕ) :
    (2 : ℤ) ^ bb p q i * yy x e p q j (i + 1) = 3 * yy x e p q j i + ff e p q j i := by
  have hs := bb_add_beta (e := e) (p := p) hq j i
  have hx : (2 : ℤ) ^ e (i + j) * x (i + j + 1) = 3 * x (i + j) + 1 := by
    exact_mod_cast hedge (i + j)
  simp only [yy, ff]
  rw [show i + 1 + j = i + j + 1 by omega]
  rcases beta_zero_or_one hq hD0 hDW hadm i with h0 | h0 <;>
  rcases beta_zero_or_one hq hD0 hDW hadm (i + 1) with h1 | h1 <;>
  rw [h0, h1] at hs ⊢
  · have : bb p q i = e (i + j) := by omega
    rw [this]; linear_combination hx
  · have : bb p q i + 1 = e (i + j) := by omega
    rw [← this] at hx; linear_combination hx
  · have : bb p q i = e (i + j) + 1 := by omega
    rw [this]; linear_combination 2 * hx
  · have : bb p q i = e (i + j) := by omega
    rw [this]; linear_combination 2 * hx

/-- A shifted sum over one period of a `k`-periodic function does not depend on the shift. -/
theorem sum_range_add_of_periodic {g : ℕ → ℝ} {k : ℕ} (hg : ∀ n, g (n + k) = g n) (j : ℕ) :
    ∑ n ∈ range k, g (n + j) = ∑ n ∈ range k, g n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Finset.sum_range_succ (fun n => g (n + j)) k
    have h2 := Finset.sum_range_succ' (fun n => g (n + j)) k
    rw [show k + j = j + k by omega, hg] at h1
    rw [← ih]
    have h3 : ∑ n ∈ range k, g (n + (j + 1)) = ∑ n ∈ range k, g (n + 1 + j) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show n + (j + 1) = n + 1 + j by omega]
    rw [h3]
    simp only [zero_add] at h2
    linarith

/-- Backward propagation: in `2^(c n) J (n+1) = 3 J n + H n` with `|H| ≤ 2`, a zero of `J`
propagates backwards, and `H` vanishes before it. -/
theorem back_zero {J H : ℕ → ℤ} {c : ℕ → ℕ}
    (hrec : ∀ n, (2 : ℤ) ^ c n * J (n + 1) = 3 * J n + H n) (hH : ∀ n, |H n| ≤ 2)
    {n : ℕ} (h : J (n + 1) = 0) : J n = 0 ∧ H n = 0 := by
  have h1 := hrec n
  rw [h, mul_zero] at h1
  have h2 := abs_le.mp (hH n)
  omega

theorem back_zero_all {J H : ℕ → ℤ} {c : ℕ → ℕ}
    (hrec : ∀ n, (2 : ℤ) ^ c n * J (n + 1) = 3 * J n + H n) (hH : ∀ n, |H n| ≤ 2)
    {i : ℕ} (h : J i = 0) : ∀ n, n < i → H n = 0 := by
  have hJ : ∀ d n, n + d = i → J n = 0 := by
    intro d
    induction d with
    | zero => intro n hn; simpa [← hn] using h
    | succ d ih =>
      intro n hn
      exact (back_zero hrec hH (ih (n + 1) (by omega))).1
  intro n hn
  exact (back_zero hrec hH (hJ (i - (n + 1)) (n + 1) (by omega))).2

/-- Unrolling the recurrence over a window on which `H` vanishes. -/
theorem window_mul {J H : ℕ → ℤ} {c : ℕ → ℕ}
    (hrec : ∀ n, (2 : ℤ) ^ c n * J (n + 1) = 3 * J n + H n) (a : ℕ) :
    ∀ L, (∀ l < L, H (a + l) = 0) →
      (2 : ℤ) ^ (∑ l ∈ range L, c (a + l)) * J (a + L) = 3 ^ L * J a := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro hH
    have h1 := ih (fun l hl => hH l (by omega))
    have h2 := hrec (a + L)
    rw [hH L (by omega), add_zero] at h2
    rw [Finset.sum_range_succ, pow_add, show a + (L + 1) = a + L + 1 by omega, mul_assoc, h2,
      pow_succ]
    linear_combination 3 * h1

/-- If `H` vanishes on a window of length `L` and `|J| < 3^L` at its end, then `J` vanishes
there: all the factors `2^(c n)` are units modulo `3^L`. -/
theorem window_zero {J H : ℕ → ℤ} {c : ℕ → ℕ}
    (hrec : ∀ n, (2 : ℤ) ^ c n * J (n + 1) = 3 * J n + H n) (a L : ℕ)
    (hH : ∀ l < L, H (a + l) = 0) (hJ : |J (a + L)| < 3 ^ L) : J (a + L) = 0 := by
  have h := window_mul hrec a L hH
  have hdvd : (3 : ℤ) ^ L ∣ 2 ^ (∑ l ∈ range L, c (a + l)) * J (a + L) := ⟨J a, h⟩
  have hcop : IsCoprime ((3 : ℤ) ^ L) (2 ^ (∑ l ∈ range L, c (a + l))) := by
    apply IsCoprime.pow
    exact ⟨1, -1, by norm_num⟩
  exact Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_left hdvd) hJ

/-- The hypotheses on a positive integer cycle of the shortcut map, read on its odd states,
after rotation so that `D ≥ 0`. Here `x n` is the `n`-th odd state, `e n` the number of halvings
after it, `p / q = (∑ e) / k` in lowest terms with `3/2 < p/q < 2`, and `W ≥ max D`. -/
def BandCycle (x e : ℕ → ℕ) (p q k : ℕ) (W : ℤ) : Prop :=
  0 < q ∧
  0 < k ∧
  q ∣ k ∧
  Nat.Coprime p q ∧
  3 * q < 2 * p ∧
  p < 2 * q ∧
  (∀ n, 1 ≤ e n) ∧
  (∀ n, 0 < x n) ∧
  (∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) ∧
  (∀ n, x (n + k) = x n) ∧
  (∀ n, e (n + k) = e n) ∧
  p * k = q * A e k ∧
  (∀ n, 0 ≤ D e p q n) ∧
  ∀ n, D e p q n ≤ W

namespace BandCycle

variable {x e : ℕ → ℕ} {p q k : ℕ} {W : ℤ}

theorem q_pos (hB : BandCycle x e p q k W) : 0 < q := hB.1
theorem k_pos (hB : BandCycle x e p q k W) : 0 < k := hB.2.1
theorem q_dvd (hB : BandCycle x e p q k W) : q ∣ k := hB.2.2.1
theorem coprime (hB : BandCycle x e p q k W) : Nat.Coprime p q := hB.2.2.2.1
theorem lo (hB : BandCycle x e p q k W) : 3 * q < 2 * p := hB.2.2.2.2.1
theorem hi (hB : BandCycle x e p q k W) : p < 2 * q := hB.2.2.2.2.2.1
theorem e_pos (hB : BandCycle x e p q k W) : ∀ n, 1 ≤ e n := hB.2.2.2.2.2.2.1
theorem x_pos (hB : BandCycle x e p q k W) : ∀ n, 0 < x n := hB.2.2.2.2.2.2.2.1
theorem edge (hB : BandCycle x e p q k W) : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1 := hB.2.2.2.2.2.2.2.2.1
theorem x_per (hB : BandCycle x e p q k W) : ∀ n, x (n + k) = x n := hB.2.2.2.2.2.2.2.2.2.1
theorem e_per (hB : BandCycle x e p q k W) : ∀ n, e (n + k) = e n := hB.2.2.2.2.2.2.2.2.2.2.1
theorem slope (hB : BandCycle x e p q k W) : p * k = q * A e k := hB.2.2.2.2.2.2.2.2.2.2.2.1
theorem D_nonneg (hB : BandCycle x e p q k W) : ∀ n, 0 ≤ D e p q n := hB.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem D_le (hB : BandCycle x e p q k W) : ∀ n, D e p q n ≤ W := hB.2.2.2.2.2.2.2.2.2.2.2.2.2

end BandCycle

/-- The admissible shifts `j < q`, those with `t j + W < 2 q`. -/
def adm (p q : ℕ) (W : ℤ) : Finset ℕ :=
  (range q).filter fun j => (tt p q j : ℤ) + W < 2 * q

/-- `j ↦ j p mod q` is injective on `[0, q)` when `p` and `q` are coprime. -/
theorem tt_inj {p q j₁ j₂ : ℕ} (hc : Nat.Coprime p q) (h₁ : j₁ < q) (h₂ : j₂ < q)
    (h : tt p q j₁ = tt p q j₂) : j₁ = j₂ := by
  have hm : j₁ * p ≡ j₂ * p [MOD q] := h
  have := Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hc) hm
  have e1 := Nat.mod_eq_of_lt h₁
  have e2 := Nat.mod_eq_of_lt h₂
  unfold Nat.ModEq at this
  omega

/-- The lift bit as a boolean. -/
def bit (e : ℕ → ℕ) (p q j n : ℕ) : Bool := decide (beta e p q j n = 1)

/-- The difference of two bits, coded in `Fin 3` as `d + 1`. -/
def dcode (b b' : Bool) : Fin 3 := if b = b' then 1 else if b then 2 else 0


theorem dcode_eq_iff (b₁ b₂ b₃ b₄ : Bool) :
    dcode b₁ b₂ = dcode b₃ b₄ ↔
      ((if b₁ then (2 : ℤ) else 1) - (if b₂ then 2 else 1) =
        (if b₃ then 2 else 1) - (if b₄ then 2 else 1)) := by
  revert b₁ b₂ b₃ b₄; decide

theorem diffRel_dcode {a b a' b' : Bool} (ha : a ≤ a') (hb : b ≤ b') :
    diffRel (dcode a b) (dcode a' b') := by
  revert a b a' b'; decide

namespace BandCycle

variable {x e : ℕ → ℕ} {p q k : ℕ} {W : ℤ} (hB : BandCycle x e p q k W)
include hB

theorem beta01 {j : ℕ} (hj : j ∈ adm p q W) (n : ℕ) :
    beta e p q j n = 0 ∨ beta e p q j n = 1 :=
  beta_zero_or_one hB.q_pos hB.D_nonneg hB.D_le (Finset.mem_filter.1 hj).2 n

theorem ff_bounds {j : ℕ} (hj : j ∈ adm p q W) (n : ℕ) :
    1 ≤ ff e p q j n ∧ ff e p q j n ≤ 2 := by
  unfold ff; rcases hB.beta01 hj n with h | h <;> rw [h] <;> norm_num

theorem step {j : ℕ} (hj : j ∈ adm p q W) (n : ℕ) :
    (2 : ℤ) ^ bb p q n * yy x e p q j (n + 1) = 3 * yy x e p q j n + ff e p q j n :=
  yy_step hB.q_pos hB.D_nonneg hB.D_le (Finset.mem_filter.1 hj).2 hB.edge n

theorem yy_bounds {j : ℕ} (hj : j ∈ adm p q W) {X : ℕ} (hX : ∀ n, x n ≤ X) (n : ℕ) :
    1 ≤ yy x e p q j n ∧ yy x e p q j n ≤ 2 * X := by
  have hf := hB.ff_bounds hj n
  have h1 : (1 : ℤ) ≤ x (n + j) := by exact_mod_cast hB.x_pos (n + j)
  have h2 : (x (n + j) : ℤ) ≤ X := by exact_mod_cast hX (n + j)
  unfold yy
  constructor <;> nlinarith

theorem beta_period (j n : ℕ) : beta e p q j (n + k) = beta e p q j n := by
  unfold beta
  rw [show n + k + j = (n + j) + k by omega, D_add_period hB.e_per hB.slope]
  obtain ⟨c, hc⟩ := hB.q_dvd
  rw [hc, rr_add_mul hB.q_pos]

theorem yy_period (j n : ℕ) : yy x e p q j (n + k) = yy x e p q j n := by
  unfold yy ff
  rw [hB.beta_period, show n + k + j = (n + j) + k by omega, hB.x_per]

theorem ff_period (j n : ℕ) : ff e p q j (n + k) = ff e p q j n := by
  unfold ff; rw [hB.beta_period]

/-- One lap term: `2^(u n) f j n = 2^(t j / q) 2^(D (n+j) / q)`, with `u n = rr n / q`. -/
theorem lap_term {j : ℕ} (hj : j ∈ adm p q W) (n : ℕ) :
    (2 : ℝ) ^ ((rr p q n : ℝ) / q) * (ff e p q j n : ℝ) =
      (2 : ℝ) ^ ((tt p q j : ℝ) / q) * (2 : ℝ) ^ ((D e p q (n + j) : ℝ) / q) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hB.q_pos.ne'
  have h := q_mul_beta (e := e) (p := p) hB.q_pos j n
  rw [← Real.rpow_add two_pos, ← add_div]
  unfold ff
  rcases hB.beta01 hj n with h0 | h0 <;> rw [h0] at h ⊢
  · have hz : (rr p q n : ℤ) = (tt p q j : ℤ) + D e p q (n + j) := by linarith
    have hr : (rr p q n : ℝ) = (tt p q j : ℝ) + (D e p q (n + j) : ℝ) := by exact_mod_cast hz
    rw [hr]; norm_num
  · have hz : (tt p q j : ℤ) + D e p q (n + j) = (rr p q n : ℤ) + q := by linarith
    have hr : (tt p q j : ℝ) + (D e p q (n + j) : ℝ) = (rr p q n : ℝ) + q := by exact_mod_cast hz
    rw [hr, add_div, div_self hq, Real.rpow_add two_pos, Real.rpow_one]
    norm_num

/-- The lap sum of one lift: `∑_{n<k} 2^(u n) f j n = 2^(t j / q) K` with `K` independent of `j`. -/
theorem lap_sum {j : ℕ} (hj : j ∈ adm p q W) :
    ∑ n ∈ range k, (2 : ℝ) ^ ((rr p q n : ℝ) / q) * (ff e p q j n : ℝ) =
      (2 : ℝ) ^ ((tt p q j : ℝ) / q) * ∑ n ∈ range k, (2 : ℝ) ^ ((D e p q n : ℝ) / q) := by
  rw [Finset.sum_congr rfl fun n _ => hB.lap_term hj n, ← Finset.mul_sum]
  have h := sum_range_add_of_periodic (g := fun n => (2 : ℝ) ^ ((D e p q n : ℝ) / q))
    (fun n => by rw [D_add_period hB.e_per hB.slope]) j
  exact congrArg (fun z => (2 : ℝ) ^ ((tt p q j : ℝ) / q) * z) h

/-- **Two-sum distinctness.** At any date, the sums `y j₁ + y j₂` over unordered pairs of
admissible shifts are distinct. -/
theorem two_sum {j₁ j₂ j₃ j₄ : ℕ} (h₁ : j₁ ∈ adm p q W) (h₂ : j₂ ∈ adm p q W)
    (h₃ : j₃ ∈ adm p q W) (h₄ : j₄ ∈ adm p q W) {i : ℕ}
    (h : yy x e p q j₁ i + yy x e p q j₂ i = yy x e p q j₃ i + yy x e p q j₄ i) :
    (j₁ = j₃ ∧ j₂ = j₄) ∨ (j₁ = j₄ ∧ j₂ = j₃) := by
  set J : ℕ → ℤ := fun n => yy x e p q j₁ n + yy x e p q j₂ n - yy x e p q j₃ n - yy x e p q j₄ n
    with hJdef
  set H : ℕ → ℤ := fun n => ff e p q j₁ n + ff e p q j₂ n - ff e p q j₃ n - ff e p q j₄ n
    with hHdef
  have hrec : ∀ n, (2 : ℤ) ^ bb p q n * J (n + 1) = 3 * J n + H n := by
    intro n
    simp only [hJdef, hHdef]
    linear_combination hB.step h₁ n + hB.step h₂ n - hB.step h₃ n - hB.step h₄ n
  have hH : ∀ n, |H n| ≤ 2 := by
    intro n
    have a1 := hB.ff_bounds h₁ n
    have a2 := hB.ff_bounds h₂ n
    have a3 := hB.ff_bounds h₃ n
    have a4 := hB.ff_bounds h₄ n
    simp only [hHdef]
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have hJper : ∀ c, J (i + c * k) = J i := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show i + (c + 1) * k = (i + c * k) + k by ring, ← ih]
      simp only [hJdef, hB.yy_period]
  have hJi : J i = 0 := by simp only [hJdef]; linarith
  have hH0 : ∀ n, H n = 0 := by
    intro n
    have hz : J (i + (n + 1) * k) = 0 := by rw [hJper]; exact hJi
    exact back_zero_all hrec hH hz n (by nlinarith [hB.k_pos])
  -- the lap sum
  have hsum : ∑ n ∈ range k, (2 : ℝ) ^ ((rr p q n : ℝ) / q) * (H n : ℝ) = 0 := by
    simp [hH0]
  have hexp : ∑ n ∈ range k, (2 : ℝ) ^ ((rr p q n : ℝ) / q) * (H n : ℝ) =
      (∑ n ∈ range k, (2 : ℝ) ^ ((rr p q n : ℝ) / q) * (ff e p q j₁ n : ℝ)) +
      (∑ n ∈ range k, (2 : ℝ) ^ ((rr p q n : ℝ) / q) * (ff e p q j₂ n : ℝ)) -
      (∑ n ∈ range k, (2 : ℝ) ^ ((rr p q n : ℝ) / q) * (ff e p q j₃ n : ℝ)) -
      (∑ n ∈ range k, (2 : ℝ) ^ ((rr p q n : ℝ) / q) * (ff e p q j₄ n : ℝ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hHdef]; push_cast; ring
  rw [hexp, hB.lap_sum h₁, hB.lap_sum h₂, hB.lap_sum h₃, hB.lap_sum h₄] at hsum
  have hK : 0 < ∑ n ∈ range k, (2 : ℝ) ^ ((D e p q n : ℝ) / q) :=
    Finset.sum_pos (fun n _ => Real.rpow_pos_of_pos two_pos _)
      (Finset.nonempty_range_iff.mpr hB.k_pos.ne')
  have hpow : (2 : ℝ) ^ ((tt p q j₁ : ℝ) / q) + (2 : ℝ) ^ ((tt p q j₂ : ℝ) / q) =
      (2 : ℝ) ^ ((tt p q j₃ : ℝ) / q) + (2 : ℝ) ^ ((tt p q j₄ : ℝ) / q) := by
    have : ((2 : ℝ) ^ ((tt p q j₁ : ℝ) / q) + (2 : ℝ) ^ ((tt p q j₂ : ℝ) / q) -
        (2 : ℝ) ^ ((tt p q j₃ : ℝ) / q) - (2 : ℝ) ^ ((tt p q j₄ : ℝ) / q)) *
        ∑ n ∈ range k, (2 : ℝ) ^ ((D e p q n : ℝ) / q) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hK.ne'
  have ht : ∀ j, tt p q j < q := fun j => Nat.mod_lt _ hB.q_pos
  have hlt : ∀ {j}, j ∈ adm p q W → j < q := fun hj => Finset.mem_range.1 (Finset.mem_filter.1 hj).1
  rcases rpow_two_div_pair_eq (ht j₁) (ht j₂) (ht j₃) (ht j₄) hpow with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨tt_inj hB.coprime (hlt h₁) (hlt h₃) a, tt_inj hB.coprime (hlt h₂) (hlt h₄) b⟩
  · exact Or.inr ⟨tt_inj hB.coprime (hlt h₁) (hlt h₄) a, tt_inj hB.coprime (hlt h₂) (hlt h₃) b⟩

/-- **3-adic coding.** If the ordered pairs `(j₁, j₂)` and `(j₃, j₄)` have the same difference
word `f j₁ - f j₂ = f j₃ - f j₄` on a window `[a, a + L)` with `4 X < 3^L`, then
`y j₁ + y j₄ = y j₃ + y j₂` at `a + L`. -/
theorem window_eq {j₁ j₂ j₃ j₄ : ℕ} (h₁ : j₁ ∈ adm p q W) (h₂ : j₂ ∈ adm p q W)
    (h₃ : j₃ ∈ adm p q W) (h₄ : j₄ ∈ adm p q W) {X : ℕ} (hX : ∀ n, x n ≤ X) (a L : ℕ)
    (hL : 4 * X < 3 ^ L)
    (hw : ∀ l < L, ff e p q j₁ (a + l) - ff e p q j₂ (a + l) =
      ff e p q j₃ (a + l) - ff e p q j₄ (a + l)) :
    yy x e p q j₁ (a + L) + yy x e p q j₄ (a + L) = yy x e p q j₃ (a + L) + yy x e p q j₂ (a + L) := by
  set J : ℕ → ℤ := fun n => yy x e p q j₁ n - yy x e p q j₂ n - yy x e p q j₃ n + yy x e p q j₄ n
    with hJdef
  set H : ℕ → ℤ := fun n => ff e p q j₁ n - ff e p q j₂ n - ff e p q j₃ n + ff e p q j₄ n
    with hHdef
  have hrec : ∀ n, (2 : ℤ) ^ bb p q n * J (n + 1) = 3 * J n + H n := by
    intro n
    simp only [hJdef, hHdef]
    linear_combination hB.step h₁ n - hB.step h₂ n - hB.step h₃ n + hB.step h₄ n
  have hH : ∀ l < L, H (a + l) = 0 := by
    intro l hl; simp only [hHdef]; linarith [hw l hl]
  have hb := fun j (hj : j ∈ adm p q W) => hB.yy_bounds hj hX (a + L)
  have hJ : |J (a + L)| < 3 ^ L := by
    have hL' : (4 : ℤ) * X < 3 ^ L := by exact_mod_cast hL
    have := hb j₁ h₁; have := hb j₂ h₂; have := hb j₃ h₃; have := hb j₄ h₄
    simp only [hJdef]
    rw [abs_lt]; constructor <;> linarith
  have := window_zero hrec a L hH hJ
  simp only [hJdef] at this
  linarith

theorem ff_bit {j : ℕ} (hj : j ∈ adm p q W) (n : ℕ) :
    ff e p q j n = if bit e p q j n then 2 else 1 := by
  unfold ff bit
  rcases hB.beta01 hj n with h | h <;> simp [h]

theorem bit_mono {j : ℕ} (hj : j ∈ adm p q W) {n : ℕ} (hb : bb p q n = 1) :
    bit e p q j n ≤ bit e p q j (n + 1) := by
  have h := beta_mono_of_bb_one (j := j) hB.q_pos hB.e_pos hb
  rcases hB.beta01 hj n with h0 | h0 <;> rcases hB.beta01 hj (n + 1) with h1 | h1 <;>
    simp [bit, h0, h1] at h ⊢

/-- The lifts that are admissible correspond to the residues `t < q` with `t + W < 2q`. -/
theorem card_adm : min (q : ℤ) (2 * q - W) ≤ (adm p q W).card := by
  have hinj : Set.InjOn (tt p q) (range q) := fun a ha b hb h =>
    tt_inj hB.coprime (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h
  have himg : (range q).image (tt p q) = range q := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_range.2 (Nat.mod_lt _ hB.q_pos)
    · rw [Finset.card_image_of_injOn hinj]
  have hcard : (adm p q W).card = ((range q).filter fun t : ℕ => (t : ℤ) + W < 2 * q).card := by
    rw [← himg, Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    rfl
  rw [hcard]
  set m := min q (2 * (q : ℤ) - W).toNat with hm
  have hsub : range m ⊆ (range q).filter fun t : ℕ => (t : ℤ) + W < 2 * q := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le ht' (min_le_left _ _)), ?_⟩
    have h2 := lt_of_lt_of_le ht' (min_le_right _ _)
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  have h3 : min (q : ℤ) (2 * q - W) ≤ (m : ℤ) := by omega
  exact le_trans h3 (by exact_mod_cast this)

/-- **The counting inequality.** With `N` admissible lifts and a window `[a, a + n₁ + n₂)` with
`4 X < 3^(n₁ + n₂)`, group the lifts by their bits on `[a, a + n₁)`: then
`N² ≤ G (N + Dc)`, where `G` counts bit words on the prefix that never drop at a date with
`bb = 1`, and `Dc` counts difference words on the suffix with the allowed pairs at those dates. -/
theorem band_count {X : ℕ} (hX : ∀ n, x n ≤ X) (a n₁ n₂ : ℕ) (hL : 4 * X < 3 ^ (n₁ + n₂)) :
    (adm p q W).card ^ 2 ≤
      (constrainedWords (fun b b' : Bool => b ≤ b') (fun l => bb p q (a + l) = 1) n₁).card *
        ((adm p q W).card +
          (constrainedWords diffRel (fun l => bb p q (a + n₁ + l) = 1) n₂).card) := by
  let pre : ℕ → (Fin n₁ → Bool) := fun j l => bit e p q j (a + l)
  let suf : ℕ → ℕ → (Fin n₂ → Fin 3) := fun j j' l =>
    dcode (bit e p q j (a + n₁ + l)) (bit e p q j' (a + n₁ + l))
  have hD : ∀ j ∈ adm p q W, ∀ j' ∈ adm p q W, j ≠ j' → pre j = pre j' →
      suf j j' ∈ constrainedWords diffRel (fun l => bb p q (a + n₁ + l) = 1) n₂ := by
    intro j hj j' hj' _ _
    simp only [constrainedWords, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i h hm
    exact diffRel_dcode (hB.bit_mono hj hm) (hB.bit_mono hj' hm)
  have hinj : ∀ j₁ ∈ adm p q W, ∀ j₂ ∈ adm p q W, ∀ j₃ ∈ adm p q W, ∀ j₄ ∈ adm p q W,
      j₁ ≠ j₂ → j₃ ≠ j₄ → pre j₁ = pre j₂ → pre j₃ = pre j₄ → suf j₁ j₂ = suf j₃ j₄ →
      j₁ = j₃ ∧ j₂ = j₄ := by
    intro j₁ h₁ j₂ h₂ j₃ h₃ j₄ h₄ h12 _ hp12 hp34 hs
    have hw : ∀ l < n₁ + n₂, ff e p q j₁ (a + l) - ff e p q j₂ (a + l) =
        ff e p q j₃ (a + l) - ff e p q j₄ (a + l) := by
      intro l hl
      rw [hB.ff_bit h₁, hB.ff_bit h₂, hB.ff_bit h₃, hB.ff_bit h₄]
      by_cases hl1 : l < n₁
      · have e1 := congrFun hp12 ⟨l, hl1⟩
        have e2 := congrFun hp34 ⟨l, hl1⟩
        simp only [pre] at e1 e2
        rw [e1, e2]; ring
      · obtain ⟨l', rfl⟩ : ∃ l', l = n₁ + l' := ⟨l - n₁, by omega⟩
        have e3 := congrFun hs ⟨l', by omega⟩
        simp only [suf] at e3
        rw [show a + (n₁ + l') = a + n₁ + l' by omega]
        exact (dcode_eq_iff _ _ _ _).1 e3
    have hy := hB.window_eq h₁ h₂ h₃ h₄ hX a (n₁ + n₂) hL hw
    rcases hB.two_sum h₁ h₄ h₃ h₂ hy with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact ⟨a1, a2.symm⟩
    · exact absurd a1 h12
  have hmain := card_sq_le_groups (adm p q W) pre suf _ hD hinj
  refine le_trans hmain (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
  intro v hv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
  simp only [constrainedWords, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i h hm
  exact hB.bit_mono hj hm

end BandCycle

end CollatzConjecture.CycleBand

#print axioms CollatzConjecture.CycleBand.rr_lt
#print axioms CollatzConjecture.CycleBand.dvd_mul_add_rr
#print axioms CollatzConjecture.CycleBand.rr_unique
#print axioms CollatzConjecture.CycleBand.q_mul_bb_add
#print axioms CollatzConjecture.CycleBand.rr_add_mul
#print axioms CollatzConjecture.CycleBand.bb_eq_one_or_two
#print axioms CollatzConjecture.CycleBand.bb_succ_of_eq_one
#print axioms CollatzConjecture.CycleBand.q_mul_sum_bb
#print axioms CollatzConjecture.CycleBand.ones_lower
#print axioms CollatzConjecture.CycleBand.irreducible_X_pow_sub_two_rat
#print axioms CollatzConjecture.CycleBand.rpow_two_div_pair_eq
#print axioms CollatzConjecture.CycleBand.card_constrainedWords_mul_le
#print axioms CollatzConjecture.CycleBand.card_bool_le_pairs
#print axioms CollatzConjecture.CycleBand.card_diffRel_pairs
#print axioms CollatzConjecture.CycleBand.card_sq_le_groups
#print axioms CollatzConjecture.CycleBand.yy_step
#print axioms CollatzConjecture.CycleBand.beta_mono_of_bb_one
#print axioms CollatzConjecture.CycleBand.back_zero_all
#print axioms CollatzConjecture.CycleBand.window_zero
#print axioms CollatzConjecture.CycleBand.tt_inj
#print axioms CollatzConjecture.CycleBand.BandCycle.two_sum
#print axioms CollatzConjecture.CycleBand.BandCycle.window_eq
#print axioms CollatzConjecture.CycleBand.BandCycle.card_adm
#print axioms CollatzConjecture.CycleBand.BandCycle.band_count
