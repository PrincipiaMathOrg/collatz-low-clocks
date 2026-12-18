import Mathlib

/-!
# Uniform inverse-I loss below 1500 on a nonrepeating negative shortcut path

This formalizes the universal loss bound of findings n-e7ff0634ff (@PiggeGnidde), section "A universal loss
bound". Magnitudes `p = -x` of negative integers follow the negative shortcut: `g p = p/2` for even `p` and
`g p = (3p-1)/2` for odd `p`. An inverse path `f 0, …, f (L-1)` has `g (f (i+1)) = f i` and distinct positive
entries. An inverse `I` letter at position `i` (that is, `f (i+1)` odd) multiplies `p/α` by `1 + 1/(2 f i)`.

**Main theorem `loss_lt_1500`.** The product of these factors over all `I` inputs is `< 1500`, whatever the
length of the path.

The proof follows the note:
* `shell_card`: in the dyadic shell `(2^(q-1), 2^q]`, put `m = q - d`. The inputs there number at most
  `m + 2^d 3^t + ⌈2^(q-1)/(3·2^m)⌉ · #(m-step parity words with more than t odd steps)`.
  Inputs whose word is good map to distinct path entries `≤ 2^d 3^t` under the injective `m`-step shift
  (`iterate_bound`). A bad word fixes a residue class mod `3·2^m` (`modEq_of_word_eq`; inputs are `1 mod 3`).
* `badWords_card_fast`: the number of bad words is the binomial tail, computed by `tailAcc`.
* `certSum_le`: the kernel certificate (`decide +kernel`) for `q = 27..600`, with each shell's `(d,t)` taken
  from the note's script.
* `shell_harmonic`, `harmonic_numeric`, `harmonic_q3`: for `q ≤ 26`, telescoping `log(p/(p-3)) ≥ 3/p` gives
  a shell sum of at most `log 2/6 + small ≤ 7/60 + 2^-q`.
* `tail_shell`: for `q > 600`, take `d = 0` and `t = ⌊3q/5⌋`. The Markov bound with weight `(3/2)^i` then
  gives at most `3·0.981^q` per shell.
* `sum_inputs_le`: the sum of `1/(2p)` over the inputs is at most `3.4166667 + 3.8777 + 0.002 ≤ 7.3`.
  `exp_bound` gives `exp 7.3 < 1500`.

The proof assumes nothing about negative cycles or convergence. It uses only the path structure, its
distinct entries, and positivity.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000


namespace CollatzConjecture.InverseILossBound

open Finset

/-- The negative shortcut map on magnitudes `p = -x`: `p/2` for even `p`, `(3p-1)/2` for odd `p`. -/
def g (p : ℕ) : ℕ := if p % 2 = 0 then p / 2 else (3 * p - 1) / 2

/-- The parity word of length `m`: the steps `k < m` at which `g^[k] p` is odd. -/
def word (m p : ℕ) : Finset (Fin m) := univ.filter fun k => g^[k] p % 2 = 1

theorem two_mul_g_le (p : ℕ) : 2 * g p ≤ 3 ^ (p % 2) * p := by
  unfold g
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · rw [if_pos h, h, pow_zero, one_mul]; omega
  · rw [if_neg (by omega), h, pow_one]; omega

theorem word_card_succ (m p : ℕ) : (word (m + 1) p).card = p % 2 + (word m (g p)).card := by
  simp only [word, card_filter]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ, Function.iterate_succ_apply]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h]

/-- `2^m g^m(p) ≤ 3^(odd steps) p`. -/
theorem iterate_bound (m p : ℕ) : 2 ^ m * g^[m] p ≤ 3 ^ (word m p).card * p := by
  induction m generalizing p with
  | zero => simp [word, Finset.univ_eq_empty]
  | succ m ih =>
    rw [word_card_succ, Function.iterate_succ_apply, pow_succ, pow_add]
    calc 2 ^ m * 2 * g^[m] (g p) = 2 * (2 ^ m * g^[m] (g p)) := by ring
      _ ≤ 2 * (3 ^ (word m (g p)).card * g p) := Nat.mul_le_mul_left _ (ih (g p))
      _ = 3 ^ (word m (g p)).card * (2 * g p) := by ring
      _ ≤ 3 ^ (word m (g p)).card * (3 ^ (p % 2) * p) := Nat.mul_le_mul_left _ (two_mul_g_le p)
      _ = 3 ^ (p % 2) * 3 ^ (word m (g p)).card * p := by ring

/-- Equal parities along `m` steps force congruence modulo `2^m`. -/
theorem modEq_of_parities : ∀ (m p p' : ℕ), (∀ k < m, g^[k] p % 2 = g^[k] p' % 2) →
    p ≡ p' [MOD 2 ^ m]
  | 0, p, p', _ => by simp [Nat.ModEq, Nat.mod_one]
  | m + 1, p, p', h => by
    have h0 : p % 2 = p' % 2 := by simpa using h 0 (by omega)
    have ih := modEq_of_parities m (g p) (g p') (fun k hk => by
      have := h (k + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using this)
    unfold g at ih
    unfold Nat.ModEq at ih ⊢
    rw [pow_succ, mul_comm (2 ^ m) 2]
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · have hq : p' % 2 = 0 := by omega
      rw [if_pos hp, if_pos hq] at ih
      have e1 : p = 2 * (p / 2) := by omega
      have e2 : p' = 2 * (p' / 2) := by omega
      rw [e1, e2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ih]
    · have hq : p' % 2 = 1 := by omega
      rw [if_neg (by omega), if_neg (by omega)] at ih
      have e1 : 3 * p - 1 = 2 * ((3 * p - 1) / 2) := by omega
      have e2 : 3 * p' - 1 = 2 * ((3 * p' - 1) / 2) := by omega
      have h3 : (3 * p - 1) % (2 * 2 ^ m) = (3 * p' - 1) % (2 * 2 ^ m) := by
        rw [e1, e2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ih]
      have h4 : 3 * p ≡ 3 * p' [MOD 2 * 2 ^ m] := by
        have := Nat.ModEq.add_right 1 h3
        have ha : 3 * p - 1 + 1 = 3 * p := by omega
        have hb : 3 * p' - 1 + 1 = 3 * p' := by omega
        rwa [ha, hb] at this
      have hcop : Nat.Coprime (2 * 2 ^ m) 3 := by
        rw [← pow_succ']
        exact Nat.Coprime.pow_left _ (by norm_num)
      exact Nat.ModEq.cancel_left_of_coprime hcop h4

theorem modEq_of_word_eq {m p p' : ℕ} (h : word m p = word m p') : p ≡ p' [MOD 2 ^ m] := by
  apply modEq_of_parities
  intro k hk
  have hm : (⟨k, hk⟩ : Fin m) ∈ word m p ↔ (⟨k, hk⟩ : Fin m) ∈ word m p' := by rw [h]
  simp only [word, mem_filter, mem_univ, true_and] at hm
  rcases Nat.mod_two_eq_zero_or_one (g^[k] p) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (g^[k] p') with h2 | h2 <;> simp_all

/-- A set of naturals in `(a, a+L]`, pairwise congruent mod `M`, has at most `⌈L/M⌉` elements. -/
theorem card_le_of_modEq (S : Finset ℕ) (a L M : ℕ) (hM : 0 < M)
    (hS : ∀ x ∈ S, a < x ∧ x ≤ a + L) (hmod : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD M]) :
    S.card ≤ (L + M - 1) / M := by
  have key : S.card ≤ (range ((L + M - 1) / M)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x - a - 1) / M)
    · intro x hx
      obtain ⟨h1, h2⟩ := hS x hx
      simp only [coe_range, Set.mem_Iio]
      apply Nat.div_lt_of_lt_mul
      have h3 := Nat.div_add_mod' (L + M - 1) M
      have hr := Nat.mod_lt (L + M - 1) hM
      rw [mul_comm]
      generalize (L + M - 1) / M * M = P at h3 ⊢
      generalize (L + M - 1) % M = R at h3 hr
      omega
    · intro x hx y hy hxy
      obtain ⟨hx1, _⟩ := hS x hx
      obtain ⟨hy1, _⟩ := hS y hy
      have hm := hmod x hx y hy
      simp only at hxy
      have hu : (x - a - 1) % M = (y - a - 1) % M := by
        have e1 : x = (x - a - 1) + (a + 1) := by omega
        have e2 : y = (y - a - 1) + (a + 1) := by omega
        rw [e1, e2] at hm
        exact Nat.ModEq.add_right_cancel' (a + 1) hm
      have := Nat.div_add_mod (x - a - 1) M
      have := Nat.div_add_mod (y - a - 1) M
      rw [hxy, hu] at *
      omega
  simpa using key

/-! ## Paths and shells -/

/-- `f 0, f 1, …, f (L-1)` is an inverse path: each entry is a `g`-preimage of the previous one. -/
def IsPath (f : ℕ → ℕ) (L : ℕ) : Prop := ∀ i, i + 1 < L → g (f (i + 1)) = f i

/-- The entries of the path are pairwise distinct. -/
def Distinct (f : ℕ → ℕ) (L : ℕ) : Prop := ∀ i j, i < L → j < L → f i = f j → i = j

theorem iterate_path {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) :
    ∀ m i, m ≤ i → i < L → g^[m] (f i) = f (i - m)
  | 0, i, _, _ => by simp
  | m + 1, i, hm, hi => by
    rw [Function.iterate_succ_apply', iterate_path hp m i (by omega) hi]
    have := hp (i - (m + 1)) (by omega)
    rwa [show i - (m + 1) + 1 = i - m by omega] at this

/-- Positions `i` whose next entry is reached by an inverse `I` letter; the input magnitude is `f i`. -/
def inputs (f : ℕ → ℕ) (L : ℕ) : Finset ℕ :=
  (range L).filter fun i => i + 1 < L ∧ f (i + 1) % 2 = 1

theorem input_mod3 {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) {i : ℕ} (hi : i ∈ inputs f L) :
    f i % 3 = 1 := by
  simp only [inputs, mem_filter, mem_range] at hi
  have h := hp i hi.2.1
  unfold g at h
  rw [if_neg (by omega)] at h
  omega

/-- The inputs in the dyadic shell `(2^(q-1), 2^q]`. -/
def shell (f : ℕ → ℕ) (L q : ℕ) : Finset ℕ :=
  (inputs f L).filter fun i => 2 ^ (q - 1) < f i ∧ f i ≤ 2 ^ q

/-- Parity words of length `m` with more than `t` odd steps. -/
def badWords (m t : ℕ) : Finset (Finset (Fin m)) := univ.filter fun s => t < s.card

/-- **Shell count.** With `m = q - d`, the inputs in shell `q` number at most
`m + 2^d 3^t + ⌈2^(q-1)/(3·2^m)⌉ · #(words with more than t odd steps)`. -/
theorem shell_card {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) (hd : Distinct f L)
    (hpos : ∀ i < L, 0 < f i) (q d t : ℕ) (hdq : d < q) :
    (shell f L q).card ≤ (q - d) + 2 ^ d * 3 ^ t +
      (2 ^ (q - 1) + 3 * 2 ^ (q - d) - 1) / (3 * 2 ^ (q - d)) * (badWords (q - d) t).card := by
  have hsplit : shell f L q ⊆ ((shell f L q).filter (· < q - d) ∪
      (shell f L q).filter (fun i => q - d ≤ i ∧ (word (q - d) (f i)).card ≤ t)) ∪
      (shell f L q).filter (fun i => t < (word (q - d) (f i)).card) := by
    intro i hi
    simp only [mem_union, mem_filter]
    by_cases h1 : i < q - d
    · exact Or.inl (Or.inl ⟨hi, h1⟩)
    · by_cases h2 : (word (q - d) (f i)).card ≤ t
      · exact Or.inl (Or.inr ⟨hi, by omega, h2⟩)
      · exact Or.inr ⟨hi, by omega⟩
  have hA : ((shell f L q).filter (· < q - d)).card ≤ q - d := by
    calc _ ≤ (range (q - d)).card := card_le_card (fun i hi => by
            simp only [mem_filter] at hi; simpa using hi.2)
      _ = q - d := card_range _
  have hB : ((shell f L q).filter (fun i => q - d ≤ i ∧ (word (q - d) (f i)).card ≤ t)).card
      ≤ 2 ^ d * 3 ^ t := by
    calc _ ≤ (Icc 1 (2 ^ d * 3 ^ t)).card := by
          apply card_le_card_of_injOn (fun i => f (i - (q - d)))
          · intro i hi
            simp only [shell, inputs, coe_filter, mem_filter, mem_range, Set.mem_setOf_eq] at hi
            obtain ⟨⟨⟨hiL, _⟩, _, hs2⟩, hmi, ht⟩ := hi
            simp only [coe_Icc, Set.mem_Icc]
            refine ⟨hpos _ (by omega), ?_⟩
            rw [← iterate_path hp (q - d) i hmi hiL]
            have hb := iterate_bound (q - d) (f i)
            have h3 : 3 ^ (word (q - d) (f i)).card ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
            have hq : 2 ^ q = 2 ^ (q - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
            have : 2 ^ (q - d) * g^[q - d] (f i) ≤ 2 ^ (q - d) * (2 ^ d * 3 ^ t) := by
              calc 2 ^ (q - d) * g^[q - d] (f i) ≤ 3 ^ (word (q - d) (f i)).card * f i := hb
                _ ≤ 3 ^ t * 2 ^ q := Nat.mul_le_mul h3 hs2
                _ = 2 ^ (q - d) * (2 ^ d * 3 ^ t) := by rw [hq]; ring
            exact Nat.le_of_mul_le_mul_left this (by positivity)
          · intro i hi j hj hij
            simp only [shell, inputs, coe_filter, mem_filter, mem_range, Set.mem_setOf_eq] at hi hj
            have := hd (i - (q - d)) (j - (q - d)) (by omega) (by omega) hij
            omega
      _ = 2 ^ d * 3 ^ t := by simp
  have hC : ((shell f L q).filter (fun i => t < (word (q - d) (f i)).card)).card ≤
      (2 ^ (q - 1) + 3 * 2 ^ (q - d) - 1) / (3 * 2 ^ (q - d)) * (badWords (q - d) t).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun i => word (q - d) (f i))
    · intro i hi
      simp only [mem_filter] at hi
      simp only [badWords, mem_filter, mem_univ, true_and]
      exact hi.2
    · intro w _
      have hinj : Set.InjOn f (((shell f L q).filter
          (fun i => t < (word (q - d) (f i)).card)).filter (fun i => word (q - d) (f i) = w)) := by
        intro i hi j hj hij
        simp only [shell, inputs, coe_filter, mem_filter, mem_range, Set.mem_setOf_eq] at hi hj
        exact hd i j hi.1.1.1.1 hj.1.1.1.1 hij
      rw [← card_image_of_injOn hinj]
      apply card_le_of_modEq _ (2 ^ (q - 1)) (2 ^ (q - 1)) (3 * 2 ^ (q - d)) (by positivity)
      · intro x hx
        simp only [mem_image] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        simp only [shell, mem_filter] at hi
        have hq1 : 2 ^ q = 2 ^ (q - 1) + 2 ^ (q - 1) := by
          rw [← two_mul, ← pow_succ']; congr 1; omega
        exact ⟨hi.1.1.2.1, by omega⟩
      · intro x hx y hy
        simp only [mem_image] at hx hy
        obtain ⟨i, hi, rfl⟩ := hx
        obtain ⟨j, hj, rfl⟩ := hy
        simp only [shell, mem_filter] at hi hj
        have h2 : f i ≡ f j [MOD 2 ^ (q - d)] := modEq_of_word_eq (hi.2.trans hj.2.symm)
        have h3 : f i ≡ f j [MOD 3] := by
          unfold Nat.ModEq
          rw [input_mod3 hp hi.1.1.1, input_mod3 hp hj.1.1.1]
        exact (Nat.modEq_and_modEq_iff_modEq_mul
          (Nat.Coprime.pow_right _ (by norm_num))).mp ⟨h3, h2⟩
  have h0 := card_le_card hsplit
  have h1 := card_union_le (((shell f L q).filter (· < q - d) ∪
      (shell f L q).filter (fun i => q - d ≤ i ∧ (word (q - d) (f i)).card ≤ t)))
      ((shell f L q).filter (fun i => t < (word (q - d) (f i)).card))
  have h2 := card_union_le ((shell f L q).filter (· < q - d))
      ((shell f L q).filter (fun i => q - d ≤ i ∧ (word (q - d) (f i)).card ≤ t))
  generalize (2 ^ (q - 1) + 3 * 2 ^ (q - d) - 1) / (3 * 2 ^ (q - d)) * (badWords (q - d) t).card
    = P at hC ⊢
  generalize 2 ^ d * 3 ^ t = Q at hB ⊢
  omega

end CollatzConjecture.InverseILossBound


namespace CollatzConjecture.InverseILossBound

open Finset

/-! ## Binomial tails -/

theorem badWords_card (m t : ℕ) :
    (badWords m t).card = ∑ i ∈ range (m + 1), if t < i then m.choose i else 0 := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (m + 1))]
  · apply sum_congr rfl
    intro i _
    split_ifs with h
    · have e : (badWords m t).filter (fun s => s.card = i) = powersetCard i univ := by
        ext s
        simp only [badWords, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
        constructor
        · rintro ⟨_, h2⟩; exact h2
        · intro h2; exact ⟨by omega, h2⟩
      rw [e, card_powersetCard, card_univ, Fintype.card_fin]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro s hs
      simp only [badWords, mem_filter, mem_univ, true_and] at hs
      omega
  · intro s _
    have := card_le_univ s
    rw [Fintype.card_fin] at this
    exact Finset.mem_range.mpr (by omega)

/-- Iterates `i ↦ i+1` with `c = choose m i`, adding `c` to `s` when `t < i`. -/
def tailAcc (m t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | n + 1, i, c, s => tailAcc m t n (i + 1) (c * (m - i) / (i + 1)) (if t < i then s + c else s)

theorem choose_step (m i : ℕ) : m.choose i * (m - i) / (i + 1) = m.choose (i + 1) := by
  rw [← Nat.choose_succ_right_eq]
  exact Nat.mul_div_cancel _ (Nat.succ_pos i)

theorem tailAcc_eq (m t : ℕ) : ∀ n i s, tailAcc m t n i (m.choose i) s =
    s + ∑ j ∈ Ico i (i + n), if t < j then m.choose j else 0
  | 0, i, s => by simp [tailAcc]
  | n + 1, i, s => by
    rw [tailAcc, choose_step, tailAcc_eq m t n (i + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : i < i + (n + 1)),
      show i + 1 + n = i + (n + 1) by omega]
    split_ifs <;> ring

theorem badWords_card_fast (m t : ℕ) : (badWords m t).card = tailAcc m t (m + 1) 0 1 0 := by
  have h := tailAcc_eq m t (m + 1) 0 0
  rw [Nat.choose_zero_right] at h
  rw [h, badWords_card, range_eq_Ico]
  simp

/-! ## The finite certificate for shells `27 ≤ q ≤ 600` -/

/-- The shell bound of `shell_card` with the binomial tail computed by `tailAcc`. -/
def Nb (q d t : ℕ) : ℕ :=
  (q - d) + 2 ^ d * 3 ^ t +
    (2 ^ (q - 1) + 3 * 2 ^ (q - d) - 1) / (3 * 2 ^ (q - d)) * tailAcc (q - d) t (q - d + 1) 0 1 0

theorem shell_card_Nb {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) (hd : Distinct f L)
    (hpos : ∀ i < L, 0 < f i) (q d t : ℕ) (hdq : d < q) : (shell f L q).card ≤ Nb q d t := by
  rw [Nb, ← badWords_card_fast]
  exact shell_card hp hd hpos q d t hdq

/-- `(d, t)` for `q = 27, 28, …, 600`. -/
def certDT : List (ℕ × ℕ) := [(6, 10), (4, 12), (6, 11), (4, 13), (4, 14), (6, 13), (4, 15), (6, 14), (4, 16), (4, 17), (6, 16), (4, 18), (6, 17), (6, 18), (4, 20), (6, 19), (4, 21), (6, 20), (6, 21), (4, 23), (6, 22), (4, 24), (6, 23), (6, 24), (4, 26), (6, 25), (4, 27), (6, 26), (6, 27), (4, 29), (6, 28), (4, 30), (6, 29), (6, 30), (4, 32), (6, 31), (4, 33), (6, 32), (6, 33), (4, 35), (6, 34), (4, 36), (4, 37), (6, 36), (4, 38), (6, 37), (6, 38), (4, 40), (6, 39), (4, 41), (6, 40), (6, 41), (4, 43), (6, 42), (4, 44), (6, 43), (6, 44), (4, 46), (6, 45), (4, 47), (6, 46), (6, 47), (4, 49), (6, 48), (4, 50), (6, 49), (6, 50), (4, 52), (6, 51), (4, 53), (6, 52), (6, 53), (4, 55), (6, 54), (6, 55), (4, 57), (6, 56), (4, 58), (6, 57), (6, 58), (4, 60), (6, 59), (4, 61), (6, 60), (6, 61), (4, 63), (6, 62), (4, 64), (6, 63), (6, 64), (4, 66), (6, 65), (4, 67), (6, 66), (6, 67), (4, 69), (6, 68), (4, 70), (6, 69), (6, 70), (4, 72), (6, 71), (6, 72), (6, 72), (6, 73), (4, 75), (6, 74), (6, 75), (4, 77), (6, 76), (4, 78), (6, 77), (6, 78), (4, 80), (6, 79), (4, 81), (6, 80), (6, 81), (4, 83), (6, 82), (4, 84), (6, 83), (6, 84), (4, 86), (6, 85), (4, 87), (6, 86), (6, 87), (4, 89), (6, 88), (6, 89), (6, 89), (6, 90), (4, 92), (6, 91), (6, 92), (4, 94), (6, 93), (4, 95), (6, 94), (6, 95), (4, 97), (6, 96), (4, 98), (6, 97), (6, 98), (4, 100), (6, 99), (4, 101), (6, 100), (6, 101), (4, 103), (6, 102), (4, 104), (6, 103), (6, 104), (4, 106), (6, 105), (6, 106), (6, 106), (6, 107), (4, 109), (6, 108), (6, 109), (4, 111), (6, 110), (4, 112), (6, 111), (6, 112), (4, 114), (6, 113), (4, 115), (6, 114), (6, 115), (4, 117), (6, 116), (4, 118), (6, 117), (6, 118), (4, 120), (6, 119), (6, 120), (6, 120), (6, 121), (4, 123), (6, 122), (6, 123), (4, 125), (6, 124), (4, 126), (6, 125), (6, 126), (4, 128), (6, 127), (4, 129), (6, 128), (6, 129), (4, 131), (6, 130), (4, 132), (6, 131), (6, 132), (4, 134), (6, 133), (4, 135), (6, 134), (6, 135), (4, 137), (6, 136), (6, 137), (6, 137), (6, 138), (4, 140), (6, 139), (6, 140), (4, 142), (6, 141), (4, 143), (6, 142), (6, 143), (4, 145), (6, 144), (4, 146), (6, 145), (6, 146), (4, 148), (6, 147), (4, 149), (6, 148), (6, 149), (4, 151), (6, 150), (6, 151), (6, 151), (6, 152), (4, 154), (6, 153), (6, 154), (4, 156), (6, 155), (4, 157), (6, 156), (6, 157), (4, 159), (6, 158), (4, 160), (6, 159), (6, 160), (4, 162), (6, 161), (4, 163), (6, 162), (6, 163), (4, 165), (6, 164), (4, 166), (6, 165), (6, 166), (4, 168), (6, 167), (6, 168), (6, 168), (6, 169), (4, 171), (6, 170), (6, 171), (4, 173), (6, 172), (4, 174), (6, 173), (6, 174), (4, 176), (6, 175), (4, 177), (6, 176), (6, 177), (4, 179), (6, 178), (4, 180), (6, 179), (6, 180), (4, 182), (6, 181), (6, 182), (6, 182), (6, 183), (4, 185), (6, 184), (6, 185), (4, 187), (6, 186), (4, 188), (6, 187), (6, 188), (4, 190), (6, 189), (4, 191), (6, 190), (6, 191), (4, 193), (6, 192), (4, 194), (6, 193), (6, 194), (4, 196), (6, 195), (6, 196), (6, 196), (6, 197), (4, 199), (6, 198), (6, 199), (4, 201), (6, 200), (4, 202), (6, 201), (6, 202), (4, 204), (6, 203), (4, 205), (6, 204), (6, 205), (4, 207), (6, 206), (4, 208), (6, 207), (6, 208), (4, 210), (6, 209), (4, 211), (6, 210), (6, 211), (4, 213), (6, 212), (6, 213), (6, 213), (6, 214), (4, 216), (6, 215), (6, 216), (4, 218), (6, 217), (4, 219), (6, 218), (6, 219), (4, 221), (6, 220), (4, 222), (6, 221), (6, 222), (4, 224), (6, 223), (4, 225), (6, 224), (6, 225), (4, 227), (6, 226), (6, 227), (6, 227), (6, 228), (4, 230), (6, 229), (6, 230), (4, 232), (6, 231), (4, 233), (6, 232), (6, 233), (4, 235), (6, 234), (4, 236), (6, 235), (6, 236), (4, 238), (6, 237), (4, 239), (6, 238), (6, 239), (4, 241), (6, 240), (6, 241), (6, 241), (6, 242), (4, 244), (6, 243), (6, 244), (4, 246), (6, 245), (4, 247), (6, 246), (6, 247), (4, 249), (6, 248), (4, 250), (6, 249), (6, 250), (4, 252), (6, 251), (4, 253), (6, 252), (6, 253), (4, 255), (6, 254), (6, 255), (6, 255), (6, 256), (4, 258), (6, 257), (6, 258), (4, 260), (6, 259), (4, 261), (6, 260), (6, 261), (4, 263), (6, 262), (4, 264), (6, 263), (6, 264), (4, 266), (6, 265), (4, 267), (6, 266), (6, 267), (4, 269), (6, 268), (6, 269), (6, 269), (6, 270), (4, 272), (6, 271), (6, 272), (4, 274), (6, 273), (4, 275), (6, 274), (6, 275), (4, 277), (6, 276), (4, 278), (6, 277), (6, 278), (4, 280), (6, 279), (4, 281), (6, 280), (6, 281), (4, 283), (6, 282), (4, 284), (6, 283), (6, 284), (4, 286), (6, 285), (6, 286), (4, 288), (6, 287), (4, 289), (6, 288), (6, 289), (4, 291), (6, 290), (4, 292), (6, 291), (6, 292), (4, 294), (6, 293), (4, 295), (6, 294), (6, 295), (4, 297), (6, 296), (4, 298), (6, 297), (6, 298), (4, 300), (6, 299), (6, 300), (6, 300), (6, 301), (4, 303), (6, 302), (6, 303), (4, 305), (6, 304), (4, 306), (6, 305), (6, 306), (4, 308), (6, 307), (4, 309), (6, 308), (6, 309), (4, 311), (6, 310), (4, 312), (6, 311), (6, 312), (4, 314), (6, 313), (6, 314), (6, 314), (6, 315), (4, 317), (6, 316), (6, 317), (4, 319), (6, 318), (4, 320), (6, 319), (6, 320), (4, 322), (6, 321), (4, 323), (6, 322), (6, 323), (4, 325), (6, 324), (4, 326), (6, 325), (6, 326), (4, 328), (6, 327), (6, 328), (6, 328), (6, 329), (4, 331), (6, 330), (6, 331), (4, 333), (6, 332), (4, 334), (6, 333), (6, 334), (4, 336), (6, 335), (4, 337), (6, 336), (6, 337), (4, 339), (6, 338), (4, 340), (6, 339), (6, 340), (4, 342), (6, 341), (6, 342), (6, 342), (6, 343), (4, 345), (6, 344), (6, 345), (4, 347), (6, 346), (4, 348), (6, 347), (6, 348), (4, 350), (6, 349), (4, 351), (6, 350), (6, 351), (4, 353), (6, 352), (4, 354), (6, 353), (6, 354), (4, 356), (6, 355), (6, 356), (6, 356), (6, 357), (4, 359), (6, 358)]

def dt (q : ℕ) : ℕ × ℕ := certDT.getD (q - 27) (0, 0)

def Ncert (q : ℕ) : ℕ := Nb q (dt q).1 (dt q).2

theorem dt_lt : ∀ q ∈ Ico 27 601, (dt q).1 < q := by decide +kernel

def certSum : ℕ := ∑ q ∈ Ico 27 601, Ncert q * 2 ^ (600 - q)

theorem certSum_le : 10000 * certSum ≤ 38777 * 2 ^ 600 := by decide +kernel

end CollatzConjecture.InverseILossBound


namespace CollatzConjecture.InverseILossBound

open Finset

/-! ## Harmonic bound on one shell -/

theorem log_step (k : ℕ) (hk : 1 ≤ k) :
    1 / (2 * (3 * (k : ℝ) + 1)) ≤ (Real.log (3 * k + 1) - Real.log (3 * k - 2)) / 6 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < 3 * k - 2 := by linarith
  have h2 : (0 : ℝ) < 3 * k + 1 := by linarith
  have key : 3 / (3 * (k : ℝ) + 1) ≤ Real.log ((3 * k + 1) / (3 * k - 2)) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    rw [inv_div] at this
    calc 3 / (3 * (k : ℝ) + 1) = 1 - (3 * k - 2) / (3 * k + 1) := by field_simp; ring
      _ ≤ _ := this
  rw [Real.log_div h2.ne' h1.ne'] at key
  have e : 1 / (2 * (3 * (k : ℝ) + 1)) = (3 / (3 * k + 1)) / 6 := by field_simp; ring
  rw [e]
  linarith

theorem harmonic_ap (k0 : ℕ) (hk0 : 1 ≤ k0) : ∀ n : ℕ,
    ∑ k ∈ Ico k0 (k0 + n), 1 / (2 * (3 * (k : ℝ) + 1)) ≤
      (Real.log (3 * ((k0 + n : ℕ) : ℝ) - 2) - Real.log (3 * (k0 : ℝ) - 2)) / 6
  | 0 => by simp
  | n + 1 => by
    rw [show k0 + (n + 1) = (k0 + n) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have ih := harmonic_ap k0 hk0 n
    have hs := log_step (k0 + n) (by omega)
    have e : (3 * (((k0 + n + 1 : ℕ)) : ℝ) - 2) = 3 * ((k0 + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e]
    push_cast at hs ih ⊢
    linarith

theorem shell_mem {f : ℕ → ℕ} {L q i : ℕ} (hi : i ∈ shell f L q) :
    i < L ∧ i ∈ inputs f L ∧ 2 ^ (q - 1) < f i ∧ f i ≤ 2 ^ q := by
  simp only [shell, inputs, mem_filter, mem_range] at hi ⊢
  exact ⟨hi.1.1, hi.1, hi.2⟩

theorem shell_harmonic {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) (hd : Distinct f L) (q : ℕ)
    (hq : 3 ≤ q) :
    ∑ i ∈ shell f L q, 1 / (2 * (f i : ℝ)) ≤
      (Real.log (2 * ((2 ^ (q - 1) : ℕ) : ℝ)) - Real.log (((2 ^ (q - 1) : ℕ) : ℝ) - 2)) / 6 := by
  have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
  have ha4 : 4 ≤ 2 ^ (q - 1) := by
    have : 2 ^ 2 ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  generalize ha : 2 ^ (q - 1) = a at h2q ha4
  have hinj : Set.InjOn (fun i => (f i - 1) / 3) (shell f L q) := by
    intro i hi j hj hij
    obtain ⟨hiL, hii, -, -⟩ := shell_mem hi
    obtain ⟨hjL, hjj, -, -⟩ := shell_mem hj
    have h3i := input_mod3 hp hii
    have h3j := input_mod3 hp hjj
    simp only at hij
    exact hd i j hiL hjL (by omega)
  have hval : ∀ i ∈ shell f L q, (f i : ℝ) = 3 * (((f i - 1) / 3 : ℕ) : ℝ) + 1 := by
    intro i hi
    have h3 := input_mod3 hp (shell_mem hi).2.1
    have : f i = 3 * ((f i - 1) / 3) + 1 := by omega
    exact_mod_cast this
  have hk0 : 1 ≤ (a + 2) / 3 := by omega
  have hk01 : (a + 2) / 3 ≤ (2 * a - 1) / 3 + 1 := by omega
  calc ∑ i ∈ shell f L q, 1 / (2 * (f i : ℝ))
      = ∑ i ∈ shell f L q, 1 / (2 * (3 * (((f i - 1) / 3 : ℕ) : ℝ) + 1)) :=
        sum_congr rfl (fun i hi => by rw [hval i hi])
    _ = ∑ k ∈ (shell f L q).image (fun i => (f i - 1) / 3), 1 / (2 * (3 * (k : ℝ) + 1)) :=
        (sum_image (f := fun k : ℕ => 1 / (2 * (3 * (k : ℝ) + 1))) hinj).symm
    _ ≤ ∑ k ∈ Ico ((a + 2) / 3) ((a + 2) / 3 + ((2 * a - 1) / 3 + 1 - (a + 2) / 3)),
          1 / (2 * (3 * (k : ℝ) + 1)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          simp only [mem_image] at hk
          obtain ⟨i, hi, rfl⟩ := hk
          obtain ⟨-, hii, hlo, hhi⟩ := shell_mem hi
          have h3 := input_mod3 hp hii
          rw [ha] at hlo
          rw [h2q] at hhi
          simp only [mem_Ico]
          omega
        · intro k _ _; positivity
    _ ≤ (Real.log (3 * (((a + 2) / 3 + ((2 * a - 1) / 3 + 1 - (a + 2) / 3) : ℕ) : ℝ) - 2) -
          Real.log (3 * (((a + 2) / 3 : ℕ) : ℝ) - 2)) / 6 := harmonic_ap _ hk0 _
    _ ≤ _ := by
        have e1 : (a + 2) / 3 + ((2 * a - 1) / 3 + 1 - (a + 2) / 3) = (2 * a - 1) / 3 + 1 := by
          omega
        rw [e1]
        have hA1 : 3 * ((2 * a - 1) / 3 + 1) ≤ 2 * a + 2 := by omega
        have hA2 : 3 ≤ 3 * ((2 * a - 1) / 3 + 1) := by omega
        have hB1 : a ≤ 3 * ((a + 2) / 3) := by omega
        have hA1' : (3 * (((2 * a - 1) / 3 + 1 : ℕ) : ℝ)) ≤ 2 * a + 2 := by exact_mod_cast hA1
        have hA2' : (3 : ℝ) ≤ 3 * (((2 * a - 1) / 3 + 1 : ℕ) : ℝ) := by exact_mod_cast hA2
        have hB1' : (a : ℝ) ≤ 3 * (((a + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hB1
        have ha4' : (4 : ℝ) ≤ a := by exact_mod_cast ha4
        have l1 := Real.log_le_log (by linarith) (show 3 * (((2 * a - 1) / 3 + 1 : ℕ) : ℝ) - 2 ≤
          2 * (a : ℝ) by linarith)
        have l2 := Real.log_le_log (by linarith) (show (a : ℝ) - 2 ≤
          3 * (((a + 2) / 3 : ℕ) : ℝ) - 2 by linarith)
        linarith

theorem harmonic_numeric (A : ℝ) (hA : 8 ≤ A) :
    (Real.log (2 * A) - Real.log (A - 2)) / 6 ≤ 7 / 60 + 1 / (2 * A) := by
  have h1 : Real.log (2 * A) - Real.log (A - 2) = Real.log 2 + Real.log (A / (A - 2)) := by
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_div (by linarith) (by linarith)]
    ring
  have h2 : Real.log (A / (A - 2)) ≤ A / (A - 2) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hne : A - 2 ≠ 0 := by linarith
  have h3 : A / (A - 2) - 1 = 2 / (A - 2) := by rw [div_sub_one hne]; congr 1; ring
  have h4 := Real.log_two_lt_d9
  have h5 : 2 / (A - 2) / 6 ≤ 1 / (2 * A) := by
    rw [div_div, div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  rw [h1]
  linarith [h2, h3, h4, h5]

theorem harmonic_q3 :
    (Real.log (2 * ((2 ^ (3 - 1) : ℕ) : ℝ)) - Real.log (((2 ^ (3 - 1) : ℕ) : ℝ) - 2)) / 6 ≤
      7 / 60 + 1 / 2 ^ 3 := by
  have e : Real.log (2 * ((2 ^ (3 - 1) : ℕ) : ℝ)) - Real.log (((2 ^ (3 - 1) : ℕ) : ℝ) - 2) =
      2 * Real.log 2 := by
    norm_num
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  rw [e]
  have := Real.log_two_lt_d9
  norm_num
  linarith

/-! ## Card bounds per shell -/

theorem shell_sum_le_card {f : ℕ → ℕ} {L : ℕ} (q : ℕ) :
    ∑ i ∈ shell f L q, 1 / (2 * (f i : ℝ)) ≤ ((shell f L q).card : ℝ) / 2 ^ q := by
  have h : ∀ i ∈ shell f L q, 1 / (2 * (f i : ℝ)) ≤ 1 / 2 ^ q := by
    intro i hi
    obtain ⟨-, -, hlo, -⟩ := shell_mem hi
    have h2 : 2 ^ q ≤ 2 * f i := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp; omega
      · have : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
        omega
    have h2' : (2 : ℝ) ^ q ≤ 2 * (f i : ℝ) := by exact_mod_cast h2
    apply one_div_le_one_div_of_le (by positivity) h2'
  calc _ ≤ (shell f L q).card • (1 / (2 : ℝ) ^ q) := sum_le_card_nsmul _ _ _ h
    _ = _ := by rw [nsmul_eq_mul]; ring

theorem shell_two_card {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) (hd : Distinct f L) :
    (shell f L 2).card ≤ 1 := by
  have hinj : Set.InjOn f (shell f L 2) := by
    intro i hi j hj hij
    exact hd i j (shell_mem hi).1 (shell_mem hj).1 hij
  rw [← card_image_of_injOn hinj]
  apply card_le_of_modEq _ 2 2 3 (by norm_num)
  · intro x hx
    simp only [mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨-, -, hlo, hhi⟩ := shell_mem hi
    norm_num at hlo hhi
    omega
  · intro x hx y hy
    simp only [mem_image] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    unfold Nat.ModEq
    rw [input_mod3 hp (shell_mem hi).2.1, input_mod3 hp (shell_mem hj).2.1]

end CollatzConjecture.InverseILossBound


namespace CollatzConjecture.InverseILossBound

open Finset

set_option exponentiation.threshold 2000

/-! ## Shells beyond 600 -/

theorem bad_le (q t : ℕ) :
    ((badWords q t).card : ℝ) ≤ (5 / 2 : ℝ) ^ q / (3 / 2) ^ (t + 1) := by
  rw [badWords_card]
  push_cast
  have hsum : ∑ i ∈ range (q + 1), (q.choose i : ℝ) * (3 / 2) ^ i = (5 / 2) ^ q := by
    have := add_pow (3 / 2 : ℝ) 1 q
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at this
    rw [this]
    apply sum_congr rfl
    intro i _
    rw [one_pow, mul_one, mul_comm]
  rw [← hsum, sum_div]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · rw [mul_div_assoc]
    have h1 : (1 : ℝ) ≤ (3 / 2) ^ i / (3 / 2) ^ (t + 1) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hc : (0 : ℝ) ≤ q.choose i := by positivity
    nlinarith
  · positivity

theorem q_le_pow (q : ℕ) (hq : 2 ≤ q) : (q : ℝ) ≤ (1962 / 1000 : ℝ) ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    rw [pow_succ]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem tail_shell {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) (hd : Distinct f L)
    (hpos : ∀ i < L, 0 < f i) (q : ℕ) (hq : 601 ≤ q) :
    ((shell f L q).card : ℝ) / 2 ^ q ≤ 3 * (981 / 1000 : ℝ) ^ q := by
  have hc := shell_card hp hd hpos q 0 (3 * q / 5) (by omega)
  simp only [Nat.sub_zero, pow_zero, one_mul] at hc
  have hper : (2 ^ (q - 1) + 3 * 2 ^ q - 1) / (3 * 2 ^ q) = 1 := by
    have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
    have h1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hper, one_mul] at hc
  generalize ht : 3 * q / 5 = t at hc
  have hc' : ((shell f L q).card : ℝ) ≤ q + 3 ^ t + (5 / 2 : ℝ) ^ q / (3 / 2) ^ (t + 1) := by
    have h1 := bad_le q t
    have h2 : ((shell f L q).card : ℝ) ≤ q + 3 ^ t + (badWords q t).card := by exact_mod_cast hc
    linarith
  have r1 : (q : ℝ) / 2 ^ q ≤ (981 / 1000) ^ q := by
    rw [div_le_iff₀ (by positivity)]
    calc (q : ℝ) ≤ (1962 / 1000) ^ q := q_le_pow q (by omega)
      _ = (981 / 1000) ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
  have r2 : (3 : ℝ) ^ t / 2 ^ q ≤ (981 / 1000) ^ q := by
    have hA : ((3 : ℝ) ^ t) ^ 5 ≤ (27 : ℝ) ^ q := by
      rw [← pow_mul, show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hB : ((2 : ℝ) ^ q) ^ 5 = (32 : ℝ) ^ q := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hC : ((981 / 1000 : ℝ) ^ q) ^ 5 = ((981 / 1000 : ℝ) ^ 5) ^ q := by
      rw [← pow_mul, mul_comm, pow_mul]
    have h5 : ((3 : ℝ) ^ t / 2 ^ q) ^ 5 ≤ ((981 / 1000 : ℝ) ^ q) ^ 5 := by
      rw [div_pow, hB, hC, div_le_iff₀ (by positivity)]
      calc ((3 : ℝ) ^ t) ^ 5 ≤ 27 ^ q := hA
        _ = (27 / 32) ^ q * 32 ^ q := by rw [← mul_pow]; norm_num
        _ ≤ ((981 / 1000) ^ 5) ^ q * 32 ^ q := by gcongr; norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h5
  have r3 : (5 / 2 : ℝ) ^ q / (3 / 2) ^ (t + 1) / 2 ^ q ≤ (981 / 1000) ^ q := by
    have e : (5 / 2 : ℝ) ^ q / (3 / 2) ^ (t + 1) / 2 ^ q = (5 / 4 : ℝ) ^ q / (3 / 2) ^ (t + 1) := by
      rw [div_div, mul_comm, ← div_div, ← div_pow]; norm_num
    rw [e]
    have hA : ((3 / 2 : ℝ) ^ 3) ^ q ≤ ((3 / 2 : ℝ) ^ (t + 1)) ^ 5 := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : ((5 / 4 : ℝ) ^ q / (3 / 2) ^ (t + 1)) ^ 5 ≤ ((981 / 1000 : ℝ) ^ q) ^ 5 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc ((5 / 4 : ℝ) ^ q) ^ 5 = ((5 / 4 : ℝ) ^ 5 / (3 / 2) ^ 3) ^ q * ((3 / 2 : ℝ) ^ 3) ^ q := by
            rw [← mul_pow, div_mul_cancel₀ _ (by norm_num), ← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((981 / 1000 : ℝ) ^ 5) ^ q * ((3 / 2 : ℝ) ^ 3) ^ q := by gcongr; norm_num
        _ ≤ ((981 / 1000 : ℝ) ^ 5) ^ q * ((3 / 2 : ℝ) ^ (t + 1)) ^ 5 := by gcongr
        _ = ((981 / 1000 : ℝ) ^ q) ^ 5 * ((3 / 2 : ℝ) ^ (t + 1)) ^ 5 := by
            simp only [← pow_mul, mul_comm 5 q]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h5
  calc ((shell f L q).card : ℝ) / 2 ^ q
      ≤ (q + 3 ^ t + (5 / 2 : ℝ) ^ q / (3 / 2) ^ (t + 1)) / 2 ^ q := by gcongr
    _ = q / 2 ^ q + 3 ^ t / 2 ^ q + (5 / 2 : ℝ) ^ q / (3 / 2) ^ (t + 1) / 2 ^ q := by ring
    _ ≤ _ := by linarith

/-! ## Assembly -/

/-- The bound used for shell `q`. -/
noncomputable def B (q : ℕ) : ℝ :=
  if q < 27 then 7 / 60 + 1 / 2 ^ q
  else if q ≤ 600 then (Ncert q : ℝ) / 2 ^ q
  else 3 * (981 / 1000 : ℝ) ^ q

theorem shell_le_B {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) (hd : Distinct f L)
    (hpos : ∀ i < L, 0 < f i) (q : ℕ) (hq : 2 ≤ q) :
    ∑ i ∈ shell f L q, 1 / (2 * (f i : ℝ)) ≤ B q := by
  unfold B
  split_ifs with h1 h2
  · rcases (show q = 2 ∨ q = 3 ∨ 4 ≤ q by omega) with rfl | rfl | h4
    · calc _ ≤ ((shell f L 2).card : ℝ) / 2 ^ 2 := shell_sum_le_card 2
        _ ≤ 1 / 2 ^ 2 := by
            gcongr
            exact_mod_cast shell_two_card hp hd
        _ ≤ _ := by norm_num
    · exact (shell_harmonic hp hd 3 le_rfl).trans harmonic_q3
    · refine (shell_harmonic hp hd q (by omega)).trans ?_
      have hA : (8 : ℝ) ≤ ((2 ^ (q - 1) : ℕ) : ℝ) := by
        have : 2 ^ 3 ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast (show 8 ≤ 2 ^ (q - 1) by simpa using this)
      refine (harmonic_numeric _ hA).trans (le_of_eq ?_)
      have : (2 : ℝ) * ((2 ^ (q - 1) : ℕ) : ℝ) = 2 ^ q := by
        push_cast
        rw [← pow_succ']
        congr 1
        omega
      rw [this]
  · calc _ ≤ ((shell f L q).card : ℝ) / 2 ^ q := shell_sum_le_card q
      _ ≤ (Ncert q : ℝ) / 2 ^ q := by
          gcongr
          exact_mod_cast shell_card_Nb hp hd hpos q _ _ (dt_lt q (by simp; omega))
  · exact (shell_sum_le_card q).trans (tail_shell hp hd hpos q (by omega))

theorem input_ge_four {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) (hd : Distinct f L)
    (hpos : ∀ i < L, 0 < f i) {i : ℕ} (hi : i ∈ inputs f L) : 4 ≤ f i := by
  have h3 := input_mod3 hp hi
  simp only [inputs, mem_filter, mem_range] at hi
  by_contra h
  have h1 : f i = 1 := by have := hpos i hi.1; omega
  have hg := hp i hi.2.1
  unfold g at hg
  rw [if_neg (by omega)] at hg
  have h2 : f (i + 1) = 1 := by omega
  have := hd i (i + 1) hi.1 hi.2.1 (by rw [h1, h2])
  omega

theorem sum_head : ∑ q ∈ Ico 2 27, B q ≤ 3416667 / 1000000 := by
  rw [sum_congr rfl (fun q hq => by
    simp only [mem_Ico] at hq
    show B q = 7 / 60 + 1 / 2 ^ q
    simp [B, show q < 27 by omega])]
  simp only [sum_Ico_eq_sum_range, sum_range_succ, sum_range_zero]
  norm_num

theorem sum_mid : ∑ q ∈ Ico 27 601, B q ≤ 38777 / 10000 := by
  rw [sum_congr rfl (fun q hq => by
    simp only [mem_Ico] at hq
    show B q = (Ncert q : ℝ) / 2 ^ q
    simp [B, show ¬ q < 27 by omega, show q ≤ 600 by omega])]
  have e : ∑ q ∈ Ico 27 601, (Ncert q : ℝ) / 2 ^ q = (certSum : ℝ) / 2 ^ 600 := by
    rw [certSum]
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro q hq
    simp only [mem_Ico] at hq
    rw [show (2 : ℝ) ^ 600 = 2 ^ (600 - q) * 2 ^ q by rw [← pow_add]; congr 1; omega]
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have := certSum_le
  have h : (10000 : ℝ) * certSum ≤ 38777 * 2 ^ 600 := by exact_mod_cast this
  linarith

theorem sum_tail (Q : ℕ) : ∑ q ∈ Ico 601 Q, B q ≤ 1 / 500 := by
  rw [sum_congr rfl (fun q hq => by
    simp only [mem_Ico] at hq
    show B q = 3 * (981 / 1000 : ℝ) ^ q
    simp [B, show ¬ q < 27 by omega, show ¬ q ≤ 600 by omega])]
  rw [← mul_sum]
  have h := geom_sum_Ico_le_of_lt_one (m := 601) (n := Q) (x := (981 / 1000 : ℝ))
    (by norm_num) (by norm_num)
  have h2 : (981 / 1000 : ℝ) ^ 601 ≤ 1 / 100000 := by norm_num
  have h3 : (981 / 1000 : ℝ) ^ 601 / (1 - 981 / 1000) ≤ 1 / 1500 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

/-- The sum of the `I`-losses' logarithm bounds is below `7.3`. -/
theorem sum_inputs_le {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) (hd : Distinct f L)
    (hpos : ∀ i < L, 0 < f i) : ∑ i ∈ inputs f L, 1 / (2 * (f i : ℝ)) ≤ 73 / 10 := by
  set Q := max 601 ((inputs f L).sup f) with hQ
  have hsub : inputs f L ⊆ (Ico 2 (Q + 1)).biUnion (shell f L) := by
    intro i hi
    have h4 := input_ge_four hp hd hpos hi
    have hle : f i ≤ 2 ^ Nat.clog 2 (f i) := Nat.le_pow_clog (by norm_num) _
    have hlt : 2 ^ (Nat.clog 2 (f i)).pred < f i := Nat.pow_pred_clog_lt_self 2 (by omega)
    simp only [mem_biUnion, mem_Ico]
    refine ⟨Nat.clog 2 (f i), ⟨?_, ?_⟩, ?_⟩
    · by_contra hc
      have : 2 ^ Nat.clog 2 (f i) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have h1 : f i ≤ Q := le_trans (le_sup hi) (le_max_right _ _)
      have h2 : f i ≤ 2 ^ Q := le_trans h1 (Nat.lt_two_pow_self).le
      have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h2
      omega
    · simp only [shell, mem_filter]
      exact ⟨hi, by simpa [Nat.pred_eq_sub_one] using hlt, hle⟩
  have hdisj : (↑(Ico 2 (Q + 1)) : Set ℕ).PairwiseDisjoint (shell f L) := by
    intro q1 _ q2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨-, -, a1, b1⟩ := shell_mem h1
    obtain ⟨-, -, a2, b2⟩ := shell_mem h2
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : 2 ^ q1 ≤ 2 ^ (q2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ q2 ≤ 2 ^ (q1 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  calc ∑ i ∈ inputs f L, 1 / (2 * (f i : ℝ))
      ≤ ∑ i ∈ (Ico 2 (Q + 1)).biUnion (shell f L), 1 / (2 * (f i : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ q ∈ Ico 2 (Q + 1), ∑ i ∈ shell f L q, 1 / (2 * (f i : ℝ)) := sum_biUnion hdisj
    _ ≤ ∑ q ∈ Ico 2 (Q + 1), B q :=
        sum_le_sum (fun q hq => shell_le_B hp hd hpos q (by simp only [mem_Ico] at hq; omega))
    _ = ∑ q ∈ Ico 2 27, B q + ∑ q ∈ Ico 27 601, B q + ∑ q ∈ Ico 601 (Q + 1), B q := by
        rw [sum_Ico_consecutive _ (by norm_num : 2 ≤ 27) (by norm_num : 27 ≤ 601),
          sum_Ico_consecutive _ (by norm_num : 2 ≤ 601) (by omega : 601 ≤ Q + 1)]
    _ ≤ 3416667 / 1000000 + 38777 / 10000 + 1 / 500 := by
        linarith [sum_head, sum_mid, sum_tail (Q + 1)]
    _ ≤ 73 / 10 := by norm_num

theorem exp_bound : Real.exp (73 / 10) < 1500 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (3 / 10) ≤ 135 / 100 := by
    have := Real.exp_bound (x := 3 / 10) (by norm_num [abs_of_pos]) (n := 5) (by norm_num)
    rw [abs_le] at this
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith [this.2]
  have e : Real.exp (73 / 10) = Real.exp 1 ^ 7 * Real.exp (3 / 10) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  calc Real.exp 1 ^ 7 * Real.exp (3 / 10) ≤ 2.7182818286 ^ 7 * (135 / 100) := by
        gcongr
    _ < 1500 := by norm_num

/-- **Uniform inverse-I loss bound.** Let `f 0, …, f (L-1)` be pairwise distinct positive integers,
each a preimage of the previous one under the negative shortcut `p ↦ p/2` (even), `(3p-1)/2` (odd).
At each position `i` whose successor `f (i+1)` is odd (an inverse `I` letter with input `f i`),
the ratio `p/α` is multiplied by `1 + 1/(2 f i)`. The product of all these factors is below 1500,
whatever the length of the path. -/
theorem loss_lt_1500 {f : ℕ → ℕ} {L : ℕ} (hp : IsPath f L) (hd : Distinct f L)
    (hpos : ∀ i < L, 0 < f i) : ∏ i ∈ inputs f L, (1 + 1 / (2 * (f i : ℝ))) < 1500 := by
  calc ∏ i ∈ inputs f L, (1 + 1 / (2 * (f i : ℝ)))
      ≤ ∏ i ∈ inputs f L, Real.exp (1 / (2 * (f i : ℝ))) := by
        apply Finset.prod_le_prod₀ (fun i _ => by positivity)
        intro i _
        have := Real.add_one_le_exp (1 / (2 * (f i : ℝ)))
        linarith
    _ = Real.exp (∑ i ∈ inputs f L, 1 / (2 * (f i : ℝ))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (73 / 10) := Real.exp_le_exp.mpr (sum_inputs_le hp hd hpos)
    _ < 1500 := exp_bound

end CollatzConjecture.InverseILossBound

#print axioms CollatzConjecture.InverseILossBound.iterate_bound
#print axioms CollatzConjecture.InverseILossBound.modEq_of_word_eq
#print axioms CollatzConjecture.InverseILossBound.shell_card
#print axioms CollatzConjecture.InverseILossBound.badWords_card_fast
#print axioms CollatzConjecture.InverseILossBound.certSum_le
#print axioms CollatzConjecture.InverseILossBound.shell_harmonic
#print axioms CollatzConjecture.InverseILossBound.tail_shell
#print axioms CollatzConjecture.InverseILossBound.sum_inputs_le
#print axioms CollatzConjecture.InverseILossBound.exp_bound
#print axioms CollatzConjecture.InverseILossBound.loss_lt_1500
