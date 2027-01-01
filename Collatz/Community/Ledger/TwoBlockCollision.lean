import Collatz.Community.Ledger.FirstPassageMultiplicity
import Collatz.Community.Ledger.AffineOddCount

/-!
# Two-block count from a collision bound (twoblock Lemma 2)

`Tm`, `oc`, `pinning`, `ET` are the landed definitions of `FirstPassageMultiplicity`
(`Tm x = x/2` or `(3x+1)/2`; `oc t x` = odd letters among the first `t` steps;
`ET X Y T = #{x ∈ [X,2X) : ∀ i ≤ T, 2Y ≤ Tm^[i] x}`), so the bound below is a bound on the
`E_T(X,Y)` term of `transfer`.

Words are indexed by residues (Terras): the parity word of length `k` is a bijection
`[0,2^k) → {0,1}^k`, `r_w` is the residue with word `w`, `y_w = Tm^[k] r_w`.

* `V k J = {r < 2^k : oc k r = J}` (the word class `V_{k,J}`; `card_V`: its size is `C(k,J)`).
* `Coll n k J = #{(r,r') ∈ V k J ² : y_r ≡ y_r' (mod 2^n)}` (`Coll_n(V_{k,J})`).
* `Wset n k' J = {q < 2^n : 2^{4(n+k')} ≤ 8·3^{4(J + oc n q)}}`: the second-block words `s`
  with `θ|s| ≥ n − h_J − 1/2`, `h_J = θJ − k' + 1/4` (that inequality is
  `θ(J+|s|) ≥ n + k' − 3/4`, i.e. `3^{4(J+|s|)} ≥ 2^{4(n+k')−3}`); `card_Wset`: its size is
  `Σ_{i ≤ n, 2^{4(n+k')} ≤ 8·3^{4(J+i)}} C(n,i)`, the number of such words.
* `Jset k k' = {J ≤ k : 2^{4k'} ≤ 2·3^{4J}}`, i.e. `J ≥ (k' − 1/4)/θ`.

Main results, for `Z = 2^k`, `Y = 2^{k'}`, `k + n ≤ Y` (`T = k+n ≤ Y`; no other hypothesis):
* `affine` (F1): `Tm^[t] (r + 2^t u) = Tm^[t] r + 3^{oc t r} u` and `oc t (r + 2^t u) = oc t r`.
* `ET_eq_sum`: `E_{k+n}(Z,Y) = Σ_{J ∈ Jset} E_J` (`E_J` = survivors with `J` odd first-block letters).
* `EJ_le_choose`: `E_J ≤ C(k,J)`; `EJ_sq_le`: `E_J² ≤ |Wset_J|·Coll_n(V_{k,J})`
  (`EJ_sq_le_sharp` with the smaller set `Wsharp`, `2^{4(n+k')} < 2·3^{4(J+|s|)}`).
* `two_block_count`: `E_{k+n}(Z,Y) ≤ Σ_{J ∈ Jset} min{C(k,J), √(|Wset_J|·Coll_n(V_{k,J}))}`.
-/

namespace CollatzConjecture.Ledger.TwoBlockCollision

open Finset CollatzConjecture.Ledger.FirstPassageMultiplicity

/-! ## F1: the affine landing map -/

lemma Tm_add_even {r m : ℕ} (h : r % 2 = 0) : Tm (r + 2 * m) = Tm r + m := by
  unfold Tm; split_ifs <;> omega

lemma Tm_add_odd {r m : ℕ} (h : r % 2 = 1) : Tm (r + 2 * m) = Tm r + 3 * m := by
  unfold Tm; split_ifs <;> omega

/-- **F1.** `Tm^[t] (r + 2^t u) = Tm^[t] r + 3^{oc t r}·u`, with the same parity word. -/
theorem affine (t : ℕ) : ∀ r u : ℕ,
    Tm^[t] (r + 2 ^ t * u) = Tm^[t] r + 3 ^ (oc t r) * u ∧ oc t (r + 2 ^ t * u) = oc t r := by
  induction t with
  | zero => intro r u; simp [oc]
  | succ t ih =>
    intro r u
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oc_succ, oc_succ]
    have e2 : r + 2 ^ (t + 1) * u = r + 2 * (2 ^ t * u) := by ring
    have hpar : (r + 2 * (2 ^ t * u)) % 2 = r % 2 := by omega
    rw [e2, hpar]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have hz : (if r % 2 = 1 then 1 else 0) = 0 := by simp [h]
      rw [Tm_add_even h, hz, add_zero]
      exact ih (Tm r) u
    · rw [Tm_add_odd h, show 3 * (2 ^ t * u) = 2 ^ t * (3 * u) by ring]
      obtain ⟨h1, h2⟩ := ih (Tm r) (3 * u)
      refine ⟨?_, by rw [h2]⟩
      rw [h1]; simp only [h, ite_true]; ring

/-- Odd letters are additive over concatenated blocks. -/
theorem oc_add (n : ℕ) : ∀ k a : ℕ, oc (k + n) a = oc k a + oc n (Tm^[k] a) := by
  intro k
  induction k with
  | zero => intro a; simp only [Nat.zero_add, Function.iterate_zero, id]; simp [oc]
  | succ k ih =>
    intro a
    rw [show k + 1 + n = (k + n) + 1 by omega, oc_succ, oc_succ, ih,
      Function.iterate_succ_apply]
    ring

/-! ## Bridge to the landed binomial count -/

lemma Tm_eq_shortcut : Tm = CollatzConjecture.shortcutStep := by
  funext x
  unfold Tm CollatzConjecture.shortcutStep
  by_cases h : x % 2 = 0
  · simp [h, Nat.even_iff]
  · simp [h, Nat.even_iff]

lemma oc_eq_oddCount : ∀ t x : ℕ, oc t x = CollatzConjecture.SignedPrefixGate.oddCount t x
  | 0, x => by simp [oc, CollatzConjecture.SignedPrefixGate.oddCount]
  | t + 1, x => by
    rw [oc_succ, CollatzConjecture.SignedPrefixGate.oddCount, oc_eq_oddCount t, ← Tm_eq_shortcut]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have : Even x := Nat.even_iff.mpr h
      simp [h, this]
    · have : ¬ Even x := by rw [Nat.even_iff]; omega
      simp [h, this]; omega

/-! ## The objects of Lemma 2 -/

/-- The word class `V_{k,J}`, indexed by residues `r < 2^k` (Terras). -/
def V (k J : ℕ) : Finset ℕ := (range (2 ^ k)).filter (fun r => oc k r = J)

/-- `Coll_n(V_{k,J}) = #{(w,w') ∈ V_{k,J}² : y_w ≡ y_w' (mod 2^n)}`, `y_w = Tm^[k] r_w`. -/
def Coll (n k J : ℕ) : ℕ :=
  ((V k J ×ˢ V k J).filter (fun p => Tm^[k] p.1 % 2 ^ n = Tm^[k] p.2 % 2 ^ n)).card

/-- twoblock's `𝔚_J`: `θ(J + |s|) ≥ n + k' − 3/4`, cleared: `2^{4(n+k')} ≤ 8·3^{4(J+|s|)}`. -/
def Wset (n k' J : ℕ) : Finset ℕ :=
  (range (2 ^ n)).filter (fun q => 2 ^ (4 * (n + k')) ≤ 8 * 3 ^ (4 * (J + oc n q)))

/-- A smaller set that still contains every surviving second word. -/
def Wsharp (n k' J : ℕ) : Finset ℕ :=
  (range (2 ^ n)).filter (fun q => 2 ^ (4 * (n + k')) < 2 * 3 ^ (4 * (J + oc n q)))

/-- The range of first-block densities: `θJ ≥ k' − 1/4`, cleared. -/
def Jset (k k' : ℕ) : Finset ℕ := (range (k + 1)).filter (fun J => 2 ^ (4 * k') ≤ 2 * 3 ^ (4 * J))

/-- The survivors `a ∈ [2^k, 2^{k+1})`, `a_i ≥ 2·2^{k'}` for `i ≤ k+n`, with `oc k a = J`. -/
def SJ (k k' n J : ℕ) : Finset ℕ :=
  ((Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => ∀ i ≤ k + n, 2 * 2 ^ k' ≤ Tm^[i] x)).filter
    (fun a => oc k a = J)

lemma Wsharp_subset (n k' J : ℕ) : Wsharp n k' J ⊆ Wset n k' J := by
  intro q hq
  simp only [Wsharp, Wset, mem_filter] at hq ⊢
  exact ⟨hq.1, by omega⟩

/-! ## Cardinalities -/

/-- `|V_{k,J}| = C(k,J)` (from the landed `AffineOddCount.exact_count_window`). -/
theorem card_V (k J : ℕ) : (V k J).card = k.choose J := by
  have := CollatzConjecture.AffineOddCount.exact_count_window k 0 1 0 J (by norm_num)
  rw [← this, V, range_eq_Ico, zero_add]
  congr 1
  apply filter_congr
  intro r _
  rw [oc_eq_oddCount, zero_add, one_mul]

/-- Residues with a condition on the number of odd letters, counted by words. -/
theorem card_filter_oc (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (2 ^ n)).filter (fun q => P (oc n q))).card =
      ∑ i ∈ (range (n + 1)).filter P, n.choose i := by
  rw [card_eq_sum_card_fiberwise (f := fun q => oc n q) (t := (range (n + 1)).filter P)]
  · refine sum_congr rfl fun i hi => ?_
    rw [← card_V, V, filter_filter]
    congr 1
    apply filter_congr
    intro q _
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]; exact (mem_filter.mp hi).2
  · intro q hq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hq ⊢
    exact ⟨Nat.lt_succ_of_le (oc_le n q), hq.2⟩

/-- `|𝔚_J|` is the number of words `s ∈ {0,1}^n` with `2^{4(n+k')} ≤ 8·3^{4(J+|s|)}`. -/
theorem card_Wset (n k' J : ℕ) : (Wset n k' J).card =
    ∑ i ∈ (range (n + 1)).filter (fun i => 2 ^ (4 * (n + k')) ≤ 8 * 3 ^ (4 * (J + i))),
      n.choose i := by
  unfold Wset
  exact card_filter_oc n (fun i => 2 ^ (4 * (n + k')) ≤ 8 * 3 ^ (4 * (J + i)))

/-! ## The constant: `(1 + 1/(6Y))^{4m} < 2` for `m ≤ Y` -/

lemma exp_two_thirds_lt : Real.exp (2 / 3) < 2 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  by_contra h
  push Not at h
  have : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  nlinarith

lemma key_pow {Y m : ℕ} (hY : 1 ≤ Y) (hm : m ≤ Y) : (6 * Y + 1) ^ (4 * m) < 2 * (6 * Y) ^ (4 * m) := by
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hmr : (m : ℝ) ≤ Y := by exact_mod_cast hm
  have hD : (0 : ℝ) < 6 * Y := by linarith
  have h1 : (6 * Y + 1 : ℝ) = (6 * Y) * (1 + 1 / (6 * Y)) := by field_simp
  have h2 : (1 + 1 / (6 * Y : ℝ)) ^ m ≤ Real.exp (1 / 6) := by
    calc (1 + 1 / (6 * Y : ℝ)) ^ m ≤ (Real.exp (1 / (6 * Y))) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (6 * Y : ℝ))]
      _ = Real.exp (m * (1 / (6 * Y))) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 6) := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_iff₀ hD]
          linarith
  have h3 : ((1 + 1 / (6 * Y : ℝ)) ^ m) ^ 4 < 2 := by
    calc ((1 + 1 / (6 * Y : ℝ)) ^ m) ^ 4 ≤ Real.exp (1 / 6) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h2 4
      _ = Real.exp (2 / 3) := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2 := exp_two_thirds_lt
  have hP : (0 : ℝ) < (6 * Y) ^ (4 * m) := by positivity
  have : (((6 * Y + 1) ^ (4 * m) : ℕ) : ℝ) < ((2 * (6 * Y) ^ (4 * m) : ℕ) : ℝ) := by
    push_cast
    rw [h1, mul_pow, mul_comm 4 m, pow_mul (1 + 1 / (6 * (Y : ℝ))), ← mul_comm 4 m]
    nlinarith
  exact_mod_cast this

lemma fourth {A B Y m : ℕ} (hY : 1 ≤ Y) (hm : m ≤ Y)
    (h : A * (6 * Y) ^ m < B * (6 * Y + 1) ^ m) : A ^ 4 < 2 * B ^ 4 := by
  have hk := key_pow hY hm
  have h4 : (A * (6 * Y) ^ m) ^ 4 < (B * (6 * Y + 1) ^ m) ^ 4 :=
    Nat.pow_lt_pow_left h (by norm_num)
  have e1 : (A * (6 * Y) ^ m) ^ 4 = A ^ 4 * (6 * Y) ^ (4 * m) := by
    rw [mul_pow, ← pow_mul, mul_comm m 4]
  have e2 : (B * (6 * Y + 1) ^ m) ^ 4 = B ^ 4 * (6 * Y + 1) ^ (4 * m) := by
    rw [mul_pow, ← pow_mul, mul_comm m 4]
  rw [e1, e2] at h4
  have : A ^ 4 * (6 * Y) ^ (4 * m) < 2 * B ^ 4 * (6 * Y) ^ (4 * m) := by
    calc _ < B ^ 4 * (6 * Y + 1) ^ (4 * m) := h4
      _ ≤ B ^ 4 * (2 * (6 * Y) ^ (4 * m)) := Nat.mul_le_mul_left _ hk.le
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right this

/-! ## Survivors -/

/-- A survivor's first block has `θJ > k' − 1/4` and its two blocks together have
`θ(J + |s|) > n + k' − 1/4` (cleared, fourth powers). -/
theorem surv_facts {k k' n a : ℕ} (hT : k + n ≤ 2 ^ k') (ha : a ∈ Ico (2 ^ k) (2 * 2 ^ k))
    (hs : ∀ i ≤ k + n, 2 * 2 ^ k' ≤ Tm^[i] a) :
    2 ^ (4 * k') < 2 * 3 ^ (4 * oc k a) ∧
      2 ^ (4 * (n + k')) < 2 * 3 ^ (4 * (oc k a + oc n (Tm^[k] a))) := by
  have hY : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
  rw [mem_Ico] at ha
  have h3 : ∀ j : ℕ, 0 < 3 ^ j := fun j => by positivity
  have h6 : ∀ j : ℕ, 0 < (6 * 2 ^ k' + 1) ^ j := fun j => by positivity
  constructor
  · have hp := (pinning (2 ^ k') k a (fun i hi => hs i (by omega))).2
    have hb := hs k (by omega)
    have hJ : oc k a ≤ 2 ^ k' := (oc_le k a).trans (by omega)
    have h : 2 ^ k' * (6 * 2 ^ k') ^ (oc k a) < 3 ^ (oc k a) * (6 * 2 ^ k' + 1) ^ (oc k a) := by
      have : 2 ^ (k + 1) * (2 ^ k' * (6 * 2 ^ k') ^ (oc k a)) <
          2 ^ (k + 1) * (3 ^ (oc k a) * (6 * 2 ^ k' + 1) ^ (oc k a)) := by
        calc 2 ^ (k + 1) * (2 ^ k' * (6 * 2 ^ k') ^ (oc k a))
            = 2 ^ k * (2 * 2 ^ k') * (6 * 2 ^ k') ^ (oc k a) := by ring
          _ ≤ 2 ^ k * Tm^[k] a * (6 * 2 ^ k') ^ (oc k a) := by gcongr
          _ ≤ 3 ^ (oc k a) * a * (6 * 2 ^ k' + 1) ^ (oc k a) := hp
          _ < 3 ^ (oc k a) * (2 * 2 ^ k) * (6 * 2 ^ k' + 1) ^ (oc k a) := by
              apply Nat.mul_lt_mul_of_pos_right _ (h6 _)
              exact Nat.mul_lt_mul_of_pos_left ha.2 (h3 _)
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_left this
    have := fourth hY hJ h
    rwa [← pow_mul, ← pow_mul, mul_comm k' 4, mul_comm (oc k a) 4] at this
  · have hp := (pinning (2 ^ k') (k + n) a (fun i hi => hs i (by omega))).2
    have hb := hs (k + n) le_rfl
    have hm : oc (k + n) a ≤ 2 ^ k' := (oc_le (k + n) a).trans hT
    set m := oc (k + n) a with hmdef
    have h : 2 ^ (n + k') * (6 * 2 ^ k') ^ m < 3 ^ m * (6 * 2 ^ k' + 1) ^ m := by
      have : 2 ^ (k + 1) * (2 ^ (n + k') * (6 * 2 ^ k') ^ m) <
          2 ^ (k + 1) * (3 ^ m * (6 * 2 ^ k' + 1) ^ m) := by
        calc 2 ^ (k + 1) * (2 ^ (n + k') * (6 * 2 ^ k') ^ m)
            = 2 ^ (k + n) * (2 * 2 ^ k') * (6 * 2 ^ k') ^ m := by ring
          _ ≤ 2 ^ (k + n) * Tm^[k + n] a * (6 * 2 ^ k') ^ m := by gcongr
          _ ≤ 3 ^ m * a * (6 * 2 ^ k' + 1) ^ m := hp
          _ < 3 ^ m * (2 * 2 ^ k) * (6 * 2 ^ k' + 1) ^ m := by
              apply Nat.mul_lt_mul_of_pos_right _ (h6 _)
              exact Nat.mul_lt_mul_of_pos_left ha.2 (h3 _)
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_left this
    have := fourth hY hm h
    rw [← pow_mul, ← pow_mul, mul_comm (n + k') 4, mul_comm m 4, hmdef, oc_add] at this
    exact this

/-- First block of `a ∈ [2^k, 2^{k+1})`: `a = r + 2^k`, same word, `a_k = y_r + 3^J`; the second
block's word depends only on `a_k mod 2^n`. -/
theorem blocks {k n a : ℕ} (ha : a ∈ Ico (2 ^ k) (2 * 2 ^ k)) :
    a - 2 ^ k < 2 ^ k ∧ oc k (a - 2 ^ k) = oc k a ∧
      Tm^[k] a = Tm^[k] (a - 2 ^ k) + 3 ^ (oc k a) ∧
      oc n (Tm^[k] a) = oc n (Tm^[k] a % 2 ^ n) := by
  rw [mem_Ico] at ha
  obtain ⟨h1, h2⟩ := affine k (a - 2 ^ k) 1
  have ea : a - 2 ^ k + 2 ^ k * 1 = a := by omega
  rw [ea] at h1 h2
  refine ⟨by omega, h2.symm, by rw [h1, mul_one, h2], ?_⟩
  obtain ⟨-, h4⟩ := affine n (Tm^[k] a % 2 ^ n) (Tm^[k] a / 2 ^ n)
  rwa [Nat.mod_add_div] at h4

/-! ## Cauchy–Schwarz over the residues of `𝔚` -/

/-- For any `W ⊆ [0,2^n)`: `#{r ∈ V_{k,J} : (y_r + 3^J) mod 2^n ∈ W}² ≤ |W|·Coll_n(V_{k,J})`. -/
theorem cs_bound (k n J : ℕ) (W : Finset ℕ) (hW : W ⊆ range (2 ^ n)) :
    ((V k J).filter (fun r => (Tm^[k] r + 3 ^ J) % 2 ^ n ∈ W)).card ^ 2 ≤ W.card * Coll n k J := by
  set f : ℕ → ℕ := fun r => (Tm^[k] r + 3 ^ J) % 2 ^ n with hf
  set N : ℕ → ℕ := fun q => ((V k J).filter (fun r => f r = q)).card with hN
  set A := (V k J).filter (fun r => f r ∈ W) with hA
  have hAN : A.card ≤ ∑ q ∈ W, N q := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := W)]
    · apply sum_le_sum
      intro q _
      apply card_le_card
      intro r hr
      simp only [hA, mem_filter] at hr ⊢
      exact ⟨hr.1.1, hr.2⟩
    · intro r hr
      simp only [hA, coe_filter, Set.mem_ofPred_eq] at hr
      exact hr.2
  have hColl : Coll n k J = ∑ q ∈ range (2 ^ n), N q ^ 2 := by
    have e : Coll n k J = ((V k J ×ˢ V k J).filter (fun p => f p.1 = f p.2)).card := by
      unfold Coll
      congr 1
      apply filter_congr
      intro p _
      exact ⟨fun h => Nat.ModEq.add_right _ h, fun h => Nat.ModEq.add_right_cancel' _ h⟩
    rw [e, card_eq_sum_card_fiberwise (f := fun p => f p.1) (t := range (2 ^ n))]
    · refine sum_congr rfl fun q _ => ?_
      rw [sq, hN]
      simp only
      rw [← card_product]
      congr 1
      ext ⟨r, r'⟩
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
      · rintro ⟨⟨h1, h4⟩, h2, h5⟩
        exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
    · intro p _
      simp only [coe_range, Set.mem_Iio, hf]
      exact Nat.mod_lt _ (by positivity)
  calc A.card ^ 2 ≤ (∑ q ∈ W, N q) ^ 2 := Nat.pow_le_pow_left hAN 2
    _ ≤ W.card * ∑ q ∈ W, N q ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ W.card * ∑ q ∈ range (2 ^ n), N q ^ 2 :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset hW)
    _ = W.card * Coll n k J := by rw [hColl]

/-- Survivors with first-block density `J` inject (by `a ↦ a − 2^k`) into the words `r ∈ V_{k,J}`
whose landing residue `y_r + 3^J mod 2^n` has its second word in `Wsharp`. -/
theorem SJ_le (k k' n J : ℕ) (hT : k + n ≤ 2 ^ k') :
    (SJ k k' n J).card ≤
      ((V k J).filter (fun r => (Tm^[k] r + 3 ^ J) % 2 ^ n ∈ Wsharp n k' J)).card := by
  apply card_le_card_of_injOn (fun a => a - 2 ^ k)
  · intro a ha
    have ha := Finset.mem_coe.mp ha
    simp only [SJ, mem_filter] at ha
    obtain ⟨⟨ha, hs⟩, hJ⟩ := ha
    obtain ⟨b1, b2, b3, b4⟩ := blocks (n := n) ha
    obtain ⟨-, s2⟩ := surv_facts hT ha hs
    rw [Finset.mem_coe]
    simp only [V, Wsharp, mem_filter, mem_range]
    refine ⟨⟨b1, b2.trans hJ⟩, ?_, ?_⟩
    · rw [← hJ, ← b3]; exact Nat.mod_lt _ (by positivity)
    · rw [← hJ, ← b3, ← b4]; exact s2
  · intro a ha a' ha' h
    have ha := Finset.mem_coe.mp ha
    have ha' := Finset.mem_coe.mp ha'
    simp only [SJ, mem_filter, mem_Ico] at ha ha'
    simp only at h
    omega

/-! ## Lemma 2 -/

/-- `E_{k+n}(2^k, 2^{k'})` splits over the first-block densities `J ∈ Jset`. -/
theorem ET_eq_sum (k k' n : ℕ) (hT : k + n ≤ 2 ^ k') :
    ET (2 ^ k) (2 ^ k') (k + n) = ∑ J ∈ Jset k k', (SJ k k' n J).card := by
  unfold ET
  rw [card_eq_sum_card_fiberwise (f := fun a => oc k a) (t := Jset k k')]
  · rfl
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq] at ha
    simp only [Jset, coe_filter, Set.mem_ofPred_eq, mem_range]
    exact ⟨Nat.lt_succ_of_le (oc_le k a), (surv_facts hT ha.1 ha.2).1.le⟩

theorem EJ_le_choose (k k' n J : ℕ) (hT : k + n ≤ 2 ^ k') : (SJ k k' n J).card ≤ k.choose J :=
  (SJ_le k k' n J hT).trans ((card_filter_le _ _).trans (card_V k J).le)

theorem EJ_sq_le_sharp (k k' n J : ℕ) (hT : k + n ≤ 2 ^ k') :
    (SJ k k' n J).card ^ 2 ≤ (Wsharp n k' J).card * Coll n k J :=
  (Nat.pow_le_pow_left (SJ_le k k' n J hT) 2).trans
    (cs_bound k n J _ (filter_subset _ _))

/-- **Per-`J` Cauchy–Schwarz**: `E_J² ≤ |𝔚_J|·Coll_n(V_{k,J})`. -/
theorem EJ_sq_le (k k' n J : ℕ) (hT : k + n ≤ 2 ^ k') :
    (SJ k k' n J).card ^ 2 ≤ (Wset n k' J).card * Coll n k J :=
  (EJ_sq_le_sharp k k' n J hT).trans
    (Nat.mul_le_mul_right _ (card_le_card (Wsharp_subset n k' J)))

/-- **twoblock Lemma 2.** For `Z = 2^k`, `Y = 2^{k'}`, `k + n ≤ Y`:
`E_{k+n}(Z,Y) ≤ Σ_{J ≥ (k'−1/4)/θ} min{C(k,J), (|𝔚_J|·Coll_n(V_{k,J}))^{1/2}}`. -/
theorem two_block_count (k k' n : ℕ) (hT : k + n ≤ 2 ^ k') :
    (ET (2 ^ k) (2 ^ k') (k + n) : ℝ) ≤
      ∑ J ∈ Jset k k', min ((k.choose J : ℕ) : ℝ)
        (Real.sqrt (((Wset n k' J).card : ℝ) * (Coll n k J : ℝ))) := by
  rw [ET_eq_sum k k' n hT]
  push_cast
  apply sum_le_sum
  intro J _
  apply le_min
  · exact_mod_cast EJ_le_choose k k' n J hT
  · apply le_trans (le_abs_self _)
    apply Real.abs_le_sqrt
    exact_mod_cast EJ_sq_le k k' n J hT

/-- The same with the smaller second-word set `Wsharp` (`2^{4(n+k')} < 2·3^{4(J+|s|)}`). -/
theorem two_block_count_sharp (k k' n : ℕ) (hT : k + n ≤ 2 ^ k') :
    (ET (2 ^ k) (2 ^ k') (k + n) : ℝ) ≤
      ∑ J ∈ Jset k k', min ((k.choose J : ℕ) : ℝ)
        (Real.sqrt (((Wsharp n k' J).card : ℝ) * (Coll n k J : ℝ))) := by
  rw [ET_eq_sum k k' n hT]
  push_cast
  apply sum_le_sum
  intro J _
  apply le_min
  · exact_mod_cast EJ_le_choose k k' n J hT
  · apply le_trans (le_abs_self _)
    apply Real.abs_le_sqrt
    exact_mod_cast EJ_sq_le_sharp k k' n J hT

end CollatzConjecture.Ledger.TwoBlockCollision
