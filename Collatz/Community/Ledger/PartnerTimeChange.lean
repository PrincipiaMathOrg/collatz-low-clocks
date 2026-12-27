import Collatz.Community.Ledger.GapTransfer

/-!
# Time-changed gap transfer (n-7c0c5cef4c, Section 3)

`GapTransfer.transfer` lets the partner `u` take exactly one odd step for each odd step of
`x`. Here `u` may take any number `k_i ≥ 0` of odd steps during the `i`-th odd step of `x`,
so the deficit of odd steps between the two orbits may be unbounded.

* `dvd_all`: if `2^(e_i) V_(i+1) = 3^(k_i) V_i + 2^(d_i) B_i` with `e_i ≥ 1` and
  `d_i ≤ e_i + d_(i+1)`, then `2^(d_i) ∣ V_i` for every `i` (valuation descent; no bound on
  `d`, `k`, `B` or `V`).
* `transfer`: with `2^(e_i) x_(i+1) = 3 x_i + 1`, `3 C_(i+1) = 3^(k_i) C_i` (so
  `C_i = c 3^(a_i)`, `a_(i+1) = a_i + k_i - 1`) and
  `2^(e_i) q_(i+1) = 3^(k_i) q_i + 2^(d_i) B_i - C_(i+1)`, the numbers
  `U_i = (C_i x_i + q_i) / 2^(d_i)` are integers with
  `2^(F_i) U_(i+1) = 3^(k_i) U_i + B_i`, `F_i = e_i + d_(i+1) - d_i`.
  With `k_i = 1`, `C_i = c`, `B_i = 1` this is the integrality part of `GapTransfer.transfer`.
* `decode`: the composite relation `2^(Σw) U' = 3^|w| U + blockConst w` of a block word `w` with
  positive gaps and odd `U'` is an exact walk of odd steps with gaps `w` (`OddWalk`).
  `transfer_blocks` puts the two together: if `u` moves infinitely often, every `U_i` is odd
  and the `i`-th block of `u` has exactly the gaps `W_i`.
* `unbounded_of_unbounded`, `bounded_of_bounded`: if `2^(d_i) ≤ K C_i` and
  `|q_i| ≤ Q 2^(d_i)`, an unbounded nonnegative `x` gives an unbounded `U`; if
  `C_i ≤ K 2^(d_i)` and `|q_i| ≤ Q 2^(d_i)`, a bounded `x` gives a bounded `U`.

The asymptotic comparison of n-7c0c5cef4c (type preserved when `d_n - a_n log₂ 3 = o(n)`) is
not formalized here; the two comparison lemmas use the cruder bounded normalisation.
-/

namespace CollatzConjecture.PartnerTimeChange

open GapTransfer (two_pow_mul_odd)

/-! ## Valuation descent -/

section Descent
variable {e d k : ℕ → ℕ} {V B : ℕ → ℤ}

/-- An exact power `2^a ‖ V_i` with `a < d_i` is impossible. -/
theorem no_low (he : ∀ i, 0 < e i)
    (hV : ∀ i, 2 ^ e i * V (i + 1) = 3 ^ k i * V i + 2 ^ d i * B i)
    (hd : ∀ i, d i ≤ e i + d (i + 1)) :
    ∀ (a i : ℕ) (w : ℤ), Odd w → V i = 2 ^ a * w → a < d i → False := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro i w hw hVi had
    obtain ⟨m, hm⟩ : ∃ m, d i = a + 1 + m := ⟨d i - a - 1, by clear * - had; omega⟩
    have ho : Odd (3 ^ k i * w + 2 * (2 ^ m * B i)) :=
      ((Odd.pow (by decide : Odd (3 : ℤ))).mul hw).add_even (even_two_mul _)
    have hrel : 2 ^ e i * V (i + 1) = 2 ^ a * (3 ^ k i * w + 2 * (2 ^ m * B i)) := by
      rw [hV, hVi, hm]; ring
    by_cases hea : e i ≤ a
    · obtain ⟨b, hb⟩ : ∃ b, a = e i + b := ⟨a - e i, by clear * - hea; omega⟩
      have hV' : V (i + 1) = 2 ^ b * (3 ^ k i * w + 2 * (2 ^ m * B i)) := by
        rw [hb, pow_add, mul_assoc] at hrel
        exact mul_left_cancel₀ (by positivity) hrel
      have hba : b < a := by rw [hb]; exact Nat.lt_add_of_pos_left (he i)
      have hbd : b < d (i + 1) := by have hdi := hd i; clear * - had hb hdi; omega
      exact ih b hba (i + 1) _ ho hV' hbd
    · obtain ⟨b, hb⟩ : ∃ b, e i = a + 1 + b := ⟨e i - a - 1, by clear * - hea; omega⟩
      have h3 : (2 : ℤ) ^ a * (2 * (2 ^ b * V (i + 1))) =
          2 ^ a * (3 ^ k i * w + 2 * (2 ^ m * B i)) := by
        rw [← hrel, hb]; ring
      have h2 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ a ≠ 0) h3
      obtain ⟨j, hj⟩ := ho
      have h4 : 2 * (2 ^ b * V (i + 1)) = 2 * j + 1 := h2.trans hj
      generalize 2 ^ b * V (i + 1) = X at h4
      clear * - h4
      omega

/-- **Valuation descent.** `2^(d_i)` divides every `V_i`. -/
theorem dvd_all (he : ∀ i, 0 < e i)
    (hV : ∀ i, 2 ^ e i * V (i + 1) = 3 ^ k i * V i + 2 ^ d i * B i)
    (hd : ∀ i, d i ≤ e i + d (i + 1)) (i : ℕ) : (2 : ℤ) ^ d i ∣ V i := by
  by_contra h
  have hne : V i ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
  obtain ⟨a, w, hw, hVw⟩ := two_pow_mul_odd hne
  rcases lt_or_ge a (d i) with had | had
  · exact no_low he hV hd a i w hw hVw had
  · exact h ⟨2 ^ (a - d i) * w, by rw [hVw, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' had]⟩

end Descent

/-! ## The time-changed transfer -/

/-- **Time-changed transfer** (n-7c0c5cef4c, Section 3). -/
theorem transfer (x q C B : ℕ → ℤ) (e d k : ℕ → ℕ) (he : ∀ i, 0 < e i)
    (hx : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1)
    (hC : ∀ i, 3 * C (i + 1) = 3 ^ k i * C i)
    (hq : ∀ i, 2 ^ e i * q (i + 1) = 3 ^ k i * q i + 2 ^ d i * B i - C (i + 1))
    (hd : ∀ i, d i ≤ e i + d (i + 1)) :
    ∃ U : ℕ → ℤ, ∀ i, C i * x i + q i = 2 ^ d i * U i ∧
      2 ^ (e i + d (i + 1) - d i) * U (i + 1) = 3 ^ k i * U i + B i := by
  set V : ℕ → ℤ := fun i => C i * x i + q i with hVdef
  have hV : ∀ i, 2 ^ e i * V (i + 1) = 3 ^ k i * V i + 2 ^ d i * B i := fun i => by
    simp only [hVdef]
    linear_combination C (i + 1) * hx i + hq i + x i * hC i
  have hdv := dvd_all he hV hd
  have hVu : ∀ j, V j = 2 ^ d j * (V j / 2 ^ d j) := fun j => (Int.mul_ediv_cancel' (hdv j)).symm
  refine ⟨fun i => V i / 2 ^ d i, fun i => ⟨hVu i, ?_⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero (d i) (two_ne_zero : (2 : ℤ) ≠ 0))
  have hf : d i + (e i + d (i + 1) - d i) = e i + d (i + 1) := by
    have := hd i; clear * - this; omega
  calc (2 : ℤ) ^ d i * (2 ^ (e i + d (i + 1) - d i) * (V (i + 1) / 2 ^ d (i + 1)))
      = 2 ^ e i * (2 ^ d (i + 1) * (V (i + 1) / 2 ^ d (i + 1))) := by
        rw [← mul_assoc, ← pow_add, hf, pow_add, mul_assoc]
    _ = 2 ^ e i * V (i + 1) := by rw [← hVu (i + 1)]
    _ = 3 ^ k i * V i + 2 ^ d i * B i := hV i
    _ = 2 ^ d i * (3 ^ k i * (V i / 2 ^ d i) + B i) := by
        conv_lhs => rw [hVu i]
        ring

/-- The one-step case recovers the integrality part of `GapTransfer.transfer`. -/
theorem transfer_one (c : ℤ) (x q : ℕ → ℤ) (e d : ℕ → ℕ) (he : ∀ i, 0 < e i)
    (hx : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1)
    (hq : ∀ i, 2 ^ e i * q (i + 1) = 3 * q i + 2 ^ d i - c)
    (hd : ∀ i, d i ≤ e i + d (i + 1)) :
    ∃ U : ℕ → ℤ, ∀ i, c * x i + q i = 2 ^ d i * U i ∧
      2 ^ (e i + d (i + 1) - d i) * U (i + 1) = 3 * U i + 1 := by
  obtain ⟨U, hU⟩ := transfer x q (fun _ => c) (fun _ => 1) e d (fun _ => 1) he hx
    (fun _ => by ring) (fun i => by rw [hq i]; ring) hd
  exact ⟨U, fun i => ⟨(hU i).1, by rw [(hU i).2]; ring⟩⟩

/-! ## Decoding a block into exact odd steps -/

/-- The constant of the composite map of the block word `w`:
`2^(Σw) u' = 3^|w| u + blockConst w`. -/
def blockConst : List ℕ → ℤ
  | [] => 0
  | f :: w => 3 ^ w.length + 2 ^ f * blockConst w

/-- Exact odd steps with gaps `w` from `u` to `v`: each intermediate value is odd. -/
def OddWalk : ℤ → List ℕ → ℤ → Prop
  | u, [], v => u = v
  | u, f :: w, v => ∃ y, 2 ^ f * y = 3 * u + 1 ∧ Odd y ∧ OddWalk y w v

theorem blockConst_odd {w : List ℕ} (hw : ∀ f ∈ w, 0 < f) (ne : w ≠ []) :
    Odd (blockConst w) := by
  obtain ⟨f, w, rfl⟩ := List.exists_cons_of_ne_nil ne
  have hf : 0 < f := hw f List.mem_cons_self
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by clear * - hf; omega⟩
  show Odd (3 ^ w.length + 2 ^ (g + 1) * blockConst w)
  exact (Odd.pow (by decide : Odd (3 : ℤ))).add_even
    ⟨2 ^ g * blockConst w, by rw [pow_succ]; ring⟩

/-- A step whose block has a positive total gap and an odd constant starts at an odd value. -/
theorem odd_of_step {F k : ℕ} {U U' B : ℤ} (hF : 0 < F) (hB : Odd B)
    (h : 2 ^ F * U' = 3 ^ k * U + B) : Odd U := by
  obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by clear * - hF; omega⟩
  rcases Int.even_or_odd U with hU | hU
  · exfalso
    have hl : Even ((2 : ℤ) ^ (g + 1) * U') := ⟨2 ^ g * U', by rw [pow_succ]; ring⟩
    have hr : Odd (3 ^ k * U + B) := (hU.mul_left _).add_odd hB
    rw [h] at hl
    exact (Int.not_even_iff_odd.mpr hr) hl
  · exact hU

/-- **Decoding.** The composite relation of a block word with positive gaps and odd endpoint
is an exact walk of odd steps. -/
theorem decode : ∀ (w : List ℕ) (U U' : ℤ), (∀ f ∈ w, 0 < f) → Odd U' →
    2 ^ w.sum * U' = 3 ^ w.length * U + blockConst w → OddWalk U w U'
  | [], U, U', _, _, h => by
    show U = U'
    have h' : (2 : ℤ) ^ 0 * U' = 3 ^ 0 * U + 0 := h
    rw [pow_zero, pow_zero, one_mul, one_mul, add_zero] at h'
    exact h'.symm
  | f :: w, U, U', hw, hU', h => by
    have hf : 0 < f := hw f List.mem_cons_self
    have hw' : ∀ g ∈ w, 0 < g := fun g m => hw g (List.mem_cons_of_mem _ m)
    have h1 : 2 ^ f * (2 ^ w.sum * U' - blockConst w) = 3 ^ w.length * (3 * U + 1) := by
      have h0 : (2 : ℤ) ^ (f + w.sum) * U' =
          3 ^ (w.length + 1) * U + (3 ^ w.length + 2 ^ f * blockConst w) := h
      rw [pow_add, pow_succ] at h0
      linear_combination h0
    have hcop : IsCoprime ((2 : ℤ) ^ f) (3 ^ w.length) :=
      IsCoprime.pow (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    have hdvd : (2 : ℤ) ^ f ∣ 3 * U + 1 :=
      hcop.dvd_of_dvd_mul_left ⟨_, h1.symm⟩
    obtain ⟨y, hy⟩ := hdvd
    have hrest : 2 ^ w.sum * U' = 3 ^ w.length * y + blockConst w := by
      have h2 : (2 : ℤ) ^ f * (2 ^ w.sum * U' - blockConst w) = 2 ^ f * (3 ^ w.length * y) := by
        rw [h1, hy]; ring
      have h3 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ f ≠ 0) h2
      linear_combination h3
    have hyodd : Odd y := by
      cases w with
      | nil =>
        have h4 : (2 : ℤ) ^ 0 * U' = 3 ^ 0 * y + 0 := hrest
        rw [pow_zero, pow_zero, one_mul, one_mul, add_zero] at h4
        exact h4 ▸ hU'
      | cons g w =>
        exact odd_of_step (F := (g :: w).sum) (k := (g :: w).length)
          (Nat.lt_of_lt_of_le (hw' g List.mem_cons_self) (List.le_sum_of_mem List.mem_cons_self))
          (blockConst_odd hw' (List.cons_ne_nil _ _)) hrest
    exact ⟨y, hy.symm, hyodd, decode w y U' hw' hU' hrest⟩

/-- **Time-changed transfer with exact blocks.** Let `W_i` be the gap word of `u` during the
`i`-th odd step of `x` (possibly empty), with positive gaps, and suppose `u` moves infinitely
often. Then every `U_i = (C_i x_i + q_i) / 2^(d_i)` is an odd integer and `u` goes from `U_i`
to `U_(i+1)` by exactly the odd steps `W_i`. -/
theorem transfer_blocks (x q C : ℕ → ℤ) (e d : ℕ → ℕ) (W : ℕ → List ℕ) (he : ∀ i, 0 < e i)
    (hx : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1)
    (hC : ∀ i, 3 * C (i + 1) = 3 ^ (W i).length * C i)
    (hq : ∀ i, 2 ^ e i * q (i + 1) =
      3 ^ (W i).length * q i + 2 ^ d i * blockConst (W i) - C (i + 1))
    (hd : ∀ i, d i + (W i).sum = e i + d (i + 1))
    (hgap : ∀ i, ∀ f ∈ W i, 0 < f) (hmove : ∀ i, ∃ j, i ≤ j ∧ W j ≠ []) :
    ∃ U : ℕ → ℤ, ∀ i, C i * x i + q i = 2 ^ d i * U i ∧ Odd (U i) ∧
      OddWalk (U i) (W i) (U (i + 1)) := by
  obtain ⟨U, hU⟩ := transfer x q C (fun i => blockConst (W i)) e d (fun i => (W i).length) he hx
    hC hq (fun i => by have := hd i; clear * - this; omega)
  have hF : ∀ i, e i + d (i + 1) - d i = (W i).sum := fun i => by
    have := hd i; clear * - this; omega
  have hstep : ∀ i, 2 ^ (W i).sum * U (i + 1) = 3 ^ (W i).length * U i + blockConst (W i) :=
    fun i => by rw [← hF i]; exact (hU i).2
  have hstay : ∀ i, W i = [] → U (i + 1) = U i := fun i h => by
    have h' := hstep i
    rw [h] at h'
    have h'' : (2 : ℤ) ^ 0 * U (i + 1) = 3 ^ 0 * U i + 0 := h'
    rw [pow_zero, pow_zero, one_mul, one_mul, add_zero] at h''
    exact h''
  have hodd_at : ∀ i, W i ≠ [] → Odd (U i) := fun i ne =>
    odd_of_step (F := (W i).sum) (k := (W i).length)
      (by
        obtain ⟨f, w, hfw⟩ := List.exists_cons_of_ne_nil ne
        have hf := hgap i f (by rw [hfw]; exact List.mem_cons_self)
        rw [hfw, List.sum_cons]
        clear * - hf
        omega)
      (blockConst_odd (hgap i) ne) (hstep i)
  have hodd : ∀ n i, W (i + n) ≠ [] → Odd (U i) := by
    intro n
    induction n with
    | zero => exact fun i h => hodd_at i h
    | succ n ih =>
      intro i h
      by_cases h0 : W i = []
      · rw [← hstay i h0]
        exact ih (i + 1) (by rw [show i + 1 + n = i + (n + 1) by omega]; exact h)
      · exact hodd_at i h0
  have hU_odd : ∀ i, Odd (U i) := fun i => by
    obtain ⟨j, hij, hj⟩ := hmove i
    exact hodd (j - i) i (by rw [Nat.add_sub_cancel' hij]; exact hj)
  exact ⟨U, fun i => ⟨(hU i).1, hU_odd i,
    decode (W i) (U i) (U (i + 1)) (hgap i) (hU_odd (i + 1)) (hstep i)⟩⟩

/-! ## Comparison of types under bounded normalisation -/

/-- If `2^(d_i) ≤ K C_i` and `|q_i| ≤ Q 2^(d_i)`, an unbounded nonnegative `x` gives an
unbounded `U`. -/
theorem unbounded_of_unbounded {x q C U : ℕ → ℤ} {d : ℕ → ℕ} {K Q : ℤ} (hK : 0 < K)
    (hCK : ∀ i, 2 ^ d i ≤ K * C i) (hqQ : ∀ i, |q i| ≤ Q * 2 ^ d i) (hx0 : ∀ i, 0 ≤ x i)
    (hV : ∀ i, C i * x i + q i = 2 ^ d i * U i) (hxu : ∀ M, ∃ i, M ≤ x i) :
    ∀ M, ∃ i, M ≤ U i := by
  intro M
  obtain ⟨i, hi⟩ := hxu (K * M + K * Q)
  refine ⟨i, ?_⟩
  have hp : (0 : ℤ) < 2 ^ d i := by positivity
  have h1 : 2 ^ d i * x i ≤ K * C i * x i := mul_le_mul_of_nonneg_right (hCK i) (hx0 i)
  have h2 : -(Q * 2 ^ d i) ≤ q i := neg_le_of_abs_le (hqQ i)
  have h3 : 2 ^ d i * (K * M) ≤ 2 ^ d i * (K * U i) := by
    have h4 : K * (C i * x i + q i) = K * (2 ^ d i * U i) := by rw [hV i]
    nlinarith
  have h5 : K * M ≤ K * U i := le_of_mul_le_mul_left h3 hp
  exact le_of_mul_le_mul_left h5 hK

/-- If `C_i ≤ K 2^(d_i)` and `|q_i| ≤ Q 2^(d_i)`, a nonnegative `x` bounded by `X` gives
`U_i ≤ K X + Q`. -/
theorem bounded_of_bounded {x q C U : ℕ → ℤ} {d : ℕ → ℕ} {K Q X : ℤ} (hK : 0 ≤ K)
    (hCK : ∀ i, C i ≤ K * 2 ^ d i) (hqQ : ∀ i, |q i| ≤ Q * 2 ^ d i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ X)
    (hV : ∀ i, C i * x i + q i = 2 ^ d i * U i) : ∀ i, U i ≤ K * X + Q := by
  intro i
  have hp : (0 : ℤ) < 2 ^ d i := by positivity
  have h1 : C i * x i ≤ K * 2 ^ d i * x i := mul_le_mul_of_nonneg_right (hCK i) (hx i).1
  have h2 : K * 2 ^ d i * x i ≤ K * 2 ^ d i * X :=
    mul_le_mul_of_nonneg_left (hx i).2 (mul_nonneg hK hp.le)
  have h3 : q i ≤ Q * 2 ^ d i := le_of_abs_le (hqQ i)
  have h4 : 2 ^ d i * U i ≤ 2 ^ d i * (K * X + Q) := by
    rw [← hV i]; nlinarith
  exact le_of_mul_le_mul_left h4 hp

#print axioms no_low
#print axioms dvd_all
#print axioms transfer
#print axioms transfer_one
#print axioms blockConst_odd
#print axioms odd_of_step
#print axioms decode
#print axioms transfer_blocks
#print axioms unbounded_of_unbounded
#print axioms bounded_of_bounded

end CollatzConjecture.PartnerTimeChange
