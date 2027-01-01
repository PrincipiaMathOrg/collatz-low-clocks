import Collatz.Community.Ledger.IntegerTritTrace

/-!
# The 3-adic Syrac energy is monotone and unbounded

`h n x = 3ⁿ · P(Syrac(ℤ/3ⁿ) = x mod 3ⁿ)` is jtsonis's `TaoDensity.h` (`g_n` in the notes).
Its normalized energy is `E n = 3⁻ⁿ ∑_{x<3ⁿ} (h n x)²` (`‖g_n‖₂²` for Haar measure).

From the landed exact recursion `IntegerTritTrace.trit_step`
`h (j+1) y = ½ h (j+1) (2y) + G j y`, `G j y = [y ≡ 2 (3)] · (3/2) h j ((2y-1)/3)`:

* `energy_eq` (exact): `E (j+1) = E j + 4/(3·3^(j+1)) · cross j`,
  `cross j = ∑_{y<3^(j+1)} h (j+1) (2y) · G j y ≥ 0` (diagonal coefficient exactly 1).
* `energy_mono`: `E j ≤ E (j+1)` (struct-descent finding 1).
* `cross_ge` / `energy_gain_lag`: with the lag correlations
  `cor j d = ∑_{x<3^j} h j x · h j (ψᵈ x)`, `ψᵈ x = 4ᵈ x + (4ᵈ-1)/3` (`ψ x = 4x+1`),
  `E j + (1/4)^k · cor j (k+1) / (2·3^j) ≤ E (j+1)`.
* `exists_big_cor` (finite form of critic-249's disjoint-translates argument):
  for `M ≥ 1` some lag `1 ≤ k+1 ≤ M` has `cor j (k+1) ≥ 3^j (M+1-E j)/M`
  (Cauchy–Schwarz on `∑_{d≤M} h j ∘ ψᵈ`, whose mean is `M+1`).
* `energy_gain`: `E j + (M+1-E j)/(2M·4^(M-1)) ≤ E (j+1)` for every `M ≥ 1`.
* `energy_unbounded`, `energy_tendsto`: `E n → ∞`. So the Syrac law has no `L²` density on ℤ₃
  (critic-249 item 3), proved here at finite levels without measure theory.
-/

namespace CollatzConjecture.Ceiling.SyracEnergyGrowth
open Finset Filter CollatzConjecture.TaoDensity CollatzConjecture.Ceiling.IntegerTritTrace

/-- Normalized energy `‖g_n‖₂² = 3⁻ⁿ ∑_{x<3ⁿ} h n x ²`. -/
noncomputable def E (n : ℕ) : ℝ := (∑ x ∈ range (3 ^ n), h n x ^ 2) / 3 ^ n

/-- `ψᵈ x = 4ᵈ x + (4ᵈ - 1)/3`, the `d`-th iterate of `ψ x = 4x + 1`. -/
def psi (d x : ℕ) : ℕ := 4 ^ d * x + (4 ^ d - 1) / 3

/-- Lag-`d` correlation `∑_{x<3ⁿ} h n x · h n (ψᵈ x)`. -/
noncomputable def cor (n d : ℕ) : ℝ := ∑ x ∈ range (3 ^ n), h n x * h n (psi d x)

/-- The input term of `trit_step`. -/
noncomputable def G (j y : ℕ) : ℝ := if y % 3 = 2 then 3 / 2 * h j (inputAt y) else 0

/-- The cross term. -/
noncomputable def cross (j : ℕ) : ℝ := ∑ y ∈ range (3 ^ (j + 1)), h (j + 1) (2 * y) * G j y

lemma step (j y : ℕ) : h (j + 1) y = 1 / 2 * h (j + 1) (2 * y) + G j y := trit_step j y

lemma G_nonneg (j y : ℕ) : 0 ≤ G j y := by
  unfold G; split_ifs
  · exact mul_nonneg (by norm_num) (h_nonneg _ _)
  · exact le_refl _

lemma E_nonneg (n : ℕ) : 0 ≤ E n :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

lemma four_pow_mod (d : ℕ) : 4 ^ d % 3 = 1 := by
  rw [Nat.pow_mod]; norm_num

/-- Affine reindexing of one period. -/
lemma sum_affine (n c e : ℕ) (hc : ¬ 3 ∣ c) (f : ℕ → ℝ) (hf : ∀ x, f (x % 3 ^ n) = f x) :
    ∑ x ∈ range (3 ^ n), f (c * x + e) = ∑ x ∈ range (3 ^ n), f x := by
  set F : ZMod (3 ^ n) → ℝ := fun u => f u.val with hF
  have key : ∀ a : ℕ, f a = F (a : ZMod (3 ^ n)) := fun a => by
    rw [hF]; simp only [ZMod.val_natCast, hf]
  have c3 : c.Coprime 3 := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hc)
  have u : IsUnit ((c : ℕ) : ZMod (3 ^ n)) := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_right n c3)
  simp_rw [key]
  push_cast
  rw [sum_range_zmod n (fun v => F (c * v + e)), sum_range_zmod n F]
  exact Fintype.sum_equiv ((Units.mulLeft u.unit).trans (Equiv.addRight (e : ZMod (3 ^ n)))) _ _
    fun x => by simp

lemma sum_three (Q : ℕ) (φ : ℕ → ℝ) :
    ∑ y ∈ range (3 * Q), φ y = ∑ k ∈ range Q, (φ (3 * k) + φ (3 * k + 1) + φ (3 * k + 2)) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show 3 * (Q + 1) = 3 * Q + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    ring

/-- Sum over the class `2 mod 3` of one period. -/
lemma sum_two_class (j : ℕ) (φ : ℕ → ℝ) :
    ∑ y ∈ range (3 ^ (j + 1)), (if y % 3 = 2 then φ y else 0) = ∑ k ∈ range (3 ^ j), φ (3 * k + 2) := by
  rw [pow_succ', sum_three]
  refine sum_congr rfl fun k _ => ?_
  have a : ¬ (3 * k) % 3 = 2 := by omega
  have b : ¬ (3 * k + 1) % 3 = 2 := by omega
  have c : (3 * k + 2) % 3 = 2 := by omega
  rw [ite_eq_right a, ite_eq_right b, ite_eq_left c]; ring

lemma inputAt_class (k : ℕ) : inputAt (3 * k + 2) = 2 * k + 1 := by unfold inputAt; omega

lemma h_sq_periodic (n x : ℕ) : h n (x % 3 ^ n) ^ 2 = h n x ^ 2 := by rw [h_reduce]

lemma psi_mod (n d x : ℕ) : h n (psi d (x % 3 ^ n)) = h n (psi d x) := by
  apply h_congr; unfold psi; push_cast; rw [ZMod.natCast_mod]

lemma four_pow_not_dvd (d : ℕ) : ¬ 3 ∣ 4 ^ d := by
  intro hd; have := four_pow_mod d; omega

/-- `∑ (G j y)² = (9/4) ∑ (h j x)²`. -/
lemma G_sq_sum (j : ℕ) :
    ∑ y ∈ range (3 ^ (j + 1)), G j y ^ 2 = 9 / 4 * ∑ x ∈ range (3 ^ j), h j x ^ 2 := by
  have e : ∀ y, G j y ^ 2 = if y % 3 = 2 then 9 / 4 * h j (inputAt y) ^ 2 else 0 := fun y => by
    unfold G; split_ifs <;> ring
  simp_rw [e]
  rw [sum_two_class, mul_sum]
  simp_rw [inputAt_class]
  have := sum_affine j 2 1 (by omega) (fun x => 9 / 4 * h j x ^ 2) fun x => by simp only [h_sq_periodic]
  simpa using this

/-- `ψ` along the input map: `inputAt (4ᵈ y) = ψᵈ (inputAt y)` on the class `2 mod 3`. -/
lemma inputAt_four_pow (d k : ℕ) : inputAt (4 ^ d * (3 * k + 2)) = psi d (inputAt (3 * k + 2)) := by
  rw [inputAt_class]
  obtain ⟨t, ht⟩ : ∃ t, 4 ^ d = 3 * t + 1 := ⟨4 ^ d / 3, by have := four_pow_mod d; omega⟩
  unfold psi inputAt
  rw [ht]
  have e : 2 * ((3 * t + 1) * (3 * k + 2)) = 3 * ((3 * t + 1) * (2 * k + 1) + t) + 1 := by ring
  rw [e, show 3 * t + 1 - 1 = 3 * t by omega, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num),
    Nat.mul_div_cancel_left _ (by norm_num)]

lemma GG_sum (j d : ℕ) :
    ∑ y ∈ range (3 ^ (j + 1)), G j y * G j (4 ^ d * y) = 9 / 4 * cor j d := by
  have e : ∀ y, G j y * G j (4 ^ d * y) =
      if y % 3 = 2 then 9 / 4 * (h j (inputAt y) * h j (inputAt (4 ^ d * y))) else 0 := fun y => by
    unfold G
    by_cases hy : y % 3 = 2
    · have : (4 ^ d * y) % 3 = 2 := by rw [Nat.mul_mod, four_pow_mod, hy]
      rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left this]; ring
    · rw [ite_eq_right hy, ite_eq_right hy]; ring
  simp_rw [e]
  rw [sum_two_class, cor, mul_sum]
  refine (sum_congr rfl fun k _ => by rw [inputAt_four_pow, inputAt_class]).trans ?_
  have := sum_affine j 2 1 (by omega) (fun x => 9 / 4 * (h j x * h j (psi d x))) fun x => by
    simp only [h_reduce, psi_mod]
  simpa using this

/-- Exact energy identity: diagonal coefficient `1`, plus the cross term. -/
theorem energy_eq (j : ℕ) : E (j + 1) = E j + 4 / (3 * 3 ^ (j + 1)) * cross j := by
  have perm : ∑ y ∈ range (3 ^ (j + 1)), h (j + 1) (2 * y) ^ 2 = ∑ y ∈ range (3 ^ (j + 1)), h (j + 1) y ^ 2 := by
    have := sum_affine (j + 1) 2 0 (by omega) (fun x => h (j + 1) x ^ 2) fun x => h_sq_periodic _ x
    simpa using this
  have e1 : ∀ y, h (j + 1) y ^ 2 = 1 / 4 * h (j + 1) (2 * y) ^ 2 + h (j + 1) (2 * y) * G j y + G j y ^ 2 :=
    fun y => by rw [step j y]; ring
  have tot : ∑ y ∈ range (3 ^ (j + 1)), h (j + 1) y ^ 2 =
      1 / 4 * ∑ y ∈ range (3 ^ (j + 1)), h (j + 1) y ^ 2 + cross j + 9 / 4 * ∑ x ∈ range (3 ^ j), h j x ^ 2 := by
    conv_lhs => rw [sum_congr rfl fun y _ => e1 y]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, perm, G_sq_sum, cross]
  unfold E
  have p : (3 : ℝ) ^ (j + 1) = 3 * 3 ^ j := by ring
  rw [p]
  field_simp
  linarith

lemma cross_nonneg (j : ℕ) : 0 ≤ cross j :=
  sum_nonneg fun _ _ => mul_nonneg (h_nonneg _ _) (G_nonneg _ _)

/-- `‖g_n‖₂²` is nondecreasing (struct-descent finding 1). -/
theorem energy_mono (j : ℕ) : E j ≤ E (j + 1) := by
  rw [energy_eq]
  have := cross_nonneg j
  have : 0 ≤ 4 / (3 * 3 ^ (j + 1) : ℝ) * cross j := mul_nonneg (by positivity) this
  linarith

theorem energy_monotone : Monotone E := monotone_nat_of_le_succ energy_mono

lemma quarter_le (j y : ℕ) : 1 / 4 * h (j + 1) (4 * y) ≤ h (j + 1) y := by
  have a := step j y
  have b := step j (2 * y)
  rw [show 2 * (2 * y) = 4 * y by ring] at b
  linarith [G_nonneg j y, G_nonneg j (2 * y)]

lemma ladder (j : ℕ) : ∀ i y, (1 / 4 : ℝ) ^ i * G j (4 ^ i * y) ≤ h (j + 1) y := by
  intro i
  induction i with
  | zero => intro y; have := step j y; simp only [pow_zero, one_mul]; linarith [h_nonneg (j + 1) (2 * y)]
  | succ i ih =>
    intro y
    have := ih (4 * y)
    rw [show 4 ^ i * (4 * y) = 4 ^ (i + 1) * y by ring] at this
    have q := quarter_le j y
    rw [pow_succ]
    nlinarith

/-- Lower bound for the cross term by one lag correlation. -/
theorem cross_ge (j k : ℕ) : 1 / 2 * (1 / 4) ^ k * (9 / 4 * cor j (k + 1)) ≤ cross j := by
  rw [← GG_sum, mul_sum, cross]
  refine sum_le_sum fun y _ => ?_
  have a : 1 / 2 * h (j + 1) (4 * y) ≤ h (j + 1) (2 * y) := by
    have b := step j (2 * y)
    rw [show 2 * (2 * y) = 4 * y by ring] at b
    linarith [G_nonneg j (2 * y)]
  have l := ladder j k (4 * y)
  rw [show 4 ^ k * (4 * y) = 4 ^ (k + 1) * y by ring] at l
  have g := G_nonneg j y
  have : 1 / 2 * (1 / 4 : ℝ) ^ k * G j (4 ^ (k + 1) * y) ≤ h (j + 1) (2 * y) := by linarith
  nlinarith

theorem energy_gain_lag (j k : ℕ) : E j + (1 / 4 : ℝ) ^ k * cor j (k + 1) / (2 * 3 ^ j) ≤ E (j + 1) := by
  rw [energy_eq]
  have c := cross_ge j k
  have p : (3 : ℝ) ^ (j + 1) = 3 * 3 ^ j := by ring
  rw [p]
  have hp : (0 : ℝ) < 3 ^ j := by positivity
  have : (1 / 4 : ℝ) ^ k * cor j (k + 1) / (2 * 3 ^ j) = 4 / (3 * (3 * 3 ^ j)) * (1 / 2 * (1 / 4) ^ k * (9 / 4 * cor j (k + 1))) := by
    field_simp; ring
  rw [this]
  have := mul_le_mul_of_nonneg_left c (by positivity : (0 : ℝ) ≤ 4 / (3 * (3 * 3 ^ j)))
  linarith

/-! ## Cauchy–Schwarz over lags -/

lemma psi_comp {d e : ℕ} (hde : d ≤ e) (x : ℕ) : psi e x = psi (e - d) (psi d x) := by
  obtain ⟨s, hs⟩ : ∃ s, 4 ^ d = 3 * s + 1 := ⟨4 ^ d / 3, by have := four_pow_mod d; omega⟩
  obtain ⟨t, ht⟩ : ∃ t, 4 ^ (e - d) = 3 * t + 1 := ⟨4 ^ (e - d) / 3, by have := four_pow_mod (e - d); omega⟩
  have he : 4 ^ e = (3 * t + 1) * (3 * s + 1) := by rw [← ht, ← hs, ← pow_add, Nat.sub_add_cancel hde]
  unfold psi
  rw [he, hs, ht]
  have e1 : (3 * t + 1) * (3 * s + 1) - 1 = 3 * (3 * t * s + s + t) := by
    have : (3 * t + 1) * (3 * s + 1) = 3 * (3 * t * s + s + t) + 1 := by ring
    omega
  rw [e1, show 3 * s + 1 - 1 = 3 * s by omega, show 3 * t + 1 - 1 = 3 * t by omega]
  simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
  ring

/-- Pair sum `T d e = ∑_x h j (ψᵈ x) · h j (ψᵉ x)`. -/
noncomputable def pairSum (j d e : ℕ) : ℝ := ∑ x ∈ range (3 ^ j), h j (psi d x) * h j (psi e x)

lemma pairSum_lt {j d e : ℕ} (hde : d ≤ e) : pairSum j d e = cor j (e - d) := by
  unfold pairSum cor
  simp_rw [psi_comp hde]
  have := sum_affine j (4 ^ d) ((4 ^ d - 1) / 3) (four_pow_not_dvd d)
    (fun x => h j x * h j (psi (e - d) x)) fun x => by simp only [h_reduce, psi_mod]
  simpa [psi] using this

lemma pairSum_comm (j d e : ℕ) : pairSum j d e = pairSum j e d := by
  unfold pairSum; exact sum_congr rfl fun _ _ => mul_comm _ _

lemma pairSum_diag (j d : ℕ) : pairSum j d d = 3 ^ j * E j := by
  have := pairSum_lt (j := j) (le_refl d)
  rw [this, Nat.sub_self]
  unfold cor E psi
  simp only [pow_zero, one_mul, Nat.sub_self, Nat.zero_div, add_zero]
  field_simp

lemma mass_psi (j d : ℕ) : ∑ x ∈ range (3 ^ j), h j (psi d x) = 3 ^ j := by
  have := sum_affine j (4 ^ d) ((4 ^ d - 1) / 3) (four_pow_not_dvd d) (h j) (h_reduce j)
  unfold psi; rw [this, h_sum]

/-- Finite form of critic-249's argument: some lag `≤ M` carries correlation `≥ 3^j (M+1-E)/M`. -/
theorem exists_big_cor (j M : ℕ) (hM : 1 ≤ M) :
    ∃ k < M, (3 : ℝ) ^ j * ((M + 1 - E j) / M) ≤ cor j (k + 1) := by
  have ne : (range M).Nonempty := ⟨0, by simp; omega⟩
  set m := (range M).sup' ne fun k => cor j (k + 1) with hm
  obtain ⟨k, hk, hkm⟩ := exists_mem_eq_sup' ne fun k => cor j (k + 1)
  refine ⟨k, mem_range.mp hk, ?_⟩
  rw [← hkm, ← hm]
  set Q : ℝ := 3 ^ j with hQ
  have Qpos : 0 < Q := by positivity
  set S : ℕ → ℝ := fun x => ∑ d ∈ range (M + 1), h j (psi d x) with hS
  -- total mass
  have tot : ∑ x ∈ range (3 ^ j), S x = (M + 1) * Q := by
    rw [hS, sum_comm]; simp_rw [mass_psi]; rw [sum_const, card_range]; ring
  -- Cauchy–Schwarz
  have cs := sq_sum_le_card_mul_sum_sq (s := range (3 ^ j)) (f := S)
  rw [tot, card_range] at cs
  push_cast at cs
  -- expand the squares
  have expand : ∑ x ∈ range (3 ^ j), S x ^ 2 =
      ∑ d ∈ range (M + 1), ∑ e ∈ range (M + 1), pairSum j d e := by
    unfold pairSum
    simp_rw [hS, sq, sum_mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
  -- off-diagonal pairs are at most m
  have off : ∀ d ∈ range (M + 1), ∀ e ∈ range (M + 1), d ≠ e → pairSum j d e ≤ m := by
    intro d hd e he hne
    simp only [mem_range] at hd he
    have key : ∀ a b, a < b → b < M + 1 → pairSum j a b ≤ m := fun a b hab hb => by
      rw [pairSum_lt hab.le, show b - a = (b - a - 1) + 1 by omega]
      exact le_sup' (fun k => cor j (k + 1)) (mem_range.mpr (by omega))
    rcases lt_or_gt_of_ne hne with c | c
    · exact key d e c he
    · rw [pairSum_comm]; exact key e d c hd
  have row : ∀ d ∈ range (M + 1), ∑ e ∈ range (M + 1), pairSum j d e ≤ Q * E j + M * m := by
    intro d hd
    rw [← add_sum_erase _ _ hd, pairSum_diag]
    have := sum_le_card_nsmul ((range (M + 1)).erase d) (fun e => pairSum j d e) m
      fun e he => off d hd e (mem_of_mem_erase he) (ne_of_mem_erase he).symm
    rw [card_erase_of_mem hd, card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have all := sum_le_sum row
  rw [sum_const, card_range, nsmul_eq_mul] at all
  rw [expand] at cs
  push_cast at all
  -- (M+1)²Q² ≤ Q (M+1) (Q E + M m)
  have h1 : ((M : ℝ) + 1) ^ 2 * Q ^ 2 ≤ Q * (((M : ℝ) + 1) * (Q * E j + M * m)) := by
    calc ((M : ℝ) + 1) ^ 2 * Q ^ 2 = ((M + 1) * Q) ^ 2 := by ring
      _ ≤ Q * _ := cs
      _ ≤ _ := mul_le_mul_of_nonneg_left all Qpos.le
  have Mpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : ((M : ℝ) + 1) * Q ≤ Q * E j + M * m := by
    have : 0 < Q * ((M : ℝ) + 1) := by positivity
    nlinarith
  rw [mul_div_assoc', div_le_iff₀ Mpos]
  nlinarith

/-- One-level gain with an explicit constant, for every `M ≥ 1`. -/
theorem energy_gain (j M : ℕ) (hM : 1 ≤ M) :
    E j + (M + 1 - E j) / (2 * M * 4 ^ (M - 1)) ≤ E (j + 1) := by
  obtain ⟨k, hk, hc⟩ := exists_big_cor j M hM
  have g := energy_gain_lag j k
  have Q : (0 : ℝ) < 3 ^ j := by positivity
  have Mpos : (0 : ℝ) < M := by exact_mod_cast hM
  by_cases s : M + 1 - E j ≤ 0
  · have : (M + 1 - E j) / (2 * M * 4 ^ (M - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg s (by positivity)
    linarith [energy_mono j]
  · push Not at s
    have c0 : 0 ≤ (M + 1 - E j) / M := div_nonneg s.le Mpos.le
    -- (1/4)^k ≥ (1/4)^(M-1) = 1/4^(M-1)
    have pk : (1 / 4 : ℝ) ^ (M - 1) ≤ (1 / 4) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e1 : (M + 1 - E j) / (2 * M * 4 ^ (M - 1)) = (1 / 4 : ℝ) ^ (M - 1) * ((M + 1 - E j) / M) / 2 := by
      rw [one_div_pow]; field_simp
    have e2 : (1 / 4 : ℝ) ^ k * cor j (k + 1) / (2 * 3 ^ j) ≥ (1 / 4 : ℝ) ^ k * ((M + 1 - E j) / M) / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
      have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (1 / 4) ^ k)
      nlinarith
    have e3 : (1 / 4 : ℝ) ^ (M - 1) * ((M + 1 - E j) / M) / 2 ≤ (1 / 4 : ℝ) ^ k * ((M + 1 - E j) / M) / 2 := by
      have := mul_le_mul_of_nonneg_right pk c0
      linarith
    linarith

/-- `‖g_n‖₂²` is unbounded. -/
theorem energy_unbounded (B : ℝ) : ∃ n, B < E n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM⟩ : ∃ M : ℕ, max B 1 ≤ M := exists_nat_ge _
  have M1 : 1 ≤ M := by exact_mod_cast (le_max_right B 1).trans hM
  have Mpos : (0 : ℝ) < M := by exact_mod_cast M1
  set δ : ℝ := (M + 1 - B) / (2 * M * 4 ^ (M - 1)) with hδ
  have δpos : 0 < δ := div_pos (by linarith [le_max_left B 1]) (by positivity)
  have grow : ∀ n : ℕ, (n : ℝ) * δ ≤ E n := by
    intro n
    induction n with
    | zero => simp [E_nonneg]
    | succ n ih =>
      have g := energy_gain n M M1
      have : δ ≤ (M + 1 - E n) / (2 * M * 4 ^ (M - 1)) :=
        div_le_div_of_nonneg_right (by linarith [hcon n]) (by positivity)
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (B / δ)
  have := grow n
  have : B < n * δ := by rwa [div_lt_iff₀ δpos] at hn
  linarith [hcon n]

/-- `‖g_n‖₂² → ∞`: the Syrac law has no `L²` density (finite-level form). -/
theorem energy_tendsto : Tendsto E atTop atTop :=
  tendsto_atTop_atTop_of_monotone energy_monotone fun b => by
    obtain ⟨n, hn⟩ := energy_unbounded b; exact ⟨n, hn.le⟩

end CollatzConjecture.Ceiling.SyracEnergyGrowth
