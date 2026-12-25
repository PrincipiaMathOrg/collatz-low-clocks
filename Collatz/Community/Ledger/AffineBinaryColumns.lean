import Collatz.Community.Ledger.AffineCriterion

/-!
# Binary columns and Hart's affine criterion

Finite reduction proposed by Anton, with the signed identity and chain
formulation requested by Mali. David Leen's inverse residues motivate
counting the normalized forms. The result here needs no external counting
estimate. It leaves the construction of a predictor as a hypothesis.
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset

/-- A column before forcing its binary prefix. -/
def binaryColumn (k : ℕ) (r : ℤ) : AffineForm :=
  ⟨2 ^ k, r, by positivity⟩

private def colWeight (k : ℕ) (r : ℤ) : ℕ :=
  ((range k).filter (fun i => T^[i] r % 2 = 1)).card

private theorem colWeight_succ (k : ℕ) (r : ℤ) :
    colWeight (k+1) r = colWeight k r + if T^[k] r % 2 = 1 then 1 else 0 := by
  unfold colWeight
  rw [range_add_one, filter_insert]
  split <;> simp

private def forcedColumn (k i : ℕ) (r : ℤ) : AffineForm :=
  ⟨2 ^ (k-i) * 3 ^ colWeight i r, T^[i] r, by positivity⟩

private theorem col_ext {P Q : AffineForm} (ha : P.a = Q.a) (hb : P.b = Q.b) :
    P = Q := by
  cases P
  cases Q
  simp_all

private theorem forced_norm (k i : ℕ) (r : ℤ) (hi : i ≤ k) :
    (binaryColumn k r).norm = (forcedColumn k i r).norm := by
  induction i with
  | zero => simp [binaryColumn, forcedColumn, colWeight]
  | succ i ih =>
    rw [ih (by omega)]
    have hs : (forcedColumn k i r).a =
        2 * (2 ^ (k-(i+1)) * 3 ^ colWeight i r) := by
      change 2 ^ (k-i) * _ = _
      rw [show k-i = k-(i+1)+1 by omega, pow_succ', mul_assoc]
    have he : (forcedColumn k i r).a % 2 = 0 := by rw [hs]; omega
    have ha : (forcedColumn k i r).a / 2 =
        2 ^ (k-(i+1)) * 3 ^ colWeight i r := by rw [hs]; omega
    have ht : (forcedColumn k i r).stepEven he = forcedColumn k (i+1) r := by
      unfold AffineForm.stepEven
      have hb : (forcedColumn k i r).b = T^[i] r := rfl
      split_ifs with h
      · have hg : T^[i] r % 2 = 0 := h
        apply col_ext
        · dsimp only
          rw [ha]
          simp [forcedColumn, colWeight_succ, show T^[i] r % 2 ≠ 1 by omega]
        · simp [forcedColumn, iterate_succ_apply', T_of_even hg]
      · rw [hb] at h
        have hg : T^[i] r % 2 = 1 := by omega
        apply col_ext
        · dsimp only
          rw [ha]
          simp [forcedColumn, colWeight_succ, hg, pow_succ,
            mul_comm, mul_left_comm]
        · simp [forcedColumn, iterate_succ_apply', T_of_odd hg]
    conv_lhs => unfold AffineForm.norm
    rw [dite_eq_left he, ht]

/-- Unrestricted signed intercepts. Even the number of odd departures
is read directly from the signed orbit. -/
theorem binary_column_normalization (k : ℕ) (r : ℤ) :
    let t := ((range k).filter (fun i => T^[i] r % 2 = 1)).card
    (AffineForm.mk (2^k) r (by positivity)).norm.a = 3^t ∧
    (AffineForm.mk (2^k) r (by positivity)).norm.b = T^[k] r := by
  change (binaryColumn k r).norm.a = 3 ^ colWeight k r ∧
    (binaryColumn k r).norm.b = T^[k] r
  have he : (forcedColumn k k r).a % 2 ≠ 0 := by
    have ho : Odd ((3 : ℕ) ^ colWeight k r) := (by decide : Odd (3 : ℕ)).pow
    simpa [forcedColumn] using (show (3 : ℕ) ^ colWeight k r % 2 ≠ 0 by
      have := Nat.odd_iff.mp ho
      omega)
  have hn : (forcedColumn k k r).norm = forcedColumn k k r := by
    conv_lhs => unfold AffineForm.norm
    rw [dite_eq_right he]
  rw [forced_norm k k r le_rfl, hn]
  simp [forcedColumn]

/-- The normalized intercept is exactly the least nonnegative
representative of its residue class modulo the normalized slope.
It cannot wrap since the signed orbit remains negative at row -1. -/
theorem binary_column_window (k r : ℕ) (hr : r < 2^k) :
    0 ≤ (binaryColumn k r).norm.b ∧
      (binaryColumn k r).norm.b < ((binaryColumn k r).norm.a : ℤ) := by
  have hn (x : ℤ) (hx : x < 0) (n : ℕ) : T^[n] x < 0 := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [iterate_succ_apply']
      have step (y : ℤ) (hy : y < 0) : T y < 0 := by
        unfold T
        split <;> omega
      exact step _ ih
  constructor
  · have he := (binary_column_normalization k r).2
    change 0 ≤ (AffineForm.mk (2 ^ k) r (by positivity)).norm.b
    rw [he, T_iter_natCast]
    exact Int.natCast_nonneg _
  · have hx : (binaryColumn k r).eval (-1) < 0 := by
      have hr' : (r : ℤ) < ((2^k : ℕ) : ℤ) := by exact_mod_cast hr
      simp only [AffineForm.eval, binaryColumn, mul_neg, mul_one]
      omega
    have h := hn _ hx (AffineForm.twoVal (binaryColumn k r).a)
    rw [AffineForm.norm_eval] at h
    simp only [AffineForm.eval, mul_neg, mul_one] at h
    omega

/-- Distinct normalized forms at binary depth k. -/
def colNorms (k : ℕ) : Finset AffineForm :=
  (range (2^k)).image (fun r : ℕ => (binaryColumn k (r : ℤ)).norm)

/-- Size of the exact normalized image. -/
def N (k : ℕ) : ℕ := (colNorms k).card

private theorem columns_same_class {k W : ℕ} (cls : ℕ → Fin W) (width : W < N k) :
    ∃ r < 2^k, ∃ s < 2^k, cls r = cls s ∧
      (binaryColumn k (r : ℤ)).norm ≠ (binaryColumn k (s : ℤ)).norm := by
  by_contra! h
  have law : ∀ j : Fin W, ∃ P : AffineForm, ∀ r < 2^k, cls r = j →
      (binaryColumn k (r : ℤ)).norm = P := by
    intro j
    by_cases hc : ∃ r < 2^k, cls r = j
    · obtain ⟨r, hr, hcr⟩ := hc
      exact ⟨(binaryColumn k (r : ℤ)).norm, fun s hs hcs =>
        h s hs r hr (hcs.trans hcr.symm)⟩
    · push Not at hc
      exact ⟨binaryColumn k 0, fun s hs hcs => (hc s hs hcs).elim⟩
  choose g hg using law
  have sub : colNorms k ⊆ univ.image g := by
    intro P hP
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hP
    exact mem_image.mpr ⟨cls r, mem_univ _, (hg _ r (mem_range.mp hr) rfl).symm⟩
  exact (Nat.not_lt_of_ge (show N k ≤ W by
    simpa [N] using (card_le_card sub).trans card_image_le)) width

private theorem binary_eval (k r n : ℕ) :
    (binaryColumn k (r : ℤ)).evalNat n = 2^k * n + r := by
  simp only [AffineForm.evalNat, AffineForm.eval, binaryColumn,
    ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]

/-- On each bad row choose one erroneous input. Distinct rows are
disjoint blocks, even when the chosen column depends on the row. -/
private theorem column_error_injection {k r s X : ℕ} (hr : r < 2^k)
    (hs : s < 2^k) (p : ℕ → Bool)
    (hc : ∀ n ≥ X, p (2^k*n+r) = true → p (2^k*n+s) = true) :
    orientCount reachesOneBool (binaryColumn k r) (binaryColumn k s) true false X ≤
      ((Ico (2^k * X) (4 * (2^k * X))).filter
        (fun m => p m ≠ reachesOneBool m)).card := by
  let u (n : ℕ) := if p (2^k*n+r) = true then s else r
  let f (n : ℕ) := 2^k*n+u n
  have hu (n : ℕ) : u n < 2^k := by unfold u; split <;> assumption
  have hlo (n : ℕ) : 2^k*n ≤ f n := Nat.le_add_right _ _
  have hhi (n : ℕ) : f n < 2^k*(n+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left (hu n) _
  have hm : StrictMono f := by
    intro i j hij
    exact (hhi i).trans_le ((Nat.mul_le_mul_left _ hij).trans (hlo j))
  unfold orientCount
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    simp only [mem_coe, mem_filter, mem_Ico, binary_eval] at hn ⊢
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hn
    refine ⟨⟨(Nat.mul_le_mul_left _ h1).trans (hlo n), ?_⟩, ?_⟩
    · have hle : n+1 ≤ 4*X := by omega
      apply (hhi n).trans_le
      rw [show 4 * (2^k * X) = 2^k * (4 * X) by ring]
      exact Nat.mul_le_mul_left _ hle
    · by_cases hp : p (2^k*n+r) = true
      · simpa [f, u, hp, h4] using (show p (2^k*n+s) ≠ false by rw [hc n h1 hp]; decide)
      · simp [f, u, hp, h3]
  · exact hm.injective.injOn

private theorem log_absorb_scale (B M X : ℕ) (C : ℝ) (hM : 1 ≤ M)
    (hX : 2 ≤ X) (hC : Real.exp (C * M) ≤ (X : ℝ)) :
    C * ((M * X : ℕ) : ℝ) / (Real.log ((M * X : ℕ) : ℝ))^(B+1) ≤
      (X : ℝ) / (Real.log X)^B := by
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  have hmx : (X : ℝ) ≤ ((M*X : ℕ) : ℝ) := by
    exact_mod_cast (show X ≤ M*X from Nat.le_mul_of_pos_left X hM)
  have ha := Real.log_pos hx
  have hb := Real.log_le_log (by linarith : (0 : ℝ) < X) hmx
  have hc := Real.log_le_log (Real.exp_pos _) (hC.trans hmx)
  rw [Real.log_exp] at hc
  have hd := ha.trans_le hb
  calc
    _ = C * M * (X : ℝ) / (Real.log ((M*X : ℕ) : ℝ))^(B+1) := by
        rw [Nat.cast_mul, mul_assoc]
    _ ≤ Real.log ((M*X : ℕ) : ℝ) * (X : ℝ) /
          (Real.log ((M*X : ℕ) : ℝ))^(B+1) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = (X : ℝ) / (Real.log ((M*X : ℕ) : ℝ))^B := by
        rw [pow_succ]
        field_simp
    _ ≤ _ := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ ha.le hb B)

/-- A single eventually oriented pair, with a predictor whose errors on
the common input interval save every fixed power of log. -/
theorem collatz_of_binary_column_implication {k r s : ℕ} (hr : r < 2^k)
    (hs : s < 2^k) (hne : (binaryColumn k r).norm ≠ (binaryColumn k s).norm)
    (p : ℕ → Bool) (himp : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      p (2^k*n+r) = true → p (2^k*n+s) = true)
    (err : ∀ B : ℕ, ∃ C : ℝ, ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      (((Ico Y (4*Y)).filter (fun m => p m ≠ reachesOneBool m)).card : ℝ) ≤
        C * Y / (Real.log Y)^B) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨B, hB, _⟩ := collatz_of_affine_rare_orientation _ _ hne
  obtain ⟨C, Y₀, hY⟩ := err (B+1)
  obtain ⟨n₀, hn⟩ := himp
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp (C * ((2^k : ℕ) : ℝ)))
  apply hB
  refine ⟨L + Y₀ + n₀ + 2, by omega, ?_⟩
  intro j hj
  let X := (2:ℕ)^j
  have hX : j < X := Nat.lt_two_pow_self
  have hm : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have hXL : X ≤ 2^k*X := Nat.le_mul_of_pos_left _ hm
  have hC : Real.exp (C * ((2^k : ℕ) : ℝ)) ≤ (X : ℝ) :=
    hL.le.trans (by exact_mod_cast (by omega : L ≤ X))
  have hc : ∀ n ≥ X, p (2^k*n+r) = true → p (2^k*n+s) = true :=
    fun n hn' => hn n (by omega)
  have h := column_error_injection hr hs p hc
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr h
  have h₂ := hY (2^k * X) (by omega)
  have h₃ := log_absorb_scale B (2^k) X C hm (by omega) hC
  simpa only [X, Nat.cast_pow, Nat.cast_ofNat] using h₁.trans (h₂.trans h₃)

/-- One fixed depth and a cover by chains strictly smaller than the
number of normalized forms suffice. No assumptions at any other depth. -/
theorem collatz_of_binary_chain_cover (k W : ℕ) (p : ℕ → Bool) (cls : ℕ → Fin W)
    (chains : ∀ r < 2^k, ∀ s < 2^k, cls r = cls s → ∃ n₀ : ℕ,
      (∀ n ≥ n₀, p (2^k*n+r) = true → p (2^k*n+s) = true) ∨
      (∀ n ≥ n₀, p (2^k*n+s) = true → p (2^k*n+r) = true))
    (width : W < N k)
    (err : ∀ B : ℕ, ∃ C : ℝ, ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      (((Ico Y (4*Y)).filter (fun m => p m ≠ reachesOneBool m)).card : ℝ) ≤
        C * Y / (Real.log Y)^B) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨r, hr, s, hs, hcls, hne⟩ := columns_same_class cls width
  obtain ⟨n₀, h | h⟩ := chains r hr s hs hcls
  · exact collatz_of_binary_column_implication hr hs hne p ⟨n₀,h⟩ err
  · exact collatz_of_binary_column_implication hs hr hne.symm p ⟨n₀,h⟩ err

#print axioms binary_column_normalization
#print axioms binary_column_window
#print axioms collatz_of_binary_column_implication
#print axioms collatz_of_binary_chain_cover

end CollatzConjecture.AffineCriterion
