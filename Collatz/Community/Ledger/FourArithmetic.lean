import Collatz.Community.Ledger.Minimizer

/-!
# The four-interval estimate for direct rise contacts
See Principia note n-e1827ee198. The two exponent bounds use
only integer divisibility, finite determinants and real inequalities.
-/

/-!
# Translated interpolation on intervals of unequal lengths

The exponents ℓ have individual multiplicities K ℓ. Columns have interval index j
and local coordinate p, with ordinary exponent a j + p. Only the points used
before translating must be separated.
-/

namespace CollatzConjecture.ShearRank

open Polynomial Matrix Finset

variable {L S n : ℕ} {K : Fin L → ℕ} {a R T : Fin S → ℕ}

/-- Row coordinates are the exponent and the polynomial degree. -/
abbrev Row (K : Fin L → ℕ) := Σ ℓ : Fin L, Fin (K ℓ)

/-- Column coordinates are the interval and the local index in that interval. -/
abbrev Col (R : Fin S → ℕ) := Σ b : Fin S, Fin (R b)

def i (a : Fin S → ℕ) (p : Col R) : ℕ := a p.1 + p.2.val
def j (p : Col R) : ℕ := p.1.val
def t (n : ℕ) (a : Fin S → ℕ) (p : Col R) : ℕ := i a p + n * j p

theorem card_row (K : Fin L → ℕ) : Fintype.card (Row K) = ∑ ℓ, K ℓ := by
  rw [Fintype.card_sigma]
  simp

theorem card_col (R : Fin S → ℕ) : Fintype.card (Col R) = ∑ b, R b :=
  card_row R

/-- Separation of the initial T points in successive intervals. -/
def Separated (n : ℕ) (a T : Fin S → ℕ) : Prop :=
  ∀ b d : Fin S, b < d → a b + n*b.val + T b ≤ a d + n*d.val

theorem separated_of_le (h : ∀ b, a b + T b ≤ n) : Separated n a T := by
  intro b d hbd
  have hm := Nat.mul_le_mul_left n (show b.val + 1 ≤ d.val from hbd)
  rw [Nat.mul_succ] at hm
  have := h b
  omega

theorem sample_injective (sep : Separated n a T) :
    Function.Injective (fun p : Col T => (t n a p : ℚ)) := by
  rintro ⟨b,x⟩ ⟨d,y⟩ h
  have eq := Nat.cast_injective (R := ℚ) h
  change a b + x.val + n*b.val = a d + y.val + n*d.val at eq
  rcases lt_trichotomy b d with hbd | hbd | hbd
  · have := sep b d hbd
    omega
  · subst d
    have : x = y := Fin.ext (by omega)
    subst y
    rfl
  · have := sep d b hbd
    omega

theorem exists_regular (Q : Fin L → ℚ[X]) (nz : ∀ ℓ, Q ℓ ≠ 0)
    (deg : ∀ ℓ, (Q ℓ).natDegree < K ℓ) (hl : 0 < L)
    (sep : Separated n a T) (size : (∑ ℓ, K ℓ) ≤ ∑ b, T b) :
    ∃ p : Col T, ((evalRingHom (t n a p : ℚ)).mapMatrix (ChebRank.translate Q)).det ≠ 0 := by
  by_contra! h
  apply ChebRank.translate_ne Q nz
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (sample_injective sep)
  · intro p
    simpa only [← RingHom.map_det, coe_evalRingHom] using h p
  · rw [card_col]
    have hs : (∑ ℓ, (Q ℓ).natDegree) < ∑ ℓ, K ℓ :=
      sum_lt_sum_of_nonempty ⟨⟨0,hl⟩, mem_univ _⟩ fun ℓ _ => deg ℓ
    exact (lt_of_le_of_lt (ChebRank.translate_degree Q nz) hs).trans_le size

/-- The sample values determine the family of polynomials, including families
with zero members. -/
theorem intervals (Q : Fin L → ℚ[X]) (deg : ∀ ℓ, (Q ℓ).natDegree < K ℓ)
    {v : ℚ} (hv : v ≠ 0) (sep : Separated n a T)
    (width : ∀ b, T b + L ≤ R b + 1) (size : (∑ ℓ, K ℓ) ≤ ∑ b, T b)
    (zero : ∀ p : Col R, ∑ ℓ : Fin L,
        (Q ℓ).eval (t n a p : ℚ) * ((-2 : ℚ) ^ i a p * v ^ j p) ^ ℓ.val = 0) :
    ∀ ℓ, Q ℓ = 0 := by
  classical
  intro b
  by_contra hb
  let P : Fin L → ℚ[X] := fun ℓ => if Q ℓ = 0 then 1 else Q ℓ
  let c : Fin L → ℚ := fun ℓ => if Q ℓ = 0 then 0 else 1
  have nz : ∀ ℓ, P ℓ ≠ 0 := by
    intro ℓ
    by_cases h : Q ℓ = 0 <;> simp [P,h]
  have hd : ∀ ℓ, (P ℓ).natDegree < K ℓ := by
    intro ℓ
    by_cases h : Q ℓ = 0 <;> simpa [P,h] using deg ℓ
  obtain ⟨p,hdet⟩ := exists_regular P nz hd (Nat.zero_lt_of_lt b.isLt) sep size
  have van : ∀ u : Fin L, ∑ ℓ : Fin L,
      (P ℓ).eval ((i a p + u.val + n*j p : ℕ) : ℚ) * c ℓ *
        ((-2 : ℚ) ^ (i a p + u.val) * v ^ j p) ^ ℓ.val = 0 := by
    intro u
    have hu : p.2.val + u.val < R p.1 := by
      have := width p.1
      have := p.2.isLt
      omega
    let q : Col R := ⟨p.1, ⟨p.2.val + u.val, hu⟩⟩
    have hi : i a q = i a p + u.val := (Nat.add_assoc _ _ _).symm
    rw [← zero q]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [t, hi, show j q = j p from rfl]
    by_cases he : Q ℓ = 0 <;> simp [P,c,he]
  have ker := eq_zero_of_mulVec_eq_zero hdet (ChebRank.kernel P c v (i a p) (j p) n van)
  have hb' := congrFun ker b
  have hne := pow_ne_zero b.val (mul_ne_zero
    (pow_ne_zero (i a p) (show (-2 : ℚ) ≠ 0 by norm_num)) (pow_ne_zero (j p) hv))
  exact hne (by simpa [c,hb] using hb')

/-- The full matrix with variable row and column sizes. -/
noncomputable def samples (K : Fin L → ℕ) (R : Fin S → ℕ) (n : ℕ)
    (a : Fin S → ℕ) (v : ℚ) : Matrix (Row K) (Col R) ℚ :=
  Matrix.of fun r p => ((t n a p).choose r.2.val : ℚ) *
    ((-2 : ℚ) ^ i a p * v ^ j p) ^ r.1.val

theorem independent {v : ℚ} (hv : v ≠ 0) (hk : ∀ ℓ, 0 < K ℓ)
    (sep : Separated n a T) (width : ∀ b, T b + L ≤ R b + 1)
    (size : (∑ ℓ, K ℓ) ≤ ∑ b, T b) :
    LinearIndependent ℚ (samples K R n a v).row := by
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨b,d⟩
  let Q (ℓ : Fin L) := ChebRank.combination (K := K ℓ) fun u => c ⟨ℓ,u⟩
  have hd (ℓ : Fin L) : (Q ℓ).natDegree < K ℓ :=
    ChebRank.combination_degree _ (hk ℓ)
  have hz : ∀ p : Col R, ∑ ℓ : Fin L,
      (Q ℓ).eval (t n a p : ℚ) * ((-2 : ℚ) ^ i a p * v ^ j p) ^ ℓ.val = 0 := by
    intro p
    have he := congrFun hc p
    rw [Finset.sum_apply, Fintype.sum_sigma, Pi.zero_apply] at he
    simpa only [Q, ChebRank.combination_eval, sum_mul, samples, row_def, of_apply,
      Pi.smul_apply, smul_eq_mul, mul_assoc] using he
  exact ChebRank.combination_zero (fun u => c ⟨b,u⟩) (intervals Q hd hv sep width size hz b) d

/-- Choose a nonzero rational minor with explicitly indexed rows and columns. -/
theorem minor {v : ℚ} (hv : v ≠ 0) (hk : ∀ ℓ, 0 < K ℓ)
    (sep : Separated n a T) (width : ∀ b, T b + L ≤ R b + 1)
    (size : (∑ ℓ, K ℓ) ≤ ∑ b, T b) :
    ∃ f : Row K → Col R, Function.Injective f ∧
      ((samples K R n a v).submatrix id f).det ≠ 0 :=
  ChebRank.minor_of_independent _ (independent hv hk sep width size)

/-- Clear the denominator of each column by a power of B. -/
def clearedMatrix (n : ℕ) (A B : ℤ) (a : Fin S → ℕ) (f : Row K → Col R) :
    Matrix (Row K) (Row K) ℤ :=
  Matrix.of fun r b =>
    ((t n a (f b)).choose r.2.val : ℤ) *
      ((-2 : ℤ) ^ i a (f b) * A ^ j (f b)) ^ r.1.val *
      B ^ (j (f b) * (L - 1) - j (f b) * r.1.val)

theorem det_cast (n : ℕ) (A : ℤ) {B : ℤ} (hB : B ≠ 0)
    (a : Fin S → ℕ) (f : Row K → Col R) :
    ((clearedMatrix n A B a f).det : ℚ) =
      (∏ b, (B : ℚ) ^ (j (f b) * (L - 1))) *
      ((samples K R n a ((A : ℚ) / (B : ℚ))).submatrix id f).det := by
  change (Int.castRingHom ℚ) (clearedMatrix n A B a f).det = _
  rw [RingHom.map_det, ← det_mul_row]
  congr 1
  ext r b
  change (((clearedMatrix n A B a f) r b : ℤ) : ℚ) = _
  simp only [clearedMatrix, samples, submatrix_apply, id_eq, of_apply, Int.cast_mul,
    Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
  exact ChebNonzero.entry (Int.cast_ne_zero.mpr hB) (Nat.mul_le_mul_left _ (by omega))

theorem nonzero {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hk : ∀ ℓ, 0 < K ℓ)
    (sep : Separated n a T) (width : ∀ b, T b + L ≤ R b + 1)
    (size : (∑ ℓ, K ℓ) ≤ ∑ b, T b) :
    ∃ f : Row K → Col R, Function.Injective f ∧ (clearedMatrix n A B a f).det ≠ 0 := by
  have hb : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hv : (A : ℚ) / (B : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hA) hb
  obtain ⟨f, hf, hdet⟩ := minor hv hk sep width size
  refine ⟨f, hf, ?_⟩
  apply (Int.cast_ne_zero (α := ℚ)).mp
  rw [det_cast n A hB a f]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hb) hdet

end CollatzConjecture.ShearRank

/-!
# The four centered intervals

The multiplicities and lengths here use the integer numerators from
FourIntervals.py with denominator 10000. The shear H can be any natural
number at most M, including either rounded shear in those estimates.
-/

namespace CollatzConjecture.ShearRank.Four

open Finset

/-- Scaled row multiplicity numerators, symmetric about exponent 5. -/
def k : Fin 11 → ℕ := ![181, 756, 1332, 1835, 2117, 2250, 2117, 1835, 1332, 756, 181]

/-- Scaled column length numerators, symmetric about interval coordinate 3/2. -/
def w : Fin 4 → ℕ := ![3367, 3979, 3979, 3367]

def K (M : ℕ) (ℓ : Fin 11) : ℕ := k ℓ * M / 10000
def half (M : ℕ) (b : Fin 4) : ℕ := (w b * M + 19999) / 20000 + 10
def R (M : ℕ) (b : Fin 4) : ℕ := 2 * half M b + 1
def T (M : ℕ) (b : Fin 4) : ℕ := R M b - 10
def a (M H : ℕ) (b : Fin 4) : ℕ := half M 1 - half M b + H * (3 - b.val)

theorem k_sum : ∑ ℓ, k ℓ = 14692 := by decide
theorem w_sum : ∑ b, w b = 14692 := by decide
theorem k_square : ∑ ℓ, k ℓ ^ 2 = 25517370 := by decide

variable {M H n : ℕ}

theorem k_bounds (ℓ : Fin 11) : 181 ≤ k ℓ ∧ k ℓ ≤ 2250 := by
  fin_cases ℓ <;> decide

theorem w_bounds (b : Fin 4) : 3367 ≤ w b ∧ w b ≤ 3979 := by
  fin_cases b <;> decide

theorem K_pos (big : 10^9 ≤ M) (ℓ : Fin 11) : 0 < K M ℓ := by
  have := Nat.mul_le_mul_right M (k_bounds ℓ).1
  unfold K
  omega

theorem K_bounds (M : ℕ) (ℓ : Fin 11) :
    10000 * K M ℓ ≤ k ℓ * M ∧ k ℓ * M < 10000 * (K M ℓ + 1) := by
  unfold K
  omega

theorem R_bounds (M : ℕ) (b : Fin 4) :
    w b * M + 210000 ≤ 10000 * R M b ∧ 10000 * R M b ≤ w b * M + 230000 := by
  unfold R half
  omega

theorem half_max (M : ℕ) (b : Fin 4) : half M b ≤ half M 1 := by
  have hw : w b ≤ w 1 := (w_bounds b).2
  exact Nat.add_le_add_right (Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right M hw) _)) _

theorem width (M : ℕ) (b : Fin 4) : T M b + 11 = R M b + 1 := by
  unfold T R half
  omega

theorem size_upper (M : ℕ) : 10000 * (∑ ℓ, K M ℓ) ≤ 14692 * M := by
  rw [← k_sum, Finset.mul_sum, Finset.sum_mul]
  exact sum_le_sum fun ℓ _ => (K_bounds M ℓ).1

theorem size_lower (M : ℕ) : 14692 * M ≤ 10000 * ((∑ ℓ, K M ℓ) + 11) := by
  have h : (∑ ℓ, k ℓ * M) ≤ ∑ ℓ, 10000 * (K M ℓ + 1) :=
    sum_le_sum fun ℓ _ => (K_bounds M ℓ).2.le
  rw [← Finset.sum_mul, k_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at h
  simpa using h

theorem size (M : ℕ) : (∑ ℓ, K M ℓ) ≤ ∑ b, T M b := by
  have h : 14692 * M ≤ 10000 * ∑ b, T M b := by
    rw [← w_sum, Finset.mul_sum, Finset.sum_mul]
    refine sum_le_sum fun b _ => ?_
    have := (R_bounds M b).1
    have := width M b
    omega
  have := size_upper M
  omega

theorem R_small (big : 10^9 ≤ M) (b : Fin 4) : 2 * R M b ≤ M := by
  have := (R_bounds M b).2
  have := Nat.mul_le_mul_right M (w_bounds b).2
  omega

theorem separated (big : 10^9 ≤ M) (hn : 4*M ≤ n) (hh : H ≤ M) :
    Separated n (a M H) (T M) := by
  apply separated_of_le
  intro b
  have h1 := R_small big 1
  have hb := R_small big b
  have hs : H * (3 - b.val) ≤ M * 3 := Nat.mul_le_mul hh (Nat.sub_le _ _)
  unfold R at h1
  unfold a T
  omega

/-- Recenter a local index without truncated subtraction. -/
theorem i_center (M H : ℕ) (p : Col (R M)) :
    i (a M H) p + half M p.1 = half M 1 + p.2.val + H * (3 - j p) := by
  have := half_max M p.1
  unfold i a j
  omega

/-- The centers are spaced exactly n−H apart. -/
theorem t_center (M : ℕ) (hn : H ≤ n) (p : Col (R M)) :
    t n (a M H) p + half M p.1 = half M 1 + 3*H + (n-H)*j p + p.2.val := by
  have hp : j p ≤ 3 := Nat.le_of_lt_succ p.1.isLt
  have h := i_center M H p
  rw [Nat.mul_sub, Nat.mul_comm H 3] at h
  have hd := Nat.mul_le_mul_left H hp
  rw [Nat.mul_comm H 3] at hd
  rw [t, Nat.sub_mul]
  have := Nat.mul_le_mul_right (j p) hn
  omega

theorem independent {v : ℚ} (hv : v ≠ 0) (big : 10^9 ≤ M)
    (hn : 4*M ≤ n) (hh : H ≤ M) :
    LinearIndependent ℚ (samples (K M) (R M) n (a M H) v).row :=
  ShearRank.independent hv (K_pos big) (separated big hn hh)
    (fun b => (width M b).le) (size M)

theorem minor {v : ℚ} (hv : v ≠ 0) (big : 10^9 ≤ M)
    (hn : 4*M ≤ n) (hh : H ≤ M) :
    ∃ f : Row (K M) → Col (R M), Function.Injective f ∧
      ((samples (K M) (R M) n (a M H) v).submatrix id f).det ≠ 0 :=
  ShearRank.minor hv (K_pos big) (separated big hn hh)
    (fun b => (width M b).le) (size M)

theorem nonzero {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (big : 10^9 ≤ M)
    (hn : 4*M ≤ n) (hh : H ≤ M) :
    ∃ f : Row (K M) → Col (R M), Function.Injective f ∧
      (clearedMatrix n A B (a M H) f).det ≠ 0 :=
  ShearRank.nonzero hA hB (K_pos big) (separated big hn hh)
    (fun b => (width M b).le) (size M)

end CollatzConjecture.ShearRank.Four

/-!
# Integral Newton expansion and its coefficient divisibility at −2

The roots in each initial segment have evenly distributed residues of
their indices modulo three. An index in the same class as the evaluation
index contributes at least two powers of three. A Hasse derivative of
order d can remove at most 2d powers from this lower bound.
-/

namespace CollatzConjecture.NewtonFactor

open Polynomial Finset

noncomputable section

/-- Integral Newton polynomials with nodes 1, −2, 4, … -/
def poly (a : ℕ) : ℤ[X] :=
  ∏ s ∈ range a, (X - C ((-2 : ℤ) ^ s))

theorem poly_zero : poly 0 = 1 := by simp [poly]

theorem poly_succ (a : ℕ) :
    poly (a+1) = poly a * (X - C ((-2 : ℤ) ^ a)) := by
  simp only [poly, prod_range_succ]

theorem poly_monic (a : ℕ) : (poly a).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem poly_natDegree (a : ℕ) : (poly a).natDegree = a := by
  unfold poly
  rw [natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  · exact fun _ _ => monic_X_sub_C _

theorem taylor_poly (z : ℤ) (a : ℕ) :
    taylor z (poly a) = ∏ s ∈ range a, (C z + X - C ((-2 : ℤ) ^ s)) := by
  induction a with
  | zero => simp [poly_zero, taylor_one]
  | succ a ih =>
    rw [poly_succ, taylor_mul, map_sub, taylor_X, taylor_C, ih, prod_range_succ,
      add_comm X]

private theorem mod_three (k : ℕ) : (-2 : ℤ) ^ k ≡ 1 [ZMOD 3] := by
  simpa using (Int.ModEq.pow k (show (-2 : ℤ) ≡ 1 [ZMOD 3] by decide))

private theorem mod_nine (k : ℕ) : (-2 : ℤ) ^ k ≡ (-2 : ℤ) ^ (k % 3) [ZMOD 9] := by
  calc
    _ = (-2 : ℤ) ^ (k % 3) * ((-2 : ℤ)^3) ^ (k/3) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ (-2 : ℤ) ^ (k % 3) * 1 ^ (k/3) [ZMOD 9] :=
      Int.ModEq.mul_left _ (Int.ModEq.pow _ (show (-2 : ℤ)^3 ≡ 1 [ZMOD 9] by decide))
    _ = _ := by simp

private def cost (ℓ a : ℕ) : ℕ := if a % 3 = ℓ % 3 then 2 else 1

private theorem cost_dvd (ℓ a : ℕ) :
    (3 : ℤ) ^ cost ℓ a ∣ (-2 : ℤ) ^ ℓ - (-2 : ℤ) ^ a := by
  unfold cost
  split_ifs with h
  · have ha := mod_nine a
    rw [h] at ha
    exact (ha.trans (mod_nine ℓ).symm).dvd
  · rw [pow_one]
    exact ((mod_three a).trans (mod_three ℓ).symm).dvd

private def budget (ℓ a : ℕ) : ℕ := a + (a + (2 - ℓ % 3)) / 3

private theorem budget_succ (ℓ a : ℕ) : budget ℓ (a+1) = budget ℓ a + cost ℓ a := by
  unfold budget cost
  split_ifs <;> omega

private theorem taylor_succ (z : ℤ) (a : ℕ) :
    taylor z (poly (a+1)) =
      taylor z (poly a) * X + taylor z (poly a) * C (z - (-2 : ℤ) ^ a) := by
  rw [poly_succ, taylor_mul, map_sub, taylor_X, taylor_C, map_sub, ← mul_add,
    add_sub_assoc]

private theorem budget_dvd (ℓ a d : ℕ) :
    (3 : ℤ) ^ (budget ℓ a - 2*d) ∣ (taylor ((-2 : ℤ)^ℓ) (poly a)).coeff d := by
  induction a generalizing d with
  | zero =>
    rw [show budget ℓ 0 = 0 by unfold budget; omega]
    simp
  | succ a ih =>
    rw [budget_succ, taylor_succ, coeff_add, coeff_mul_C]
    apply dvd_add
    · cases d with
      | zero => rw [coeff_mul_X_zero]; exact dvd_zero _
      | succ d =>
        rw [coeff_mul_X]
        have h : cost ℓ a ≤ 2 := by unfold cost; split <;> decide
        exact (pow_dvd_pow (3 : ℤ) (show budget ℓ a + cost ℓ a - 2*(d+1) ≤
          budget ℓ a - 2*d by omega)).trans (ih d)
    · apply (pow_dvd_pow (3 : ℤ) (show budget ℓ a + cost ℓ a - 2*d ≤
        budget ℓ a - 2*d + cost ℓ a by omega)).trans
      rw [pow_add]
      exact mul_dvd_mul (ih d) (cost_dvd ℓ a)

/-- The coefficient of Y^d in the Newton polynomial at (−2)^ℓ + Y. -/
theorem taylor_dvd (ℓ a d : ℕ) :
    (3 : ℤ) ^ (a + a / 3 - 2*d) ∣ (taylor ((-2 : ℤ)^ℓ) (poly a)).coeff d := by
  exact (pow_dvd_pow _ (show a + a / 3 - 2*d ≤ budget ℓ a - 2*d by
    unfold budget; omega)).trans (budget_dvd ℓ a d)

theorem product_dvd (ℓ a d : ℕ) :
    (3 : ℤ) ^ (a + a / 3 - 2*d) ∣
      (∏ s ∈ range a, (C ((-2 : ℤ)^ℓ) + X - C ((-2 : ℤ)^s))).coeff d := by
  rw [← taylor_poly]
  exact taylor_dvd ℓ a d

/-- The factor of a row in the Newton expansion, including the normalization
which sends the Hasse derivative of X^t to binom(t,d) z^t. -/
def coeff (ℓ d a : ℕ) : ℤ :=
  ((-2 : ℤ)^ℓ)^d * (taylor ((-2 : ℤ)^ℓ) (poly a)).coeff d

theorem coeff_dvd (ℓ d a : ℕ) :
    (3 : ℤ) ^ (a + a / 3 - 2*d) ∣ coeff ℓ d a :=
  dvd_mul_of_dvd_right (taylor_dvd ℓ a d) _

/-- Integer coefficients in X^t = ∑ₐ weight(t,a) poly(a).
The recursion comes from X poly(a) = poly(a+1) + (−2)^a poly(a). -/
def weight : ℕ → ℕ → ℤ
  | 0, a => if a = 0 then 1 else 0
  | t+1, a => (if a = 0 then 0 else weight t (a-1)) + weight t a * (-2 : ℤ)^a

theorem weight_zero {t a : ℕ} (h : t < a) : weight t a = 0 := by
  induction t generalizing a with
  | zero => simp [weight, show a ≠ 0 by omega]
  | succ t ih =>
    rw [weight, ite_eq_right (show a ≠ 0 by omega), ih (a := a-1) (by omega),
      ih (a := a) (by omega)]
    simp

private theorem sum_shift (t : ℕ) :
    ∑ a ∈ range (t+1+1), C (if a = 0 then 0 else weight t (a-1)) * poly a =
      ∑ a ∈ range (t+1), C (weight t a) * poly (a+1) := by
  rw [sum_range_succ']
  simp

private theorem sum_scale (t : ℕ) :
    ∑ a ∈ range (t+1+1), C (weight t a * (-2 : ℤ)^a) * poly a =
      ∑ a ∈ range (t+1), C (weight t a * (-2 : ℤ)^a) * poly a := by
  rw [sum_range_succ]
  simp [weight_zero (Nat.lt_succ_self t)]

/-- The integral Newton expansion of a monomial. -/
theorem expand_X (t : ℕ) :
    (X : ℤ[X])^t = ∑ a ∈ range (t+1), C (weight t a) * poly a := by
  induction t with
  | zero => simp [weight, poly_zero]
  | succ t ih =>
    rw [pow_succ, ih, sum_mul]
    simp only [weight, map_add, add_mul, sum_add_distrib]
    rw [sum_shift, sum_scale, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [poly_succ, map_mul]
    ring

theorem expand_X_to {t W : ℕ} (ht : t ≤ W) :
    (X : ℤ[X])^t = ∑ a ∈ range (W+1), C (weight t a) * poly a := by
  rw [expand_X]
  refine sum_subset (range_mono (Nat.succ_le_succ ht)) fun a _ hn => ?_
  simp only [mem_range] at hn
  simp [weight_zero (show t < a by omega)]

/-- The row identity holds even for t < d, and the upper limit W can be the
same for every column of an interpolation matrix. -/
theorem expand_to {t W : ℕ} (ht : t ≤ W) (ℓ d : ℕ) :
    (t.choose d : ℤ) * ((-2 : ℤ)^ℓ)^t =
      ∑ a ∈ range (W+1), coeff ℓ d a * weight t a := by
  let z : ℤ := (-2 : ℤ)^ℓ
  have h : (t.choose d : ℤ) * z^t = z^d * (taylor z (X^t)).coeff d := by
    rw [taylor_X_pow, coeff_X_add_C_pow]
    by_cases hd : d ≤ t
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd, mul_comm]
    · simp [Nat.choose_eq_zero_of_lt (show t < d by omega)]
  rw [h, expand_X_to ht, map_sum, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [taylor_mul, taylor_C, coeff_C_mul]
  unfold coeff
  dsimp [z]
  ring

end

end CollatzConjecture.NewtonFactor

/-!
# Two indices for the divisibility of the cleared interpolation determinant

An extra power of V = B (−2)^n on each row permits binomial expansion
of the slope error without division. Distinct index pairs in a nonzero
term of the determinant give a sum of lower bounds on the exponents of 3.
-/

namespace CollatzConjecture.NewtonDet

open Finset Matrix NewtonFactor ShearRank

variable {L S n p e : ℕ} {K : Fin L → ℕ} {R : Fin S → ℕ} {A B V : ℤ}

/-- The binomial identity with a common upper index and an extra power of V. -/
theorem binomial (A V : ℤ) {j m : ℕ} (hj : j ≤ m) :
    A^j * V^(m-j) = ∑ b ∈ range (m+1), (A-V)^b * V^(m-b) * (j.choose b : ℤ) := by
  have he : A^j = ∑ b ∈ range (j+1), (A-V)^b * V^(j-b) * (j.choose b : ℤ) := by
    simpa only [sub_add_cancel] using add_pow (A-V) V j
  rw [he, sum_mul]
  calc
    _ = ∑ b ∈ range (j+1), (A-V)^b * V^(m-b) * (j.choose b : ℤ) := by
      refine sum_congr rfl fun b hb => ?_
      have := mem_range.mp hb
      rw [show m-b = j-b+(m-j) by omega, pow_add]
      ring
    _ = _ := by
      refine sum_subset (range_mono (Nat.succ_le_succ hj)) fun b _ hb => ?_
      simp only [mem_range] at hb
      simp [Nat.choose_eq_zero_of_lt (show j < b by omega)]

/-- Move a row power of V across the cleared entry. This step holds over
the integers even if A or B vanishes. -/
theorem factor (u A B z : ℤ) {i j ℓ D m : ℕ} (hD : j*ℓ ≤ D) (hj : j ≤ m) (n : ℕ) :
    (B*u^n)^(m*ℓ) * (z * (u^i*A^j)^ℓ * B^(D-j*ℓ)) =
      z * (u^ℓ)^(i+n*j) * ((A^ℓ)^j * ((B*u^n)^ℓ)^(m-j)) * B^D := by
  have hu : (u^ℓ)^(i+n*j) = (u^i)^ℓ * (u^n)^(j*ℓ) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hB : B^D = B^(j*ℓ) * B^(D-j*ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hD]
  have hv : (B*u^n)^(m*ℓ) = (B*u^n)^(j*ℓ) * ((B*u^n)^ℓ)^(m-j) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [Nat.mul_comm ℓ, ← Nat.add_mul, Nat.add_sub_of_le hj]
  have ha : (A^ℓ)^j = (A^j)^ℓ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm ℓ]
  rw [hv, hu, hB, ha, mul_pow B (u^n) (j*ℓ), mul_pow (u^i) (A^j)]
  ring

/-- The multiplier depends only on the row and the chosen pair. -/
noncomputable def scalar (A V : ℤ) (m ℓ d : ℕ) (q : ℕ × ℕ) : ℤ :=
  coeff ℓ d q.1 * (A^ℓ - V^ℓ)^q.2 * V^((m-q.2)*ℓ)

/-- The vector entries depend only on the column and the chosen pair. -/
noncomputable def vector (B : ℤ) (t j D : ℕ) (q : ℕ × ℕ) : ℤ :=
  weight t q.1 * (j.choose q.2 : ℤ) * B^D

theorem scalar_dvd (h : (3 : ℤ)^p ∣ V-A) (m ℓ d : ℕ) (q : ℕ × ℕ) :
    (3 : ℤ)^(q.1 + q.1/3 - 2*d + p*q.2) ∣ scalar A V m ℓ d q := by
  have ha : (3 : ℤ)^p ∣ A^ℓ - V^ℓ := by
    rw [← neg_sub]
    exact dvd_neg.mpr (h.trans (sub_dvd_pow_sub_pow _ _ _))
  rw [scalar, pow_add, pow_mul]
  exact dvd_mul_of_dvd_left
    (mul_dvd_mul (coeff_dvd ℓ d q.1) (pow_dvd_pow_of_dvd ha q.2)) _

theorem entry (A B : ℤ) {i j ℓ D m W : ℕ} (hD : j*ℓ ≤ D)
    (hj : j ≤ m) (ht : i+n*j ≤ W) (d : ℕ) :
    (B*(-2)^n)^(m*ℓ) * (((i+n*j).choose d : ℤ) *
      ((-2 : ℤ)^i*A^j)^ℓ * B^(D-j*ℓ)) =
      ∑ q ∈ range (W+1) ×ˢ range (m+1),
        scalar A (B*(-2)^n) m ℓ d q * vector B (i+n*j) j D q := by
  rw [factor (i := i) _ _ _ _ hD hj n, expand_to ht, binomial _ _ hj,
    sum_mul_sum, sum_product, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  dsimp only [scalar, vector]
  rw [Nat.mul_comm (m-b) ℓ, pow_mul _ ℓ (m-b)]
  ring

/-- Multilinearity and repeated rows reduce the determinant to an estimate
over injective choices of pairs. -/
theorem rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset (ℕ × ℕ)) (c : ι → ℕ × ℕ → ℤ) (w : ℕ × ℕ → ι → ℤ)
    (cost : ι → ℕ × ℕ → ℕ)
    (div : ∀ r q, (3 : ℤ)^(cost r q) ∣ c r q)
    (bound : ∀ g : ι → ℕ × ℕ, Function.Injective g → e ≤ ∑ r, cost r (g r)) :
    (3 : ℤ)^e ∣ (Matrix.of fun r k => ∑ q ∈ U, c r q * w q k).det := by
  classical
  let D := (detRowAlternating : (ι → ℤ) [⋀^ι]→ₗ[ℤ] ℤ).toMultilinearMap
  let z : ι → ℕ × ℕ → ι → ℤ := fun r q k => c r q * w q k
  have eq : (Matrix.of fun r k => ∑ q ∈ U, c r q * w q k).det =
      D (fun r => ∑ q ∈ U, z r q) := by
    change D (fun r k => ∑ q ∈ U, z r q k) = _
    congr 1
    ext r k
    simp
  rw [eq, D.map_sum_finset z (fun _ => U)]
  apply dvd_sum
  intro g _
  let M := Matrix.of fun r => w (g r)
  change _ ∣ (Matrix.of fun r k => c r (g r) * M r k).det
  rw [det_mul_column (fun r => c r (g r)) M]
  by_cases hz : M.det = 0
  · simp [hz]
  have hinj : Function.Injective g := by
    intro r s hrs
    by_contra ne
    exact hz (det_zero_of_row_eq ne (congrArg w hrs))
  apply dvd_mul_of_dvd_left
  apply (pow_dvd_pow (3 : ℤ) (bound g hinj)).trans
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun r _ => div r (g r)

/-- The row multipliers have no factor of 3. -/
theorem scale_unit (hB : ¬ (3 : ℤ) ∣ B) (n m : ℕ) (K : Fin L → ℕ) :
    ¬ (3 : ℤ) ∣ ∏ r : Row K, (B*(-2)^n)^(m*r.1.val) := by
  intro h
  obtain ⟨r,_,hr⟩ := (Int.prime_three.dvd_finsetProd_iff _).mp h
  rcases Int.prime_three.dvd_or_dvd (Int.prime_three.dvd_of_dvd_pow hr) with hb | hu
  · exact hB hb
  · exact (by decide : ¬ (3 : ℤ) ∣ -2) (Int.prime_three.dvd_of_dvd_pow hu)

/-- The full exponent estimate for the integer minor, after cancelling
all row multipliers. The column choice f need not be injective. -/
theorem cleared (a : Fin S → ℕ) (f : Row K → Col R)
    (hB : ¬ (3 : ℤ) ∣ B) (h : (3 : ℤ)^p ∣ B*(-2)^n - A)
    (bound : ∀ g : Row K → ℕ × ℕ, Function.Injective g →
      e ≤ ∑ r, ((g r).1 + (g r).1/3 - 2*r.2.val + p*(g r).2)) :
    (3 : ℤ)^e ∣ (clearedMatrix n A B a f).det := by
  let V : ℤ := B*(-2)^n
  let W : ℕ := univ.sup (fun k => t n a (f k))
  let c : Row K → ℕ × ℕ → ℤ := fun r => scalar A V (S-1) r.1.val r.2.val
  let w : ℕ × ℕ → Row K → ℤ := fun q k =>
    vector B (t n a (f k)) (j (f k)) (j (f k) * (L-1)) q
  let cost : Row K → ℕ × ℕ → ℕ := fun r q => q.1 + q.1/3 - 2*r.2.val + p*q.2
  let scale : Row K → ℤ := fun r => V^((S-1)*r.1.val)
  let U := range (W+1) ×ˢ range (S-1+1)
  have eq : (Matrix.of fun r k => scale r * clearedMatrix n A B a f r k) =
      Matrix.of fun r k => ∑ q ∈ U, c r q * w q k := by
    ext r k
    have hj : j (f k) ≤ S-1 := by unfold j; omega
    have hD : j (f k) * r.1.val ≤ j (f k) * (L-1) :=
      Nat.mul_le_mul_left _ (by omega)
    have ht : i a (f k) + n*j (f k) ≤ W :=
      Finset.le_sup (f := fun k => t n a (f k)) (mem_univ k)
    exact entry A B hD hj ht r.2.val
  apply Int.prime_three.pow_dvd_of_dvd_mul_left e (scale_unit hB n (S-1) K)
  rw [← det_mul_column scale (clearedMatrix n A B a f), eq]
  exact rows U c w cost (fun r q => scalar_dvd h (S-1) r.1.val r.2.val q) bound

end CollatzConjecture.NewtonDet

/-!
# A lower bound for the Newton exponents on distinct pairs

Two linear prices suffice. The positive deficit in either layer
is bounded by completing a square in the number of points there.
-/

namespace CollatzConjecture.PairEnergy
open Finset ShearRank ShearRank.Four
variable {ι : Type*} [Fintype ι] {g : ι → ℕ × ℕ}

private theorem triangular (f : ι → ℕ) (hf : Function.Injective f) :
    (Fintype.card ι:ℝ)^2 - Fintype.card ι ≤ 2 * ∑ i, (f i:ℝ) := by
  have h := ChebDivisor.sum_indices f (fun _ _ _ e => hf e)
  have s := Finset.sum_range_id_mul_two (Fintype.card ι)
  have aux : Fintype.card ι ^ 2 ≤ 2 * (∑ i, f i) + Fintype.card ι := by
    cases hn : Fintype.card ι with
    | zero => simp
    | succ n =>
      rw [hn] at h s
      simp only [Nat.succ_sub_one] at s
      nlinarith
  have a : (Fintype.card ι:ℝ)^2 ≤ 2*(∑ i, (f i:ℝ)) + Fintype.card ι := by
    exact_mod_cast aux
  linarith

private noncomputable def deficit (b : ℕ) (t : ℝ) (y : ℕ × ℕ) :=
  if y.2 = b then max 0 (t-4*(y.1:ℝ)) else 0

private theorem layer (hg : Function.Injective g) (b : ℕ) (t : ℝ) :
    (∑ i, deficit b t (g i)) ≤ (t+2)^2 / 8 := by
  classical
  let s := univ.filter fun i => (g i).2=b ∧ 4*((g i).1:ℝ)<t
  have inj : Function.Injective (fun i : ↥s => (g i).1) := by
    intro i j eq
    have hi := (mem_filter.mp i.property).2.1
    have hj := (mem_filter.mp j.property).2.1
    exact Subtype.ext (hg (Prod.ext eq (hi.trans hj.symm)))
  have h := triangular _ inj
  rw [Fintype.card_coe] at h
  calc
    _ = ∑ i ∈ s, deficit b t (g i) := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      simp only [s, mem_filter, mem_univ, true_and, not_and, not_lt] at hi
      unfold deficit
      split_ifs with hb
      · exact max_eq_left (sub_nonpos.mpr (hi hb))
      · rfl
    _ = ∑ i : ↥s, (t-4*((g i).1:ℝ)) := by
      rw [← Finset.sum_attach s (fun i => deficit b t (g i))]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨hb,hx⟩ := (mem_filter.mp i.property).2
      simp only [deficit,hb,ite_true,max_eq_right (sub_nonneg.mpr hx.le)]
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_const, ← mul_sum, card_univ, Fintype.card_coe, nsmul_eq_mul]
      nlinarith only [h, sq_nonneg (4*(s.card:ℝ)-(t+2))]

theorem dual (hg : Function.Injective g) (d : ι → ℕ) {p : ℕ} {t P : ℝ}
    (hp : P ≤ p) (ht : t ≤ 6*P) :
    t * (Fintype.card ι:ℝ) ≤
      3*((∑ i, ((g i).1+(g i).1/3-2*d i+p*(g i).2) : ℕ):ℝ)
      + 6 * (∑ i, (d i:ℝ)) + 2 * Fintype.card ι
      + (t+2)^2/8 + (t-3*P+2)^2/8 := by
  have hh (i : ι) :
      t ≤ 3*(((g i).1+(g i).1/3-2*d i+p*(g i).2 : ℕ):ℝ)
          +6*d i+2+deficit 0 t (g i)+deficit 1 (t-3*P) (g i) := by
    have h : 4*((g i).1:ℝ) + 3*p*((g i).2:ℝ) ≤
        3*(((g i).1+(g i).1/3-2*d i+p*(g i).2 : ℕ):ℝ)+6*d i+2 := by
      have : 4*(g i).1 + 3*p*(g i).2 ≤
          3*((g i).1+(g i).1/3-2*d i+p*(g i).2)+6*d i+2 := by
        rw [mul_assoc]
        omega
      exact_mod_cast this
    unfold deficit
    by_cases b : (g i).2 = 0
    · rw [b] at h ⊢
      norm_num at h ⊢
      linarith only [h, le_max_right 0 (t-4*((g i).1:ℝ))]
    by_cases c : (g i).2 = 1
    · rw [c] at h ⊢
      norm_num at h ⊢
      linarith only [h, hp, le_max_right 0 (t-3*P-4*((g i).1:ℝ))]
    simp only [ite_eq_right b, ite_eq_right c, add_zero]
    have htwo : (2:ℝ) ≤ (g i).2 := by exact_mod_cast (show 2 ≤ (g i).2 by omega)
    nlinarith only [h, ht, hp, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg p : (0:ℝ) ≤ p),
      (Nat.cast_nonneg (g i).1 : (0:ℝ) ≤ (g i).1)]
  have all := sum_le_sum (s := univ) fun i _ => hh i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at all
  rw [Nat.cast_sum]
  linarith only [all, layer hg 0 t, layer hg 1 (t-3*P)]

variable {M : ℕ}

private theorem cost (M : ℕ) :
    6 * (∑ i : Row (K M), (i.2.val:ℝ)) ≤ 3 * 0.25517370 * (M:ℝ)^2 := by
  have aux (j : ℕ) : 2 * (∑ i : Fin j, (i.val:ℝ)) ≤ (j:ℝ)^2 := by
    have h := Finset.sum_range_id_mul_two j
    have : 2 * (∑ a ∈ range j, a) ≤ j^2 := by
      rw [mul_comm, h, pow_two]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [← Finset.sum_range (fun n => (n:ℝ))]
    rw [← Nat.cast_sum]
    exact_mod_cast this
  have sq : ∑ ℓ, (K M ℓ:ℝ)^2 ≤ 0.25517370 * (M:ℝ)^2 := by
    have sum : ∑ ℓ, (k ℓ:ℝ)^2 = 25517370 := by exact_mod_cast k_square
    calc
      _ ≤ ∑ ℓ, (k ℓ:ℝ)^2 * (M:ℝ)^2 / 10000^2 := by
        refine sum_le_sum fun ℓ _ => ?_
        have h : 10000 * (K M ℓ:ℝ) ≤ (k ℓ:ℝ) * M := by exact_mod_cast (K_bounds M ℓ).1
        have h' := pow_le_pow_left₀ (by positivity) h 2
        rw [mul_pow, mul_pow] at h'
        linarith
      _ = _ := by rw [← sum_div, ← sum_mul, sum]; ring
  rw [Fintype.sum_sigma]
  have q := sum_le_sum (s := univ) fun ℓ _ => aux (K M ℓ)
  rw [← mul_sum] at q
  linarith only [q, sq]

theorem estimate (big : 10^9 ≤ M) {p : ℕ} {P t E : ℝ} (hp : P*M ≤ p)
    (ht : t ≤ 6*P) (lo : 0 < t - 3*P) (pos : 0 < P)
    (hE : 3*E + 0.000000003 + 3*0.25517370 + ((t+0.000000002)^2 + (t-3*P+0.000000002)^2)/8
      ≤ t * 1.469199989)
    (f : Row (K M) → ℕ × ℕ) (hf : Function.Injective f) :
    ⌊E * (M:ℝ)^2⌋₊ ≤ ∑ i, ((f i).1+(f i).1/3-2*i.2.val+p*(f i).2) := by
  have hM : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have m := Nat.cast_nonneg M (α := ℝ)
  have q := dual hf (fun i => i.2.val) (t:=t*M) hp (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht m)
  have n : Fintype.card (Row (K M)) = ∑ ℓ, K M ℓ := by simp [Row, Fintype.card_sigma]
  have hn : 1.469199989*(M:ℝ) ≤ Fintype.card (Row (K M)) := by
    rw [n]
    have h : 14692*(M:ℝ) ≤ 10000*(((∑ ℓ, K M ℓ):ℕ):ℝ)+110000 := by
      have a := size_lower M
      rw [mul_add] at a
      exact_mod_cast a
    linarith
  have tpos : 0 < t := by linarith
  have a := mul_le_mul_of_nonneg_left hn (show 0 ≤ t*M by positivity)
  have b := pow_le_pow_left₀ (by positivity) (show t*M + 2 ≤ (t+0.000000002)*M by linarith) 2
  have c := pow_le_pow_left₀ (by
    have := mul_nonneg lo.le m
    linarith) (show t*M-3*(P*M)+2 ≤ (t-3*P+0.000000002)*M by linarith) 2
  apply Nat.floor_le_of_le
  have h := mul_le_mul_of_nonneg_right hE (sq_nonneg (M:ℝ))
  have extra : 2 * (Fintype.card (Row (K M)):ℝ) ≤ 3*(M:ℝ) := by
    rw [n]
    have hu : 10000*(((∑ ℓ, K M ℓ):ℕ):ℝ) ≤ 14692*(M:ℝ) := by exact_mod_cast size_upper M
    linarith
  linarith only [h, a, b, c, q, cost M, extra, mul_le_mul_of_nonneg_right hM m]

variable {p n H : ℕ} {A B : ℤ}

theorem low (big : 10^9 ≤ M) (hp : 1.35399*(M:ℝ) ≤ p)
    (hB : ¬ (3:ℤ) ∣ B) (h : (3:ℤ)^p ∣ B*(-2)^n-A)
    (f : Row (K M) → Col (R M)) :
    (3:ℤ)^⌊1.1152*(M:ℝ)^2⌋₊ ∣ (clearedMatrix n A B (a M H) f).det := by
  apply NewtonDet.cleared _ _ hB h
  exact estimate (t := 4.969385) big hp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem high (big : 10^9 ≤ M) (hp : 1.39599*(M:ℝ) ≤ p)
    (hB : ¬ (3:ℤ) ∣ B) (h : (3:ℤ)^p ∣ B*(-2)^n-A)
    (f : Row (K M) → Col (R M)) :
    (3:ℤ)^⌊1.1244*(M:ℝ)^2⌋₊ ∣ (clearedMatrix n A B (a M H) f).det := by
  apply NewtonDet.cleared _ _ hB h
  exact estimate (t := 5.032385) big hp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end CollatzConjecture.PairEnergy

/-!
# Monic Chebyshev factors on centered intervals

Here R denotes the full length. Outside the interval, the recurrence gives the
bound by the m-th power of the distance to the center. This avoids any loss
from the width of the other interval.
-/

namespace CollatzConjecture.LocalCheb

open Polynomial Polynomial.Chebyshev

private theorem large {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    0 ≤ (T ℝ (m : ℤ)).eval x ∧
    (T ℝ (m : ℤ)).eval x ≤ (T ℝ ((m : ℤ) + 1)).eval x ∧
    2 * (T ℝ ((m : ℤ) + 1)).eval x ≤ (2*x)^(m+1) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rcases ih with ⟨h₀,h₁,h₂⟩
    rw [Nat.cast_succ, show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by omega,
      T_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    have hn := h₀.trans h₁
    refine ⟨hn, ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) hn]
    · rw [pow_succ _ (m+1)]
      nlinarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*x by linarith)]

private theorem eval_abs (n : ℤ) (x : ℝ) :
    |(T ℝ n).eval x| = |(T ℝ n).eval (|x|)| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, T_eval_neg, abs_mul]
    rcases Int.units_eq_one_or n.negOnePow with e|e <;> simp [e]

/-- Sharp growth bound for T of positive degree on the two exterior rays. -/
theorem far_T {x : ℝ} (hx : 1 ≤ |x|) (m : ℕ) :
    2 * |(T ℝ ((m+1 : ℕ) : ℤ)).eval x| ≤ (2*|x|)^(m+1) := by
  have h := large hx m
  rw [eval_abs, Nat.cast_succ, abs_of_nonneg (h.1.trans h.2.1)]
  exact h.2.2

private noncomputable def linear (c R : ℝ) : ℝ[X] := C (2/R) * (X - C c)

/-- Monic factor with center c and positive length R. -/
noncomputable def factor (c R : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | m+1 => C (2*(R/4)^(m+1)) * (T ℝ ((m+1 : ℕ) : ℤ)).comp (linear c R)

theorem spec (c : ℝ) {R : ℝ} (hR : 0 < R) (m : ℕ) :
    (factor c R m).natDegree = m ∧ (factor c R m).Monic := by
  cases m with
  | zero => simp [factor]
  | succ m =>
    have degree : (linear c R).natDegree = 1 := by
      unfold linear
      rw [natDegree_C_mul (by positivity), natDegree_X_sub_C]
    have lead : (linear c R).leadingCoeff = 2/R := by
      unfold linear
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
    rw [factor]
    constructor
    · rw [natDegree_C_mul (by positivity), natDegree_comp, natDegree_T, degree, mul_one]
      exact Int.natAbs_natCast (m+1)
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_comp (by omega : (linear c R).natDegree ≠ 0), leadingCoeff_T, natDegree_T,
        lead]
      simp only [Int.natAbs_natCast, Nat.add_sub_cancel]
      have scale : R/4 * 2 * (2/R) = 1 := by field_simp; ring
      calc
        _ = (R/4 * 2 * (2/R))^(m+1) := by
          rw [mul_pow, mul_pow, pow_succ (2:ℝ) m]
          ring
        _ = _ := by rw [scale, one_pow]

private theorem linear_abs {c R t : ℝ} (hR : 0 < R) :
    |(linear c R).eval t| = 2 * |t-c| / R := by
  rw [linear, eval_mul, eval_C, eval_sub, eval_X, eval_C, abs_mul,
    abs_of_pos (by positivity : 0 < 2/R), div_mul_eq_mul_div]

theorem near {c R t : ℝ} (hR : 0 < R) (m : ℕ) (ht : |t-c| ≤ R/2) :
    |(factor c R m).eval t| ≤ 2 * (R/4)^m := by
  cases m with
  | zero => norm_num [factor]
  | succ m =>
    have inside : |(linear c R).eval t| ≤ 1 := by
      rw [linear_abs hR, div_le_iff₀ hR]
      linarith
    rw [factor, eval_mul, eval_C, eval_comp, abs_mul,
      abs_of_pos (by positivity : 0 < 2*(R/4)^(m+1))]
    exact mul_le_of_le_one_right (by positivity) (abs_eval_T_real_le_one _ inside)

theorem far {c R t : ℝ} (hR : 0 < R) (m : ℕ) (ht : R/2 ≤ |t-c|) :
    |(factor c R m).eval t| ≤ |t-c|^m := by
  cases m with
  | zero => norm_num [factor]
  | succ m =>
    have outside : 1 ≤ |(linear c R).eval t| := by
      rw [linear_abs hR, le_div_iff₀ hR]
      linarith
    have scale : R/4 * (2*|(linear c R).eval t|) = |t-c| := by
      rw [linear_abs hR]
      field_simp
      ring
    rw [factor, eval_mul, eval_C, eval_comp, abs_mul,
      abs_of_pos (by positivity : 0 < 2*(R/4)^(m+1)), mul_comm 2 ((R/4)^(m+1)), mul_assoc]
    refine (mul_le_mul_of_nonneg_left (far_T outside m)
      (by positivity : 0 ≤ (R/4)^(m+1))).trans_eq ?_
    rw [← mul_pow, scale]

end CollatzConjecture.LocalCheb

/-!
# Products of four local Chebyshev factors

The four integral degree shares can be chosen separately for every degree d.
Only their sum is needed for the degree and leading coefficient. The product
costs a single factor two, from the interval containing the evaluation point.
-/

namespace CollatzConjecture.LocalCheb

open Polynomial Finset

/-- The length variables are full interval lengths. -/
noncomputable def basis (c R : Fin 4 → ℝ) (m : Fin 4 → ℕ) (d : ℕ) : ℝ[X] :=
  C (1 / (d.factorial : ℝ)) * ∏ j, factor (c j) (R j) (m j)

variable {c R U : Fin 4 → ℝ} {m : Fin 4 → ℕ} {d : ℕ} {t : ℝ} {i : Fin 4}

theorem basis_spec (c : Fin 4 → ℝ) (hR : ∀ j, 0 < R j) (hm : ∑ j, m j = d) :
    (basis c R m d).natDegree = d ∧
    (basis c R m d).leadingCoeff = 1 / (d.factorial : ℝ) := by
  have mon (j : Fin 4) := (spec (c j) (hR j) (m j)).2
  have h : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  unfold basis
  constructor
  · rw [natDegree_C_mul (one_div_ne_zero h),
      natDegree_prod _ _ (fun j _ => (mon j).ne_zero)]
    exact (sum_congr rfl (fun j _ => (spec (c j) (hR j) (m j)).1)).trans hm
  · rw [leadingCoeff_mul, leadingCoeff_C,
      (monic_prod_of_monic _ _ (fun j _ => mon j)).leadingCoeff, mul_one]

theorem basis_coeff (c : Fin 4 → ℝ) (hR : ∀ j, 0 < R j) (hm : ∑ j, m j = d) :
    (basis c R m d).natDegree ≤ d ∧
    (basis c R m d).coeff d = 1 / (d.factorial : ℝ) := by
  obtain ⟨deg,lc⟩ := basis_spec c hR hm
  exact ⟨deg.le, by simpa only [leadingCoeff, deg] using lc⟩

private theorem combine (m : Fin 4 → ℕ) (d : ℕ)
    (h₀ : |(factor (c i) (R i) (m i)).eval t| ≤ 2 * U i ^ m i)
    (h₁ : ∀ j, j ≠ i → |(factor (c j) (R j) (m j)).eval t| ≤ U j ^ m j) :
    |(basis c R m d).eval t| ≤ 2 * (∏ j, U j ^ m j) / (d.factorial : ℝ) := by
  have hprod : (∏ j, |(factor (c j) (R j) (m j)).eval t|) ≤
      ∏ j, (if j = i then (2 : ℝ) else 1) * U j ^ m j := by
    apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro j _
    by_cases e : j = i
    · subst j
      simpa only [ite_true] using h₀
    · simpa only [ite_eq_right e, one_mul] using h₁ j e
  rw [prod_mul_distrib, prod_ite_eq' _ _ (fun _ => (2 : ℝ)), ite_eq_left (mem_univ i)] at hprod
  have fact : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [basis, eval_mul, eval_C, eval_prod, abs_mul, abs_prod,
    abs_of_pos (by positivity : 0 < 1/(d.factorial : ℝ)), one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hprod fact.le

/-- The local and off-interval estimates, with arbitrary upper radii U. -/
theorem bound (hR : ∀ j, 0 < R j) (m : Fin 4 → ℕ) (d : ℕ)
    (hnear : |t - c i| ≤ R i / 2) (hfar : ∀ j, j ≠ i → R j / 2 ≤ |t - c j|)
    (hlocal : R i / 4 ≤ U i) (hother : ∀ j, j ≠ i → |t - c j| ≤ U j) :
    |(basis c R m d).eval t| ≤ 2 * (∏ j, U j ^ m j) / (d.factorial : ℝ) := by
  apply combine (i := i) m d
  · refine (near (hR i) (m i) hnear).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (hR i).le (by norm_num)) hlocal _) (by norm_num)
  · intro j hj
    exact (far (hR j) (m j) (hfar j hj)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (hother j hj) _)

/-- The exact radii for a point in the interval i and outside the other three. -/
theorem point_bound (hR : ∀ j, 0 < R j) (m : Fin 4 → ℕ) (d : ℕ)
    (hnear : |t - c i| ≤ R i / 2) (hfar : ∀ j, j ≠ i → R j / 2 ≤ |t - c j|) :
    |(basis c R m d).eval t| ≤
      2 * (∏ j, (if j = i then R i / 4 else |t - c j|) ^ m j) / (d.factorial : ℝ) := by
  exact bound (U := fun j => if j = i then R i / 4 else |t - c j|) hR m d
    hnear hfar (by simp) (fun j hj => by simp [hj])

/-- A uniform radius for all points of interval i. The widths of the other
intervals enter only in the disjointness condition. -/
noncomputable def radius (c R : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  if j = i then R i / 4 else |c i - c j| + R i / 2

theorem interval_bound (hR : ∀ j, 0 < R j) (m : Fin 4 → ℕ) (d : ℕ)
    (hnear : |t - c i| ≤ R i / 2)
    (hsep : ∀ j, j ≠ i → R i / 2 + R j / 2 ≤ |c i - c j|) :
    |(basis c R m d).eval t| ≤
      2 * (∏ j, radius c R i j ^ m j) / (d.factorial : ℝ) := by
  apply bound hR m d hnear
  · intro j hj
    have h := abs_sub_le (c i) t (c j)
    rw [abs_sub_comm (c i) t] at h
    linarith [hsep j hj]
  · simp [radius]
  · intro j hj
    rw [radius, ite_eq_right hj]
    linarith [abs_sub_le t (c i) (c j)]

/-- A form with arbitrary scaled radii for logarithmic estimates. -/
theorem scaled_bound (hR : ∀ j, 0 < R j) (hm : ∑ j, m j = d)
    (hnear : |t - c i| ≤ R i / 2)
    (hsep : ∀ j, j ≠ i → R i / 2 + R j / 2 ≤ |c i - c j|)
    {M : ℝ} (hu : ∀ j, radius c R i j ≤ M * U j) :
    |(basis c R m d).eval t| ≤
      2 * (M^d * ∏ j, U j ^ m j) / (d.factorial : ℝ) := by
  have hr (j : Fin 4) : 0 ≤ radius c R i j := by
    have hi := hR i
    unfold radius
    split <;> positivity
  have hp : (∏ j, radius c R i j ^ m j) ≤ ∏ j, (M * U j) ^ m j :=
    prod_le_prod₀ (fun j _ => pow_nonneg (hr j) _)
      (fun j _ => pow_le_pow_left₀ (hr j) (hu j) _)
  simp only [mul_pow, prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm] at hp
  refine (interval_bound hR m d hnear hsep).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)

end CollatzConjecture.LocalCheb

/-!
# Degree allocation and weighted exponential bounds

Differences of cumulative floors allocate all d degrees. The same four
integers are used for every column of the polynomial row.
-/

namespace CollatzConjecture.LocalCheb

open Finset Real

def numerator : Fin 4 → ℕ := ![2761, 2239, 2239, 2761]

noncomputable def weight (j : Fin 4) : ℝ := (numerator j : ℝ) / 10000

def shares (d : ℕ) : Fin 4 → ℕ :=
  ![2761*d/10000, 5000*d/10000 - 2761*d/10000,
    7239*d/10000 - 5000*d/10000, d - 7239*d/10000]

theorem shares_sum (d : ℕ) : ∑ j, shares d j = d := by
  norm_num [Fin.sum_univ_four, shares]
  omega

theorem shares_error (d : ℕ) (j : Fin 4) :
    |(shares d j : ℝ) - (d : ℝ) * weight j| ≤ 1 := by
  have h : 10000 * shares d j ≤ d * numerator j + 10000 ∧
      d * numerator j ≤ 10000 * shares d j + 10000 := by
    fin_cases j <;> norm_num [numerator, shares] <;> omega
  have h₁ : (10000 : ℝ) * shares d j ≤ (d : ℝ) * numerator j + 10000 := by
    exact_mod_cast h.1
  have h₂ : (d : ℝ) * numerator j ≤ 10000 * (shares d j : ℝ) + 10000 := by
    exact_mod_cast h.2
  unfold weight
  rw [abs_le]
  constructor <;> linarith

/-- The weights V need only be upper bounds for the logarithms of the
scaled radii. Their absolute values bound the loss due to rounding. -/
theorem weighted (d : ℕ) {V : Fin 4 → ℝ} {C : ℝ}
    (hV : ∀ j, |V j| ≤ 5) (hc : (∑ j, weight j * V j) ≤ C) :
    (∏ j, (exp (V j)) ^ (shares d j)) ≤ exp 20 * (exp C)^d := by
  have hsum : (∑ j, (shares d j : ℝ) * V j) ≤
      ∑ j, (5 + (d : ℝ) * (weight j * V j)) := by
    refine sum_le_sum fun j _ => ?_
    have h := mul_le_mul (shares_error d j) (hV j) (abs_nonneg _) (by norm_num)
    rw [← abs_mul, one_mul, abs_le] at h
    linarith only [h.2]
  rw [sum_add_distrib, ← Finset.mul_sum] at hsum
  have hconst : (∑ _ : Fin 4, (5 : ℝ)) = 20 := by norm_num
  rw [hconst] at hsum
  simp only [← exp_nat_mul, ← exp_sum, ← exp_add, exp_le_exp]
  exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)) _)

theorem exp_bound {c R V : Fin 4 → ℝ} {M C t : ℝ} {i : Fin 4}
    (hR : ∀ j, 0 < R j) (hM : 0 ≤ M) (d : ℕ)
    (hnear : |t - c i| ≤ R i / 2)
    (hsep : ∀ j, j ≠ i → R i / 2 + R j / 2 ≤ |c i - c j|)
    (hu : ∀ j, radius c R i j ≤ M * exp (V j))
    (hV : ∀ j, |V j| ≤ 5) (hc : (∑ j, weight j * V j) ≤ C) :
    |(basis c R (shares d) d).eval t| ≤ 2 * exp 20 * (M * exp C)^d / (d.factorial : ℝ) := by
  refine (scaled_bound (U := fun j => exp (V j)) hR (shares_sum d) hnear hsep hu).trans ?_
  have h := mul_le_mul_of_nonneg_left (weighted d hV hc)
    (show 0 ≤ 2 * M^d by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_pow]
  linarith only [h]

end CollatzConjecture.LocalCheb

/-!
# Four common logarithmic radius bounds

The tangent to log at ratios of powers of 2 and 3 gives rational upper
estimates from Mathlib's enclosures of log 2 and log 3.
-/

namespace CollatzConjecture.LocalCheb

open Real

noncomputable def upperWidth : Fin 4 → ℝ :=
  ![0.336701, 0.397901, 0.397901, 0.336701]

noncomputable def U (i j : Fin 4) : ℝ :=
  if j = i then upperWidth i / 4
  else |(i.val : ℝ) - (j.val : ℝ)| * 5.6211 + upperWidth i / 2

noncomputable def V : Fin 4 → Fin 4 → ℝ :=
  ![![-2.4748, 1.7561, 2.4346, 2.8351],
    ![1.7614, -2.3078, 1.7614, 2.4373],
    ![2.4373, 1.7614, -2.3078, 1.7614],
    ![2.8351, 2.4346, 1.7561, -2.4748]]

theorem V_abs (i j : Fin 4) : |V i j| ≤ 5 := by
  fin_cases i <;> fin_cases j <;> norm_num [V]

theorem V_weight (i : Fin 4) : (∑ j, weight j * V i j) ≤ 1.038 := by
  fin_cases i <;> norm_num [Fin.sum_univ_four, weight, numerator, V]

private theorem tangent {x : ℝ} (hx : 0 < x) (a b c d : ℕ) :
    log x ≤ x / (2^a * 3^b / (2^c * 3^d)) - 1
      + (a : ℝ) * log 2 + b * log 3 - c * log 2 - d * log 3 := by
  have h := log_le_sub_one_of_pos
    (show 0 < x / (2^a * 3^b / (2^c * 3^d)) by positivity)
  rw [log_div hx.ne' (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, log_pow] at h
  linarith only [h]

private theorem tangent_exp {x : ℝ} (hx : 0 < x) (a b c d : ℕ) :
    x ≤ exp (x / (2^a * 3^b / (2^c * 3^d)) - 1
      + (a : ℝ) * 0.693147181 + b * 1.098612289 - c * 0.693147180 - d * 1.098612288) := by
  rw [← log_le_iff_le_exp hx]
  refine (tangent hx a b c d).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) a)
  have h₃ := mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have h₄ := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) c)
  have h₅ := mul_le_mul_of_nonneg_left log_three_gt_d9.le (Nat.cast_nonneg (α := ℝ) d)
  linarith only [h₂, h₃, h₄, h₅]

private theorem num₀ : (0.08417525 : ℝ) ≤ exp (-2.4748) := by
  refine (tangent_exp (by norm_num : (0 : ℝ) < 0.08417525) 0 0 2 1).trans ?_
  rw [exp_le_exp]
  norm_num

private theorem num₁ : (5.7894505 : ℝ) ≤ exp 1.7561 := by
  refine (tangent_exp (by norm_num : (0 : ℝ) < 5.7894505) 0 18 26 0).trans ?_
  rw [exp_le_exp]
  norm_num

private theorem num₂ : (11.4105505 : ℝ) ≤ exp 2.4346 := by
  refine (tangent_exp (by norm_num : (0 : ℝ) < 11.4105505) 0 6 6 0).trans ?_
  rw [exp_le_exp]
  norm_num

private theorem num₃ : (17.0316505 : ℝ) ≤ exp 2.8351 := by
  refine (tangent_exp (by norm_num : (0 : ℝ) < 17.0316505) 0 7 7 0).trans ?_
  rw [exp_le_exp]
  norm_num

private theorem num₄ : (5.8200505 : ℝ) ≤ exp 1.7614 := by
  refine (tangent_exp (by norm_num : (0 : ℝ) < 5.8200505) 0 18 26 0).trans ?_
  rw [exp_le_exp]
  norm_num

private theorem num₅ : (0.09947525 : ℝ) ≤ exp (-2.3078) := by
  refine (tangent_exp (by norm_num : (0 : ℝ) < 0.09947525) 3 0 0 4).trans ?_
  rw [exp_le_exp]
  norm_num

private theorem num₆ : (11.4411505 : ℝ) ≤ exp 2.4373 := by
  refine (tangent_exp (by norm_num : (0 : ℝ) < 11.4411505) 0 6 6 0).trans ?_
  rw [exp_le_exp]
  norm_num

set_option maxHeartbeats 1000000 in
theorem U_le (i j : Fin 4) : U i j ≤ exp (V i j) := by
  have h₀ := num₀
  have h₁ := num₁
  have h₂ := num₂
  have h₃ := num₃
  have h₄ := num₄
  have h₅ := num₅
  have h₆ := num₆
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  fin_cases i <;> fin_cases j <;> norm_num [U, V, upperWidth] <;> assumption

end CollatzConjecture.LocalCheb

/-!
# Uniform degree-d polynomial on the four sheared sampling intervals

The parameters M, n, H determine the intervals. In particular the polynomial
does not depend on the column, the chosen minor, or the exponent of the row.
The shear H is an integer in the range from 0 to M.
-/

namespace CollatzConjecture.LocalCheb

open ShearRank ShearRank.Four Real Polynomial

noncomputable def lengths (M : ℕ) (b : Fin 4) : ℝ := (R M b : ℝ)

noncomputable def center (M n H : ℕ) (b : Fin 4) : ℝ :=
  (half M 1 : ℝ) + 3*H + ((n-H : ℕ) : ℝ) * b.val

/-- One polynomial for each degree, common to all four intervals. -/
noncomputable def row (M n H d : ℕ) : ℝ[X] :=
  basis (center M n H) (lengths M) (shares d) d

variable {M n H : ℕ}

theorem lengths_pos (M : ℕ) (b : Fin 4) : 0 < lengths M b := by
  unfold lengths R
  positivity

theorem lengths_bound (big : 10^9 ≤ M) (b : Fin 4) :
    lengths M b ≤ (M : ℝ) * upperWidth b := by
  have h₁ : 10000 * lengths M b ≤ (w b : ℝ)*M + 230000 := by
    unfold lengths
    exact_mod_cast (R_bounds M b).2
  have h₂ : (10 : ℝ)^9 ≤ M := by exact_mod_cast big
  have u : upperWidth b = (w b : ℝ)/10000 + 0.000001 := by
    fin_cases b <;> norm_num [upperWidth, w]
  rw [u]
  linarith only [h₁,h₂]

theorem center_dist (M n H : ℕ) (i j : Fin 4) :
    |center M n H i - center M n H j| =
      |(i.val : ℝ) - (j.val : ℝ)| * ((n-H : ℕ) : ℝ) := by
  unfold center
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (n-H)), mul_comm]

theorem near_sample (hn : H ≤ n) (p : Col (R M)) :
    |(t n (a M H) p : ℝ) - center M n H p.1| ≤ lengths M p.1 / 2 := by
  have hc : (t n (a M H) p : ℝ) + (half M p.1 : ℝ) =
      center M n H p.1 + (p.2.val : ℝ) := by
    unfold center
    exact_mod_cast t_center M hn p
  have hp : (p.2.val : ℝ) ≤ 2 * (half M p.1 : ℝ) := by
    exact_mod_cast (show p.2.val ≤ 2 * half M p.1 from Nat.le_of_lt_succ p.2.isLt)
  unfold lengths R
  push_cast
  rw [abs_le]
  constructor <;> linarith! only [hc,hp,Nat.cast_nonneg (α := ℝ) p.2.val]

theorem sep_sample (big : 10^9 ≤ M) (hn : 4*M ≤ n) (hh : H ≤ M)
    (i j : Fin 4) (hne : j ≠ i) :
    lengths M i / 2 + lengths M j / 2 ≤ |center M n H i - center M n H j| := by
  have h₀ : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    fin_cases i <;> fin_cases j <;> norm_num at hne <;> norm_num
  have hi : 2 * lengths M i ≤ (M : ℝ) := by
    unfold lengths
    exact_mod_cast R_small big i
  have hj : 2 * lengths M j ≤ (M : ℝ) := by
    unfold lengths
    exact_mod_cast R_small big j
  have hd : (M : ℝ) ≤ ((n-H : ℕ) : ℝ) := by
    exact_mod_cast (show M ≤ n-H by omega)
  rw [center_dist]
  exact (show lengths M i / 2 + lengths M j / 2 ≤ ((n-H : ℕ) : ℝ) by
    linarith only [hi,hj,hd,Nat.cast_nonneg (α := ℝ) M]).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) h₀)

theorem radius_bound (big : 10^9 ≤ M) (hn : H ≤ n)
    (hgap : (n : ℝ) - H ≤ 5.6211 * M) (i j : Fin 4) :
    radius (center M n H) (lengths M) i j ≤ (M : ℝ) * exp (V i j) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (U_le i j) (Nat.cast_nonneg M))
  have hl := lengths_bound big i
  unfold radius U
  split
  · linarith only [hl]
  · rw [center_dist, Nat.cast_sub hn]
    have h := mul_le_mul_of_nonneg_left hgap (abs_nonneg ((i.val : ℝ) - j.val))
    linarith only [hl,h]

theorem row_spec (M n H d : ℕ) :
    (row M n H d).natDegree = d ∧
    (row M n H d).leadingCoeff = 1 / (d.factorial : ℝ) :=
  basis_spec _ (lengths_pos M) (shares_sum d)

theorem row_coeff (M n H d : ℕ) :
    (row M n H d).natDegree ≤ d ∧
    (row M n H d).coeff d = 1 / (d.factorial : ℝ) :=
  basis_coeff _ (lengths_pos M) (shares_sum d)

theorem row_bound (big : 10^9 ≤ M) (hn : 4*M ≤ n) (hh : H ≤ M)
    (hgap : (n : ℝ) - H ≤ 5.6211 * M) (d : ℕ) (p : Col (R M)) :
    |(row M n H d).eval (t n (a M H) p : ℝ)| ≤
      2 * exp 20 * ((M : ℝ) * exp 1.038)^d / (d.factorial : ℝ) := by
  have h : H ≤ n := by omega
  exact exp_bound (lengths_pos M) (Nat.cast_nonneg M) d (near_sample h p)
    (sep_sample big hn hh p.1) (radius_bound big h hgap p.1) (V_abs p.1) (V_weight p.1)

end CollatzConjecture.LocalCheb

/-!
# Total factorial cost of the eleven row blocks
-/
namespace CollatzConjecture.IntervalCost

open Finset Real ShearRank ShearRank.Four

def price : Fin 11 → ℕ := ![6555,5123,4556,4237,4093,4032,4093,4237,4556,5123,6555]
def threes : Fin 11 → ℕ := ![8,3,5,6,9,2,9,6,5,3,8]
def twos : Fin 11 → ℕ := ![7,1,5,7,12,1,12,7,5,1,7]

theorem prices : ∑ i, k i ^ 2 * price i = 108085154458 := by decide

private theorem bound (i : Fin 11) :
    (threes i:ℝ)*1.098613 - (twos i:ℝ)*0.693147 +
    2 ^ twos i / (3 ^ threes i * ((k i:ℝ) / 10000 - 0.000000002)) - 1 + 2.54 ≤
      (price i:ℝ) / 1000 := by
  fin_cases i <;> norm_num [price, threes, twos, k]

theorem tangent (i : Fin 11) :
    log (1 / ((k i:ℝ)/10000-0.000000002)) + 2.54 ≤ (price i:ℝ)/1000 := by
  let u := (k i:ℝ)/10000-0.000000002
  have hl : (181:ℝ) ≤ k i := by exact_mod_cast (k_bounds i).1
  have hu : 0 < u := by unfold u; linarith
  have h₂ : (twos i:ℝ)*0.693147 ≤ (twos i:ℝ)*log 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [log_two_gt_d9]) (Nat.cast_nonneg _)
  have h₃ : (threes i:ℝ)*log 3 ≤ (threes i:ℝ)*1.098613 :=
    mul_le_mul_of_nonneg_left (by linarith only [log_three_lt_d9]) (Nat.cast_nonneg _)
  have d := log_le_sub_one_of_pos
    (show 0 < 2^twos i / (3^threes i*u) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hu.ne',
    log_pow,log_pow] at d
  change log (1/u) + 2.54 ≤ _
  rw [one_div, log_inv]
  have h := bound i
  unfold u at *
  linarith only [d,h₂,h₃,h]

noncomputable def W (M : ℕ) (C : ℝ) (d : ℕ) :=
  2 * exp 20 * ((M:ℝ)*exp C)^d / (d.factorial:ℝ)

variable {M : ℕ} {C : ℝ}

theorem W_pos (big : 10^9 ≤ M) (C : ℝ) (d : ℕ) : 0 < W M C d := by
  have h : 0 < M := by omega
  unfold W
  positivity

theorem block (big : 10^9 ≤ M) (hC : C ≤ 1.04) (i : Fin 11) :
    2*(∑ d : Fin (K M i), log (W M C d.val)) ≤
    2*(K M i:ℝ)*(20+log 2) + ((k i:ℝ)^2*price i/100000000000)*(M:ℝ)^2 := by
  have hm : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have m : 0 < M := by omega
  have hi : (181:ℝ) ≤ k i := by exact_mod_cast (k_bounds i).1
  have hp : 0 < (k i:ℝ)/10000 - 0.000000002 := by linarith
  have hl : (k i:ℝ)*M < 10000*((K M i:ℝ)+1) := by exact_mod_cast (K_bounds M i).2
  have hu : 10000*(K M i:ℝ) ≤ (k i:ℝ)*M := by exact_mod_cast (K_bounds M i).1
  have hlow : ((k i:ℝ)/10000 - 0.000000002)*M ≤ (K M i:ℝ)-1 := by linarith
  have hk : (2:ℝ) ≤ K M i := by
    linarith only [hl, hm, mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) M)]
  have hk' : 2 ≤ K M i := by exact_mod_cast hk
  have hpos : 0 < (K M i:ℝ)-1 := by linarith
  let v := 4*((M:ℝ)*exp C)
  have hv : 0 < v := by unfold v; positivity
  have hcost := ChebCost.block hk' hv
  have id (d : ℕ) : log (W M C d) =
      20 + log (2*(v/4)^d/(d.factorial:ℝ)) := by
    have eq : W M C d = exp 20 * (2*(v/4)^d/(d.factorial:ℝ)) := by
      unfold W v; rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)];ring
    rw [eq,log_mul (by positivity) (by positivity),log_exp]
  have hh : log (v/(4*((K M i:ℝ)-1))) + 1.5 ≤ (price i:ℝ)/1000 := by
    have e : v/(4*((K M i:ℝ)-1)) = (M/((K M i:ℝ)-1))*exp C := by
      unfold v; field_simp
    rw [e,log_mul (by positivity) (by positivity), log_exp]
    have h := log_le_log (show 0 < (M:ℝ)/((K M i:ℝ)-1) by positivity)
      ((div_le_div_iff₀ hpos hp).mpr (by linarith only [hlow] :
        (M:ℝ)*((k i:ℝ)/10000-0.000000002) ≤ 1*((K M i:ℝ)-1)))
    linarith only [h, tangent i, hC]
  have hs : (K M i:ℝ)*((K M i:ℝ)-1)*(price i/1000:ℝ) ≤
      ((k i:ℝ)^2*price i/100000000000)*(M:ℝ)^2 := by
    have pw := pow_le_pow_left₀ (by positivity) hu 2
    have a : (K M i:ℝ)*((K M i:ℝ)-1) ≤ (k i:ℝ)^2*M^2/100000000 := by
      linarith only [pw,hk]
    linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) (price i))]
  simp_rw [id]
  rw [sum_add_distrib,sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun d => log (2*(v/4)^d/(d.factorial:ℝ)))]
  linarith only [hcost, hs, mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (K M i:ℝ)*((K M i:ℝ)-1) by positivity)]

theorem N_bounds (big : 10^9 ≤ M) :
    1.469199989 * (M:ℝ) ≤ Fintype.card (Row (K M)) ∧
    (Fintype.card (Row (K M)):ℝ) ≤ 1.4692*M := by
  have hm : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have lo : 14692*(M:ℝ) ≤ 10000*(((∑ ℓ, K M ℓ):ℕ):ℝ)+110000 := by
    have a := size_lower M
    rw [mul_add] at a
    exact_mod_cast a
  have hi : 10000*(((∑ ℓ, K M ℓ):ℕ):ℝ) ≤ 14692*(M:ℝ) := by exact_mod_cast size_upper M
  rw [show Fintype.card (Row (K M)) = ∑ i, K M i by simp [Row,Fintype.card_sigma]]
  constructor <;> linarith

theorem total (big : 10^9 ≤ M) (hC : C ≤ 1.04) :
    2*log ((Fintype.card (Row (K M))).factorial:ℝ) +
      2*(∑ r : Row (K M), log (W M C r.2.val)) ≤
      (Fintype.card (Row (K M)):ℝ)*M*0.736 := by
  let N := Fintype.card (Row (K M))
  have hN : N = ∑ i, K M i := by simp [N,Fintype.card_sigma]
  have hM : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  obtain ⟨lo,hi⟩ := N_bounds big
  change 1.469199989*(M:ℝ) ≤ (N:ℝ) at lo
  change (N:ℝ) ≤ 1.4692*M at hi
  have h₀ : (0:ℝ) < N := by linarith
  have h₁ : log (N.factorial:ℝ) ≤ (N:ℝ)*log N := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have h₂ := mul_lt_mul_of_pos_left
    (ChebNumeric.log_small hM h₀ (by linarith)) h₀
  have h₃ : 20+log 2 ≤ 0.000000021 * (M:ℝ) := by
    linarith only [hM,log_two_lt_d9]
  have h₄ : ∑ i, (k i:ℝ)^2 * (price i:ℝ) = 108085154458 := by
    exact_mod_cast prices
  have h := sum_le_sum (s := univ) fun i _ => block big hC i
  have card : (∑ i, (K M i:ℝ)) = N := by rw [hN,Nat.cast_sum]
  rw [← mul_sum, sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_mul, ← sum_div,
    h₄, card] at h
  rw [Fintype.sum_sigma]
  change 2*log (N.factorial:ℝ) + _ ≤ (N:ℝ)*M*0.736
  linarith only [h,h₁,h₂,mul_le_mul_of_nonneg_left h₃ h₀.le,
    mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α:=ℝ) M),sq_nonneg (M:ℝ)]

end CollatzConjecture.IntervalCost
