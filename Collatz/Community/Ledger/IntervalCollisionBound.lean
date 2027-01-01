import Collatz.Community.Ledger.FewEvenBlockRecursion

/-!
# The constant-3 collision bound and the one-stage few-even-steps bound

For `T(x) = x/2` (`x` even), `(3x+1)/2` (`x` odd) (= `Td 1`), words `w` of length `K` with `j`
odd letters, and `c_w` the landed numerator (`2^K T^K x = 3^j x + c_w`):

* `Ssum_eq`: `S_{K,j} := Σ_{w ∈ V_{K,j}} c_w = Σ_{i<j} C(K,i)(2^K − 3^i)`; `Ssum_le`: `S ≤ 4^K`.
* `coll_le_of_injOn`: distinct nonnegative values, collisions mod `D`:
  `D·#{(a,b) : f a ≡ f b} ≤ D·|P| + 2·Σ f`.
* `collision_bound`: `3^j·Σ_{y mod 3^j} N_{K,j}(y)² ≤ 3·4^K` (residue fibres, all words);
  `interval_collision_bound`: for every interval `[a, a+2^K)`, `a ∈ ℤ`, with
  `M_j(y) = #{x of class j : T^K x = y}` (actual endpoints): `3^j·Σ_y M_j(y)² ≤ 3·4^K`.
* `lemmaC_two`: landed Lemma C at `q = 2` with this bound plugged in.
* `badCls_sq_le_hart`: the one-stage per-class bound on every interval: if `K + t ≤ L`,
  `2^t ≤ 3^J`, then `2^t·#{x ∈ class J : e_L(x) ≤ e}² ≤ 9·4^K·A(t, e − (K−J))`,
  `A(t,B) = #{words of length t with ≤ B even letters}`; `Abad_mul_pow_le`: `A(t,B)·z^B ≤ (1+z)^t`
  for `0 < z ≤ 1`; `one_stage`: the sum over classes.
-/

namespace CollatzConjecture.Ledger.IntervalCollisionBound

open Finset
open CollatzConjecture.Ledger.OffCoherentDecay (cw cw_nonneg Td pw pw_length iterate_identity)
open CollatzConjecture.Ledger.BlockTwoCollisions (Xc Coll Coll3 isCoprime_three_two
  card_le_of_spread)
open CollatzConjecture.Ledger.CoalescenceRecursion (V mem_V N cw_snoc_false cw_snoc_true
  snoc_injective coll3_V_eq_sum_sq)
open CollatzConjecture.Ledger.FewEvenBlockRecursion (card_V epar F nN lemmaC pw_add epar_add
  count_false_pw snoc_ne)

/-! ## Part 1. The sum `S_{K,j}` of the numerators -/

/-- `S_{K,j} = Σ_{w ∈ V_{K,j}} c_w`. -/
def Ssum (K j : ℕ) : ℤ := ∑ w ∈ V K j, cw w

/-- The closed form `Σ_{i<j} C(K,i)(2^K − 3^i)`. -/
def Sclosed (K j : ℕ) : ℤ := ∑ i ∈ range j, (K.choose i : ℤ) * (2 ^ K - 3 ^ i)

lemma Sclosed_succ_succ (K j : ℕ) :
    Sclosed (K + 1) (j + 1) = Sclosed K (j + 1) + 3 * Sclosed K j + 2 ^ K * (K.choose j : ℤ) := by
  induction j with
  | zero => simp [Sclosed, pow_succ]; ring
  | succ j ih =>
    have h1 : Sclosed (K + 1) (j + 1 + 1) = Sclosed (K + 1) (j + 1) +
        ((K + 1).choose (j + 1) : ℤ) * (2 ^ (K + 1) - 3 ^ (j + 1)) := by
      simp only [Sclosed, sum_range_succ]
    have h2 : Sclosed K (j + 1 + 1) = Sclosed K (j + 1) +
        (K.choose (j + 1) : ℤ) * (2 ^ K - 3 ^ (j + 1)) := by
      simp only [Sclosed, sum_range_succ]
    have h3 : Sclosed K (j + 1) = Sclosed K j + (K.choose j : ℤ) * (2 ^ K - 3 ^ j) := by
      simp only [Sclosed, sum_range_succ]
    rw [h1, ih, h2, h3, Nat.choose_succ_succ]
    push_cast
    ring

lemma Sclosed_zero_succ (j : ℕ) : Sclosed 0 (j + 1) = 0 := by
  unfold Sclosed
  rw [sum_range_succ']
  simp

/-- **The key identity** `S_{K,j} = Σ_{i<j} C(K,i)(2^K − 3^i)` (referee-mh6 §2). -/
theorem Ssum_eq : ∀ K j : ℕ, Ssum K j = Sclosed K j
  | 0, 0 => by simp [Ssum, Sclosed, V, cw]
  | 0, j + 1 => by
      rw [Sclosed_zero_succ]
      simp [Ssum, V]
  | K + 1, 0 => by
      have e := Ssum_eq K 0
      unfold Ssum at e ⊢
      simp only [V]
      rw [sum_image (fun u _ v _ h => snoc_injective false h)]
      simp only [cw_snoc_false]
      rw [e]
      simp [Sclosed]
  | K + 1, j + 1 => by
      have hd : Disjoint ((V K (j + 1)).image (· ++ [false])) ((V K j).image (· ++ [true])) := by
        rw [disjoint_left]
        intro w h1 h2
        rw [mem_image] at h1 h2
        obtain ⟨u, -, rfl⟩ := h1
        obtain ⟨v, -, hv⟩ := h2
        exact snoc_ne u v hv.symm
      have e1 := Ssum_eq K (j + 1)
      have e2 := Ssum_eq K j
      unfold Ssum at e1 e2 ⊢
      simp only [V]
      rw [sum_union hd, sum_image (fun u _ v _ h => snoc_injective false h),
        sum_image (fun u _ v _ h => snoc_injective true h)]
      have e3 : ∑ u ∈ V K j, cw (u ++ [true]) = 3 * ∑ u ∈ V K j, cw u + 2 ^ K * (K.choose j : ℤ) := by
        have : ∀ u ∈ V K j, cw (u ++ [true]) = 3 * cw u + 2 ^ K := fun u hu => by
          rw [cw_snoc_true, (mem_V.mp hu).1]
        rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, sum_const, card_V, nsmul_eq_mul]
        ring
      simp only [cw_snoc_false]
      rw [e3, e1, e2, Sclosed_succ_succ]
      ring

lemma sum_choose_le (K j : ℕ) : ∑ i ∈ range j, K.choose i ≤ 2 ^ K := by
  calc ∑ i ∈ range j, K.choose i ≤ ∑ i ∈ range (K + 1), K.choose i := by
        by_cases h : j ≤ K + 1
        · exact sum_le_sum_of_subset (range_subset_range.mpr h)
        · rw [← sum_range_add_sum_Ico _ (show K + 1 ≤ j by omega)]
          rw [sum_eq_zero (s := Ico (K + 1) j)
            (fun i hi => Nat.choose_eq_zero_of_lt (by rw [mem_Ico] at hi; omega)), add_zero]
    _ = 2 ^ K := Nat.sum_range_choose K

/-- `S_{K,j} ≤ 4^K`. -/
theorem Ssum_le (K j : ℕ) : Ssum K j ≤ 4 ^ K := by
  rw [Ssum_eq]
  unfold Sclosed
  have hc : ((∑ i ∈ range j, K.choose i : ℕ) : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) := by
    exact_mod_cast sum_choose_le K j
  push_cast at hc
  calc ∑ i ∈ range j, (K.choose i : ℤ) * (2 ^ K - 3 ^ i)
      ≤ ∑ i ∈ range j, (K.choose i : ℤ) * 2 ^ K :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (by linarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 3) i]) (by positivity))
    _ = (∑ i ∈ range j, (K.choose i : ℤ)) * 2 ^ K := by rw [sum_mul]
    _ ≤ 2 ^ K * 2 ^ K := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 4 ^ K := by rw [← mul_pow]; norm_num

/-! ## Part 2. Distinctness of the numerators at fixed length and count -/

/-- `c_w` determines `w` among words of one length and one number of odd letters. -/
theorem cw_inj : ∀ w w' : List Bool, w.length = w'.length → w.count true = w'.count true →
    cw w = cw w' → w = w'
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | b :: w, b' :: w', hl, hc, he => by
      have hl' : w.length = w'.length := by simpa using hl
      have hodd : ∀ n : ℕ, ∃ k : ℤ, (3 : ℤ) ^ n = 2 * k + 1 := fun n => by
        obtain ⟨k, hk⟩ := Odd.pow (n := n) (show Odd (3 : ℤ) by decide)
        exact ⟨k, hk⟩
      cases b <;> cases b'
      · have hc' : w.count true = w'.count true := by simpa using hc
        have he' : cw w = cw w' := by
          simp only [cw, Bool.false_eq_true, ↓reduceIte, zero_add] at he
          linarith
        rw [cw_inj w w' hl' hc' he']
      · exfalso
        simp only [cw, Bool.false_eq_true, ↓reduceIte, zero_add] at he
        obtain ⟨k, hk⟩ := hodd (w'.count true)
        omega
      · exfalso
        simp only [cw, Bool.false_eq_true, ↓reduceIte, zero_add] at he
        obtain ⟨k, hk⟩ := hodd (w.count true)
        omega
      · have hc' : w.count true = w'.count true := by simpa using hc
        have he' : cw w = cw w' := by
          simp only [cw, ↓reduceIte, hc'] at he
          linarith
        rw [cw_inj w w' hl' hc' he']

theorem cw_injOn_V (K j : ℕ) : Set.InjOn cw (V K j : Set (List Bool)) := by
  intro w hw w' hw' h
  rw [mem_coe, mem_V] at hw hw'
  exact cw_inj w w' (hw.1.trans hw'.1.symm) (hw.2.trans hw'.2.symm) h

/-! ## Part 3. The collision bound -/

/-- **Sorted-order pair count.** For `f` injective and `≥ 0` on `P`, and `D > 0`:
`D·#{(a,b) ∈ P² : f a ≡ f b (mod D)} ≤ D·|P| + 2·Σ_{a ∈ P} f a`.
(Each `a` has at most `⌊f a / D⌋` congruent partners with a smaller value.) -/
theorem coll_le_of_injOn {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℤ) {D : ℤ}
    (hD : 0 < D) (hf : ∀ a ∈ P, 0 ≤ f a) (hinj : Set.InjOn f (P : Set α)) :
    D * (Coll D f P : ℤ) ≤ D * P.card + 2 * ∑ a ∈ P, f a := by
  classical
  set lt : α → ℕ := fun a => (P.filter (fun b => f b ≡ f a [ZMOD D] ∧ f b < f a)).card with hlt
  have h1 : ∀ a ∈ P, D * (lt a : ℤ) ≤ f a := by
    intro a ha
    set Q := P.filter (fun b => f b ≡ f a [ZMOD D] ∧ f b ≤ f a) with hQ
    have hsub : P.filter (fun b => f b ≡ f a [ZMOD D] ∧ f b < f a) ⊆ Q.erase a := by
      intro b hb
      rw [mem_filter] at hb
      rw [mem_erase, hQ, mem_filter]
      exact ⟨fun h => by subst h; exact lt_irrefl _ hb.2.2, hb.1, hb.2.1, hb.2.2.le⟩
    have haQ : a ∈ Q := by
      rw [hQ, mem_filter]; exact ⟨ha, Int.ModEq.refl _, le_refl _⟩
    have h0 : 0 ≤ f a / D := Int.ediv_nonneg (hf a ha) hD.le
    have hcardQ : Q.card ≤ (f a / D).toNat + 1 := by
      have hQinj : Set.InjOn f (Q : Set α) := hinj.mono (by
        intro x hx; rw [mem_coe, hQ, mem_filter] at hx; exact mem_coe.mpr hx.1)
      rw [← card_image_of_injOn hQinj]
      apply card_le_of_spread _ D _ hD
      · intro t ht t' ht'
        rw [mem_image] at ht ht'
        obtain ⟨b, hb, rfl⟩ := ht
        obtain ⟨b', hb', rfl⟩ := ht'
        rw [hQ, mem_filter] at hb hb'
        exact Int.ModEq.dvd (hb'.2.1.trans hb.2.1.symm)
      · intro t ht t' ht'
        rw [mem_image] at ht ht'
        obtain ⟨b, hb, rfl⟩ := ht
        obtain ⟨b', hb', rfl⟩ := ht'
        rw [hQ, mem_filter] at hb hb'
        have hlt' := Int.lt_ediv_add_one_mul_self (f a) hD
        have := hf b' hb'.1
        push_cast
        rw [Int.toNat_of_nonneg h0]
        linarith [hb.2.2]
    have hla : lt a ≤ (f a / D).toNat := by
      have := card_le_card hsub
      rw [card_erase_of_mem haQ] at this
      simp only [hlt]
      omega
    calc D * (lt a : ℤ) ≤ D * (f a / D) := by
          apply mul_le_mul_of_nonneg_left _ hD.le
          have : ((lt a : ℕ) : ℤ) ≤ ((f a / D).toNat : ℤ) := by exact_mod_cast hla
          rwa [Int.toNat_of_nonneg h0] at this
      _ ≤ f a := Int.mul_ediv_self_le hD.ne'
  have h2 : Coll D f P ≤ P.card + 2 * ∑ a ∈ P, lt a := by
    unfold Coll Xc
    rw [card_filter, sum_product]
    have hpt : ∀ a ∈ P, ∀ b ∈ P, (if f a ≡ f b [ZMOD D] then 1 else 0) ≤
        (if b = a then 1 else 0) + (if f b ≡ f a [ZMOD D] ∧ f b < f a then 1 else 0) +
        (if f a ≡ f b [ZMOD D] ∧ f a < f b then 1 else 0) := by
      intro a ha b hb
      by_cases h : f a ≡ f b [ZMOD D]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        rcases lt_trichotomy (f a) (f b) with h' | h' | h'
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (show f a ≡ f b [ZMOD D] ∧ f a < f b from ⟨h, h'⟩))]; omega
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hinj (mem_coe.mpr hb) (mem_coe.mpr ha) h'.symm))]; omega
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (show f b ≡ f a [ZMOD D] ∧ f b < f a from ⟨h.symm, h'⟩))]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; omega
    calc ∑ a ∈ P, ∑ b ∈ P, (if f a ≡ f b [ZMOD D] then 1 else 0)
        ≤ ∑ a ∈ P, ∑ b ∈ P, ((if b = a then 1 else 0) +
            (if f b ≡ f a [ZMOD D] ∧ f b < f a then 1 else 0) +
            (if f a ≡ f b [ZMOD D] ∧ f a < f b then 1 else 0)) :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => hpt a ha b hb
      _ = P.card + ∑ a ∈ P, lt a + ∑ a ∈ P, lt a := by
          simp only [sum_add_distrib]
          congr 1
          · congr 1
            · rw [card_eq_sum_ones]
              refine sum_congr rfl (fun a ha => ?_)
              rw [sum_ite_eq' P a (fun _ => 1)]
              simp [ha]
            · refine sum_congr rfl (fun a _ => ?_)
              simp only [hlt, card_filter]
          · rw [sum_comm]
            refine sum_congr rfl (fun a _ => ?_)
            simp only [hlt, card_filter]
      _ = _ := by ring
  have h2' : (Coll D f P : ℤ) ≤ P.card + 2 * ∑ a ∈ P, (lt a : ℤ) := by exact_mod_cast h2
  have h3 : D * ∑ a ∈ P, (lt a : ℤ) ≤ ∑ a ∈ P, f a := by
    rw [mul_sum]; exact sum_le_sum h1
  nlinarith

/-- `3^j·Coll3_j(V_{K,j}) ≤ 3^j·C(K,j) + 2·S_{K,j}`. -/
theorem coll3_V_le (K j : ℕ) :
    (3 : ℤ) ^ j * (Coll3 j (V K j) : ℤ) ≤ 3 ^ j * (K.choose j : ℤ) + 2 * Ssum K j := by
  have := coll_le_of_injOn (V K j) cw (D := (3 : ℤ) ^ j) (by positivity)
    (fun a _ => cw_nonneg a) (cw_injOn_V K j)
  rw [card_V] at this
  exact this

lemma three_pow_mul_choose_le (K j : ℕ) : 3 ^ j * K.choose j ≤ 4 ^ K := by
  by_cases h : j ≤ K
  · have e := add_pow (3 : ℕ) 1 K
    rw [show (3 : ℕ) + 1 = 4 by norm_num] at e
    rw [e]
    have := single_le_sum (f := fun m => 3 ^ m * 1 ^ (K - m) * K.choose m)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
    simpa using this
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **Sharp form**: `3^j·Σ_{y mod 3^j} N_{K,j}(y)² ≤ 3^j·C(K,j) + 2·Σ_{i<j} C(K,i)(2^K − 3^i)`. -/
theorem collision_bound_sharp (K j : ℕ) :
    (3 : ℤ) ^ j * ((∑ y ∈ range (3 ^ j), N K j y ^ 2 : ℕ) : ℤ) ≤
      3 ^ j * (K.choose j : ℤ) + 2 * ∑ i ∈ range j, (K.choose i : ℤ) * (2 ^ K - 3 ^ i) := by
  rw [← coll3_V_eq_sum_sq, ← Sclosed, ← Ssum_eq]
  exact coll3_V_le K j

/-- **The collision bound (Hart, constant 3)**: `3^j·Σ_{y mod 3^j} N_{K,j}(y)² ≤ 3·4^K`. -/
theorem collision_bound (K j : ℕ) : 3 ^ j * ∑ y ∈ range (3 ^ j), N K j y ^ 2 ≤ 3 * 4 ^ K := by
  rw [← coll3_V_eq_sum_sq]
  have h1 := coll3_V_le K j
  have h2 := Ssum_le K j
  have h3 : ((3 ^ j * K.choose j : ℕ) : ℤ) ≤ ((4 ^ K : ℕ) : ℤ) := by
    exact_mod_cast three_pow_mul_choose_le K j
  push_cast at h3
  have : ((3 ^ j * Coll3 j (V K j) : ℕ) : ℤ) ≤ ((3 * 4 ^ K : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast this

/-- `‖N_{K,j}‖_2² ≤ 3·4^K / 3^j`. -/
theorem nN_two_sq_le (K j : ℕ) : nN K j 2 ^ 2 ≤ 3 * 4 ^ K / 3 ^ j := by
  have hS : (∑ y ∈ range (3 ^ j), ((N K j y : ℕ) : ℝ) ^ (2 : ℝ)) =
      ((∑ y ∈ range (3 ^ j), N K j y ^ 2 : ℕ) : ℝ) := by
    push_cast
    simp_rw [Real.rpow_two]
  have hnn : (0 : ℝ) ≤ ((∑ y ∈ range (3 ^ j), N K j y ^ 2 : ℕ) : ℝ) := by positivity
  unfold nN
  rw [hS, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  rw [le_div_iff₀ (by positivity)]
  have h := collision_bound K j
  have : ((3 ^ j * ∑ y ∈ range (3 ^ j), N K j y ^ 2 : ℕ) : ℝ) ≤ ((3 * 4 ^ K : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at this ⊢
  linarith

/-- `‖N_{K,j}‖_2 ≤ √(3·4^K / 3^j)`. -/
theorem nN_two_le (K j : ℕ) : nN K j 2 ≤ Real.sqrt (3 * 4 ^ K / 3 ^ j) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (nN_two_sq_le K j))

/-- **Lemma C at `q = 2` with the constant-3 collision bound** (aligned windows, `F`). -/
theorem lemmaC_two {K L e : ℕ} (hKL : K ≤ L) (m : ℕ → ℕ) (hm : ∀ J, 3 ^ J ≤ 2 ^ m J) :
    (F K L e : ℝ) ≤ ∑ J ∈ (range (K + 1)).filter (fun J => K - J ≤ e),
      min ((K.choose J : ℕ) : ℝ) (Real.sqrt (3 * 4 ^ K / 3 ^ J) *
        Real.sqrt (2 * (F (m J) (L - K) (e - (K - J)) : ℝ))) := by
  refine (lemmaC hKL (q := 2) (by norm_num) m hm).trans
    (sum_le_sum fun J _ => min_le_min_left _ ?_)
  have hs : (2 * (F (m J) (L - K) (e - (K - J)) : ℝ)) ^ (1 - 1 / (2 : ℝ)) =
      Real.sqrt (2 * (F (m J) (L - K) (e - (K - J)) : ℝ)) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [hs]
  exact mul_le_mul_of_nonneg_right (nN_two_le K J) (Real.sqrt_nonneg _)

/-! ## Part 4. Every interval, actual endpoints -/

/-- Class `j` of `[a, a + 2^K)`: the points with `j` odd letters among the first `K`. -/
def cls (a : ℤ) (K j : ℕ) : Finset ℤ :=
  (Ico a (a + 2 ^ K)).filter (fun x => (pw 1 x K).count true = j)

/-- `M_j(y) = #{x ∈ [a, a+2^K) of class j : T^K x = y}`. -/
def Mj (a : ℤ) (K j : ℕ) (y : ℤ) : ℕ := ((cls a K j).filter (fun x => (Td 1)^[K] x = y)).card

lemma two_pow_dvd_of_pw_eq {K : ℕ} {x x' : ℤ} (h : pw 1 x K = pw 1 x' K) :
    (2 : ℤ) ^ K ∣ x - x' := by
  have i1 := iterate_identity (d := 1) (by norm_num) K x
  have i2 := iterate_identity (d := 1) (by norm_num) K x'
  rw [h] at i1
  have hd : (2 : ℤ) ^ K ∣ (x - x') * 3 ^ (pw 1 x' K).count true :=
    ⟨(Td 1)^[K] x - (Td 1)^[K] x', by linear_combination i2 - i1⟩
  exact (isCoprime_three_two _ K).symm.dvd_of_dvd_mul_right hd

/-- Terras injectivity on any interval of length `2^K`. -/
theorem pw_injOn_Ico {K : ℕ} {a x x' : ℤ} (hx : x ∈ Ico a (a + 2 ^ K))
    (hx' : x' ∈ Ico a (a + 2 ^ K)) (h : pw 1 x K = pw 1 x' K) : x = x' := by
  rw [mem_Ico] at hx hx'
  have hd' := two_pow_dvd_of_pw_eq h
  have : x - x' = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd'
    rw [abs_lt]; constructor <;> omega
  omega

/-- Same class and same endpoint ⇒ congruent numerators mod `3^j`. -/
lemma cw_modEq_of_endpoint {K j : ℕ} {x x' : ℤ} (hj : (pw 1 x K).count true = j)
    (hj' : (pw 1 x' K).count true = j) (h : (Td 1)^[K] x = (Td 1)^[K] x') :
    cw (pw 1 x K) ≡ cw (pw 1 x' K) [ZMOD 3 ^ j] := by
  have i1 := iterate_identity (d := 1) (by norm_num) K x
  have i2 := iterate_identity (d := 1) (by norm_num) K x'
  rw [hj] at i1
  rw [hj'] at i2
  rw [Int.modEq_iff_dvd]
  exact ⟨x - x', by rw [h] at i1; linear_combination i1 - i2⟩

/-- Same-endpoint pairs of class `j` inject into the mod-`3^j` collisions of `V_{K,j}`. -/
theorem interval_pairs_le (a : ℤ) (K j : ℕ) :
    (((cls a K j) ×ˢ (cls a K j)).filter
      (fun p => (Td 1)^[K] p.1 = (Td 1)^[K] p.2)).card ≤ Coll3 j (V K j) := by
  unfold Coll3 Coll Xc
  refine card_le_card_of_injOn (fun p => (pw 1 p.1 K, pw 1 p.2 K)) ?_ ?_
  · intro p hp
    rw [mem_coe, mem_filter, mem_product, cls, mem_filter, mem_filter] at hp
    rw [mem_coe, mem_filter, mem_product, mem_V, mem_V]
    exact ⟨⟨⟨pw_length _ _ _, hp.1.1.2⟩, ⟨pw_length _ _ _, hp.1.2.2⟩⟩,
      cw_modEq_of_endpoint hp.1.1.2 hp.1.2.2 hp.2⟩
  · intro p hp p' hp' h
    rw [mem_coe, mem_filter, mem_product, cls, mem_filter, mem_filter] at hp hp'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (pw_injOn_Ico hp.1.1.1 hp'.1.1.1 h.1) (pw_injOn_Ico hp.1.2.1 hp'.1.2.1 h.2)

/-- `Σ_y M_j(y)²` is the number of same-endpoint pairs. -/
theorem sum_Mj_sq (a : ℤ) (K j : ℕ) :
    ∑ y ∈ (cls a K j).image ((Td 1)^[K]), Mj a K j y ^ 2 =
      (((cls a K j) ×ˢ (cls a K j)).filter
        (fun p => (Td 1)^[K] p.1 = (Td 1)^[K] p.2)).card := by
  classical
  have hmaps : ∀ p ∈ ((cls a K j) ×ˢ (cls a K j)).filter
      (fun p => (Td 1)^[K] p.1 = (Td 1)^[K] p.2), (Td 1)^[K] p.1 ∈ (cls a K j).image ((Td 1)^[K]) := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    exact mem_image_of_mem _ hp.1.1
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl (fun y _ => ?_)
  unfold Mj
  rw [sq, ← card_product]
  congr 1
  ext p
  simp only [mem_filter, mem_product]
  constructor
  · intro h
    exact ⟨⟨⟨h.1.1, h.2.1⟩, h.1.2.trans h.2.2.symm⟩, h.1.2⟩
  · intro h
    exact ⟨⟨h.1.1.1, h.2⟩, h.1.1.2, h.1.2.symm.trans h.2⟩

/-- **The collision bound on every interval** `[a, a+2^K)`, `a ∈ ℤ`, actual endpoints:
`3^j·Σ_y M_j(y)² ≤ 3·4^K`. -/
theorem interval_collision_bound (a : ℤ) (K j : ℕ) :
    3 ^ j * ∑ y ∈ (cls a K j).image ((Td 1)^[K]), Mj a K j y ^ 2 ≤ 3 * 4 ^ K := by
  rw [sum_Mj_sq]
  refine le_trans (Nat.mul_le_mul_left _ (interval_pairs_le a K j)) ?_
  rw [coll3_V_eq_sum_sq]
  exact collision_bound K j

/-! ## Part 5. The one-stage bound -/

/-- `A(t, B) = #{words of length t with ≤ B even letters} = Σ_{k ≤ t, t − k ≤ B} C(t,k)`. -/
def Abad (t B : ℕ) : ℕ := ∑ k ∈ (range (t + 1)).filter (fun k => t - k ≤ B), t.choose k

/-- **Chernoff**: `A(t,B)·z^B ≤ (1+z)^t` for `0 < z ≤ 1`. -/
theorem Abad_mul_pow_le (t B : ℕ) {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) :
    (Abad t B : ℝ) * z ^ B ≤ (1 + z) ^ t := by
  unfold Abad
  push_cast
  rw [sum_mul, add_pow]
  calc ∑ k ∈ (range (t + 1)).filter (fun k => t - k ≤ B), (t.choose k : ℝ) * z ^ B
      ≤ ∑ k ∈ (range (t + 1)).filter (fun k => t - k ≤ B), 1 ^ k * z ^ (t - k) * (t.choose k : ℝ) :=
        sum_le_sum (fun k hk => by
          rw [mem_filter] at hk
          rw [one_pow, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1 hk.2) (by positivity))
    _ ≤ ∑ k ∈ range (t + 1), 1 ^ k * z ^ (t - k) * (t.choose k : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

/-- **Counting by residues mod `2^t`.** A set of integers in `[lo, lo+n)` with `e_t ≤ B`
has at most `(⌊n/2^t⌋ + 1)·A(t,B)` elements. -/
theorem card_le_of_epar (Z : Finset ℤ) (lo : ℤ) (n t B : ℕ)
    (hZ : ∀ z ∈ Z, lo ≤ z ∧ z < lo + n ∧ epar t z ≤ B) :
    Z.card ≤ (n / 2 ^ t + 1) * Abad t B := by
  classical
  set W := ((range (t + 1)).filter (fun k => t - k ≤ B)).biUnion (fun k => V t k) with hW
  have hWc : W.card ≤ Abad t B := by
    refine card_biUnion_le.trans (le_of_eq ?_)
    unfold Abad
    exact sum_congr rfl (fun k _ => card_V t k)
  have hP : (0 : ℤ) < 2 ^ t := by positivity
  have hmaps : ∀ z ∈ Z, (pw 1 z t, ((z - lo) / 2 ^ t).toNat) ∈ W ×ˢ range (n / 2 ^ t + 1) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hZ z hz
    rw [mem_product, hW, mem_biUnion, mem_range]
    refine ⟨⟨(pw 1 z t).count true, ?_, mem_V.mpr ⟨pw_length _ _ _, rfl⟩⟩, ?_⟩
    · rw [mem_filter, mem_range]
      unfold epar at h3
      rw [count_false_pw] at h3
      have := List.count_le_length (a := true) (l := pw 1 z t)
      rw [pw_length] at this
      omega
    · have hq0 : 0 ≤ (z - lo) / 2 ^ t := Int.ediv_nonneg (by linarith) hP.le
      have hq : (z - lo) / 2 ^ t ≤ (n : ℤ) / 2 ^ t := Int.ediv_le_ediv hP (by linarith)
      have hc : ((n / 2 ^ t : ℕ) : ℤ) = (n : ℤ) / 2 ^ t := by push_cast; rfl
      omega
  have hinj : Set.InjOn (fun z => (pw 1 z t, ((z - lo) / 2 ^ t).toNat)) (Z : Set ℤ) := by
    intro z hz z' hz' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, -, -⟩ := hZ z (mem_coe.mp hz)
    obtain ⟨h1', -, -⟩ := hZ z' (mem_coe.mp hz')
    have hq0 : 0 ≤ (z - lo) / 2 ^ t := Int.ediv_nonneg (by linarith) hP.le
    have hq0' : 0 ≤ (z' - lo) / 2 ^ t := Int.ediv_nonneg (by linarith) hP.le
    have hq : (z - lo) / 2 ^ t = (z' - lo) / 2 ^ t := by omega
    have e1 := Int.mul_ediv_add_emod (z - lo) (2 ^ t)
    have e2 := Int.mul_ediv_add_emod (z' - lo) (2 ^ t)
    have r1 := Int.emod_nonneg (z - lo) hP.ne'
    have r2 := Int.emod_lt_of_pos (z - lo) hP
    have r1' := Int.emod_nonneg (z' - lo) hP.ne'
    have r2' := Int.emod_lt_of_pos (z' - lo) hP
    have hd := two_pow_dvd_of_pw_eq h.1
    have : z - z' = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd
      rw [hq] at e1
      rw [abs_lt]; constructor <;> linarith
    linarith
  calc Z.card ≤ (W ×ˢ range (n / 2 ^ t + 1)).card := card_le_card_of_injOn _ hmaps hinj
    _ = W.card * (n / 2 ^ t + 1) := by rw [card_product, card_range]
    _ ≤ Abad t B * (n / 2 ^ t + 1) := Nat.mul_le_mul_right _ hWc
    _ = _ := mul_comm _ _

/-- `c_w < 2^{|w|}·3^{#odd(w)}`. -/
lemma cw_lt (w : List Bool) : cw w < 2 ^ w.length * 3 ^ w.count true := by
  induction w with
  | nil => simp [cw]
  | cons b w ih =>
    simp only [cw, List.length_cons, List.count_cons, pow_succ]
    have h3 : (0 : ℤ) < 3 ^ w.count true := by positivity
    have h2 : (1 : ℤ) ≤ 2 ^ w.length := one_le_pow₀ (by norm_num)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, beq_iff_eq, add_zero]
      nlinarith
    · simp only [↓reduceIte, beq_self_eq_true, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h2 h3.le]

/-- **Endpoints of a class lie in `2·3^j` consecutive integers** (any interval). -/
theorem endpoint_span (a : ℤ) (K j : ℕ) :
    ∀ x ∈ cls a K j, (3 ^ j * a + 2 ^ K - 1) / 2 ^ K ≤ (Td 1)^[K] x ∧
      (Td 1)^[K] x < (3 ^ j * a + 2 ^ K - 1) / 2 ^ K + 2 * 3 ^ j := by
  intro x hx
  rw [cls, mem_filter, mem_Ico] at hx
  obtain ⟨⟨hx1, hx2⟩, hj⟩ := hx
  have i1 := iterate_identity (d := 1) (by norm_num) K x
  have hc := cw_lt (pw 1 x K)
  have hc0 := cw_nonneg (pw 1 x K)
  rw [pw_length, hj] at hc
  rw [hj] at i1
  set P : ℤ := 2 ^ K with hPdef
  set D : ℤ := 3 ^ j with hDdef
  set lo := (D * a + P - 1) / P with hlo
  set Y := (Td 1)^[K] x
  have hP : 0 < P := by positivity
  have hD : 0 < D := by positivity
  have l1 : lo * P ≤ D * a + P - 1 := Int.ediv_mul_le _ hP.ne'
  have l2 : D * a + P - 1 < (lo + 1) * P := Int.lt_ediv_add_one_mul_self _ hP
  have m1 : D * a ≤ D * x := mul_le_mul_of_nonneg_left hx1 hD.le
  have m2 : D * x < D * (a + P) := mul_lt_mul_of_pos_left hx2 hD
  constructor
  · by_contra hcon
    push Not at hcon
    have : P * (Y + 1) ≤ P * lo := mul_le_mul_of_nonneg_left (by omega) hP.le
    have i1' : P * Y = D * x + 1 * cw (pw 1 x K) := i1
    nlinarith
  · by_contra hcon
    push Not at hcon
    have : P * (lo + 2 * D) ≤ P * Y := mul_le_mul_of_nonneg_left hcon hP.le
    have i1' : P * Y = D * x + 1 * cw (pw 1 x K) := i1
    nlinarith

lemma epar_mono {L L' : ℕ} (h : L ≤ L') (x : ℤ) : epar L x ≤ epar L' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold epar
  rw [pw_add, List.count_append]
  omega

/-- Bad points of class `J` in `[a, a+2^K)`: `e_L(x) ≤ e`. -/
def badCls (a : ℤ) (K L e J : ℕ) : Finset ℤ := (cls a K J).filter (fun x => epar L x ≤ e)

/-- The trivial bound `#badCls ≤ C(K,J)` (Terras injectivity). -/
theorem badCls_le_choose (a : ℤ) (K L e J : ℕ) : (badCls a K L e J).card ≤ K.choose J := by
  rw [← card_V]
  refine card_le_card_of_injOn (fun x => pw 1 x K) ?_ ?_
  · intro x hx
    rw [mem_coe, badCls, cls, mem_filter, mem_filter] at hx
    rw [mem_coe, mem_V]
    exact ⟨pw_length _ _ _, hx.1.2⟩
  · intro x hx x' hx' h
    rw [mem_coe, badCls, cls, mem_filter, mem_filter] at hx hx'
    exact pw_injOn_Ico hx.1.1 hx'.1.1 h

/-- **Cauchy step, unsimplified.** For `K + t ≤ L`:
`3^J·#bad_J² ≤ 3·4^K·(⌊2·3^J/2^t⌋ + 1)·A(t, e − (K−J))`. -/
theorem badCls_sq_le (a : ℤ) {K L e J t : ℕ} (ht : K + t ≤ L) :
    3 ^ J * (badCls a K L e J).card ^ 2 ≤
      3 * 4 ^ K * ((2 * 3 ^ J / 2 ^ t + 1) * Abad t (e - (K - J))) := by
  classical
  set Y := (badCls a K L e J).image ((Td 1)^[K]) with hY
  have hsub : ∀ x ∈ badCls a K L e J, x ∈ cls a K J := fun x hx => (mem_filter.mp hx).1
  -- card bad ≤ Σ_{y ∈ Y} M_J(y)
  have hcard : (badCls a K L e J).card ≤ ∑ y ∈ Y, Mj a K J y := by
    rw [card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem ((Td 1)^[K]) hx)]
    refine sum_le_sum (fun y _ => card_le_card ?_)
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hsub x hx.1, hx.2⟩
  have hYsub : Y ⊆ (cls a K J).image ((Td 1)^[K]) := image_subset_image (fun x hx => hsub x hx)
  have hsq : ∑ y ∈ Y, Mj a K J y ^ 2 ≤
      ∑ y ∈ (cls a K J).image ((Td 1)^[K]), Mj a K J y ^ 2 :=
    sum_le_sum_of_subset hYsub
  have hCS := sq_sum_le_card_mul_sum_sq (s := Y) (f := fun y => Mj a K J y)
  -- |Y| bound
  have hYc : Y.card ≤ (2 * 3 ^ J / 2 ^ t + 1) * Abad t (e - (K - J)) := by
    apply card_le_of_epar Y ((3 ^ J * a + 2 ^ K - 1) / 2 ^ K) (2 * 3 ^ J) t
    intro y hy
    rw [hY, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hsp := endpoint_span a K J x (hsub x hx)
    rw [badCls, cls, mem_filter, mem_filter] at hx
    refine ⟨hsp.1, by push_cast; exact hsp.2, ?_⟩
    have h1 := epar_mono ht x
    have h2 := epar_add x K t
    rw [hx.1.2] at h2
    omega
  have hI := interval_collision_bound a K J
  calc 3 ^ J * (badCls a K L e J).card ^ 2
      ≤ 3 ^ J * (∑ y ∈ Y, Mj a K J y) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 2)
    _ ≤ 3 ^ J * (Y.card * ∑ y ∈ Y, Mj a K J y ^ 2) := Nat.mul_le_mul_left _ hCS
    _ = Y.card * (3 ^ J * ∑ y ∈ Y, Mj a K J y ^ 2) := by ring
    _ ≤ Y.card * (3 * 4 ^ K) :=
        Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ hsq) hI)
    _ ≤ ((2 * 3 ^ J / 2 ^ t + 1) * Abad t (e - (K - J))) * (3 * 4 ^ K) :=
        Nat.mul_le_mul_right _ hYc
    _ = _ := by ring

/-- **Hart's per-class one-stage bound** (every interval `[a, a+2^K)`, `a ∈ ℤ`): if `K + t ≤ L`
and `2^t ≤ 3^J`, then `2^t·#{x of class J : e_L(x) ≤ e}² ≤ 9·4^K·A(t, e − (K−J))`, i.e.
`#bad_J ≤ 3·2^K·(A(t,B)/2^t)^{1/2}`. -/
theorem badCls_sq_le_hart (a : ℤ) {K L e J t : ℕ} (ht : K + t ≤ L) (h2 : 2 ^ t ≤ 3 ^ J) :
    2 ^ t * (badCls a K L e J).card ^ 2 ≤ 9 * 4 ^ K * Abad t (e - (K - J)) := by
  have h := badCls_sq_le a (e := e) (J := J) ht
  set c := (badCls a K L e J).card
  set A := Abad t (e - (K - J))
  have hq : (2 * 3 ^ J / 2 ^ t + 1) * 2 ^ t ≤ 3 * 3 ^ J := by
    have := Nat.div_mul_le_self (2 * 3 ^ J) (2 ^ t)
    rw [add_mul, one_mul]; omega
  have hpos : 0 < 3 ^ J := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc 3 ^ J * (2 ^ t * c ^ 2) = 2 ^ t * (3 ^ J * c ^ 2) := by ring
    _ ≤ 2 ^ t * (3 * 4 ^ K * ((2 * 3 ^ J / 2 ^ t + 1) * A)) := Nat.mul_le_mul_left _ h
    _ = 3 * 4 ^ K * A * ((2 * 3 ^ J / 2 ^ t + 1) * 2 ^ t) := by ring
    _ ≤ 3 * 4 ^ K * A * (3 * 3 ^ J) := Nat.mul_le_mul_left _ hq
    _ = 3 ^ J * (9 * 4 ^ K * A) := by ring

/-- Real form: `#bad_J ≤ 3·2^K·√(A(t,B)/2^t)`. -/
theorem badCls_le_sqrt (a : ℤ) {K L e J t : ℕ} (ht : K + t ≤ L) (h2 : 2 ^ t ≤ 3 ^ J) :
    ((badCls a K L e J).card : ℝ) ≤ 3 * 2 ^ K * Real.sqrt (Abad t (e - (K - J)) / 2 ^ t) := by
  have h := badCls_sq_le_hart a (e := e) ht h2
  have h' : (2 : ℝ) ^ t * ((badCls a K L e J).card : ℝ) ^ 2 ≤
      9 * 4 ^ K * (Abad t (e - (K - J)) : ℝ) := by exact_mod_cast h
  have hpos : (0 : ℝ) < 2 ^ t := by positivity
  have e1 : 3 * (2 : ℝ) ^ K * Real.sqrt (Abad t (e - (K - J)) / 2 ^ t) =
      Real.sqrt (9 * 4 ^ K * (Abad t (e - (K - J)) / 2 ^ t)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, show (4 : ℝ) ^ K = (2 ^ K) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)]
  rw [e1]
  apply Real.le_sqrt_of_sq_le
  rw [mul_div_assoc', le_div_iff₀ hpos]
  linarith

/-- `#{x ∈ [a, a+2^K) : e_L(x) ≤ e}`. -/
def cntI (a : ℤ) (K L e : ℕ) : ℕ := ((Ico a (a + 2 ^ K)).filter (fun x => epar L x ≤ e)).card

/-- **The one-stage bound (Hart), symbolic form, every interval.** For any choice of test
lengths `t J` with `K + t J ≤ L` and `2^{t J} ≤ 3^J`:
`#{x ∈ [a, a+2^K) : e_L(x) ≤ e} ≤ Σ_{J ≤ K} min{C(K,J), 3·2^K·√(A(t_J, e − (K−J))/2^{t_J})}`;
combine with `Abad_mul_pow_le` for `A(t,B)/2^t ≤ z^{−B}((1+z)/2)^t`. -/
theorem one_stage (a : ℤ) (K L e : ℕ) (t : ℕ → ℕ) (ht : ∀ J, K + t J ≤ L)
    (h2 : ∀ J, 2 ^ t J ≤ 3 ^ J) :
    (cntI a K L e : ℝ) ≤ ∑ J ∈ range (K + 1), min ((K.choose J : ℕ) : ℝ)
      (3 * 2 ^ K * Real.sqrt (Abad (t J) (e - (K - J)) / 2 ^ t J)) := by
  classical
  have hmaps : ∀ x ∈ (Ico a (a + 2 ^ K)).filter (fun x => epar L x ≤ e),
      (pw 1 x K).count true ∈ range (K + 1) := by
    intro x _
    rw [mem_range]
    have := List.count_le_length (a := true) (l := pw 1 x K)
    rw [pw_length] at this
    omega
  unfold cntI
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  refine sum_le_sum (fun J _ => ?_)
  have hb : (((Ico a (a + 2 ^ K)).filter (fun x => epar L x ≤ e)).filter
      (fun x => (pw 1 x K).count true = J)) = badCls a K L e J := by
    ext x; simp only [badCls, cls, mem_filter]; tauto
  rw [hb]
  exact le_min (by exact_mod_cast badCls_le_choose a K L e J) (badCls_le_sqrt a (ht J) (h2 J))

end CollatzConjecture.Ledger.IntervalCollisionBound
