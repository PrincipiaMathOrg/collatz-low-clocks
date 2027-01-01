import Collatz.Community.Ledger.OffCoherentDecay

/-!
# Block-2 collision counts: the combinatorial core of td-avg (as corrected by critic-357)

Words are `List Bool` (`true` = odd letter); `c_w` is the landed `cw`
(`c_w = Σ_i 3^{J−1−i}2^{q_i}`).  `y_w = T^K(r_w)` is characterised by `IsYmap J K`
(`0 ≤ y_w < 3^J`, `2^K y_w ≡ c_w mod 3^J`); the `n`-bit window collisions of td-avg are
`Coll_n(C) = #{(w,w') ∈ C² : y_w ≡ y_{w'} (mod 2^n)}` (`Coll_u_eq_Coll_y`: the same as the
collisions of any `u` with `2^n ∣ 3^J u_w + y_w`).  `Coll3_m(P) = #{c_p ≡ c_{p'} mod 3^m}`.

* `cw_concat`, `cw_concat'`: `c_{ps} = 3^{J−m}c_p + 2^a c_s`.
* `Xc_sq_le` (cross Cauchy–Schwarz), `Xc_shift_le` (`Σ N_ρ N_{ρ−δ} ≤ Σ N_ρ²`),
  `card_le_of_spread` (residue class in a short interval).
* `IsYmap_unique`, `IsYmap_exists`, `coll_long_window` (Prop 1: `3^J ≤ 2^n ⇒ Coll_n = Coll3_J`).
* **Lemma 3**: `coll3_cat_le`, `coll3_blockProd_le` (sub-multiplicativity over blocks).
* **Lemma 2**: `lemma2` (`2·3^m ≤ D·2^n ⇒ Coll_n(P×S) ≤ D·|S|²·Coll3_m(P)`), `lemma2_tdavg`
  (td-avg's `4·3^m ≤ D·2^n`).
* **Theorem 1**: `coll_biUnion_le` (Minkowski), `theorem1`.
* **L∞**: `maxFib_cat` (largest fibres sub-multiplicative), `lemma2_maxFib`
  (`3^m ≤ D·2^n ⇒` max fibre of `y mod 2^n` on `P×S` `≤ D·|S|·maxfib(P)`).
-/

namespace CollatzConjecture.Ledger.BlockTwoCollisions

open Finset
open CollatzConjecture.Ledger.OffCoherentDecay (cw cw_append)

/-! ## Part 0. Generic collision counts -/

/-- Cross collision count `#{(a,b) ∈ A × B : f a ≡ g b (mod N)}`. -/
def Xc {α : Type*} (N : ℤ) (f g : α → ℤ) (A B : Finset α) : ℕ :=
  ((A ×ˢ B).filter (fun q => f q.1 ≡ g q.2 [ZMOD N])).card

/-- Collision count `#{(a,a') ∈ A² : f a ≡ f a' (mod N)}`. -/
def Coll {α : Type*} (N : ℤ) (f : α → ℤ) (A : Finset α) : ℕ := Xc N f f A A

/-- Fibre size `#{a ∈ A : f a mod N = ρ}`. -/
def fib {α : Type*} (N : ℤ) (f : α → ℤ) (A : Finset α) (ρ : ℤ) : ℕ :=
  (A.filter (fun a => f a % N = ρ)).card

lemma Xc_eq_sum {α : Type*} (N : ℤ) (f g : α → ℤ) (A B : Finset α) (R : Finset ℤ)
    (hA : ∀ a ∈ A, f a % N ∈ R) :
    Xc N f g A B = ∑ ρ ∈ R, fib N f A ρ * fib N g B ρ := by
  unfold Xc fib
  simp only [card_filter]
  rw [Finset.sum_product]
  simp_rw [sum_mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl (fun a ha => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq]
  simp only [hA a ha, ite_true, Int.ModEq]
  by_cases h : f a % N = g b % N
  · simp [h]
  · simp [h, Ne.symm h]

/-- Cauchy–Schwarz for cross collisions: `Xc(A,B)² ≤ Coll(A)·Coll(B)`. -/
theorem Xc_sq_le {α : Type*} (N : ℤ) (f g : α → ℤ) (A B : Finset α) :
    (Xc N f g A B) ^ 2 ≤ Coll N f A * Coll N g B := by
  classical
  set R := A.image (fun a => f a % N) ∪ B.image (fun b => g b % N)
  have hA : ∀ a ∈ A, f a % N ∈ R := fun a ha => mem_union_left _ (mem_image_of_mem _ ha)
  have hB : ∀ b ∈ B, g b % N ∈ R := fun b hb => mem_union_right _ (mem_image_of_mem _ hb)
  unfold Coll
  rw [Xc_eq_sum N f g A B R hA, Xc_eq_sum N f f A A R hA, Xc_eq_sum N g g B B R hB]
  have := sum_mul_sq_le_sq_mul_sq R (fib N f A) (fib N g B)
  simpa [sq] using this

lemma Coll_add_const {α : Type*} (N : ℤ) (f : α → ℤ) (δ : ℤ) (A : Finset α) :
    Coll N (fun a => f a + δ) A = Coll N f A := by
  unfold Coll Xc
  congr 1
  refine filter_congr (fun q _ => ?_)
  exact ⟨fun h => Int.ModEq.add_right_cancel' δ h, fun h => Int.ModEq.add_right δ h⟩

/-- **Shifted collisions.** For any shift `δ`,
`#{(a,a') ∈ A² : f a ≡ f a' + δ (mod N)} ≤ Coll(A)` (`Σ_ρ N_ρ N_{ρ−δ} ≤ Σ_ρ N_ρ²`). -/
theorem Xc_shift_le {α : Type*} (N : ℤ) (f : α → ℤ) (δ : ℤ) (A : Finset α) :
    Xc N f (fun a => f a + δ) A A ≤ Coll N f A := by
  have h := Xc_sq_le N f (fun a => f a + δ) A A
  rw [Coll_add_const] at h
  nlinarith

lemma Coll_le_sq_card {α : Type*} (N : ℤ) (f : α → ℤ) (A : Finset α) :
    Coll N f A ≤ A.card ^ 2 := by
  unfold Coll Xc
  calc _ ≤ (A ×ˢ A).card := card_filter_le _ _
    _ = A.card ^ 2 := by rw [card_product, sq]

/-- A set of integers, pairwise congruent mod `M > 0`, with all differences `< D·M`,
has at most `D` elements. -/
theorem card_le_of_spread (T : Finset ℤ) (M : ℤ) (D : ℕ) (hM : 0 < M)
    (hdiv : ∀ t ∈ T, ∀ t' ∈ T, M ∣ t - t') (hspr : ∀ t ∈ T, ∀ t' ∈ T, t - t' < D * M) :
    T.card ≤ D := by
  rcases T.eq_empty_or_nonempty with h | hne
  · simp [h]
  set t₁ := T.min' hne
  have ht₁ : t₁ ∈ T := min'_mem T hne
  have hle : ∀ t ∈ T, t₁ ≤ t := fun t ht => min'_le T t ht
  let g : ℤ → ℕ := fun t => ((t - t₁) / M).toNat
  have hmaps : ∀ t ∈ T, g t ∈ range D := by
    intro t ht
    simp only [mem_range, g]
    have h1 : (t - t₁) / M < D := Int.ediv_lt_of_lt_mul hM (by linarith [hspr t ht t₁ ht₁])
    have h2 : 0 ≤ (t - t₁) / M := Int.ediv_nonneg (by linarith [hle t ht]) hM.le
    omega
  have hinj : Set.InjOn g T := by
    intro t ht t' ht' he
    simp only [g] at he
    have h2 : 0 ≤ (t - t₁) / M := Int.ediv_nonneg (by linarith [hle t ht]) hM.le
    have h2' : 0 ≤ (t' - t₁) / M := Int.ediv_nonneg (by linarith [hle t' ht']) hM.le
    have he' : (t - t₁) / M = (t' - t₁) / M := by omega
    have e1 := Int.ediv_mul_cancel (hdiv t ht t₁ ht₁)
    have e2 := Int.ediv_mul_cancel (hdiv t' ht' t₁ ht₁)
    rw [he'] at e1
    linarith
  calc T.card ≤ (range D).card := card_le_card_of_injOn g hmaps hinj
    _ = D := card_range D


lemma Xc_eq_double {α : Type*} (N : ℤ) (f g : α → ℤ) (A B : Finset α) :
    Xc N f g A B = ∑ a ∈ A, ∑ b ∈ B, if f a ≡ g b [ZMOD N] then 1 else 0 := by
  unfold Xc
  rw [card_filter, Finset.sum_product]

/-- Collisions are unchanged under an injective relabelling. -/
lemma Coll_image {α β : Type*} [DecidableEq β] (N : ℤ) (y : β → ℤ) (F : α → β) (A : Finset α)
    (hF : Set.InjOn F A) : Coll N y (A.image F) = Coll N (fun a => y (F a)) A := by
  unfold Coll
  rw [Xc_eq_double, Xc_eq_double, sum_image hF]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_image hF]

lemma isCoprime_three_two (j e : ℕ) : IsCoprime ((3 : ℤ) ^ j) ((2 : ℤ) ^ e) :=
  IsCoprime.pow ⟨1, -1, by norm_num⟩

/-! ## Part 1. Words, `c_w`, and the concatenation identity -/

/-- **Concatenation identity** (td-avg §2): if `p` has length `a` and `s` has `j` odd letters,
`c_{ps} = 3^j·c_p + 2^a·c_s`.  (The landed `cw_append`.) -/
theorem cw_concat {p s : List Bool} {a j : ℕ} (hp : p.length = a) (hs : s.count true = j) :
    cw (p ++ s) = 3 ^ j * cw p + 2 ^ a * cw s := by
  rw [cw_append, hp, hs]

/-- The same identity in td-avg's notation: `p` with `m` odd letters, `ps` with `J`,
`c_{ps} = 3^{J−m}·c_p + 2^a·c_s`. -/
theorem cw_concat' {p s : List Bool} {a m J : ℕ} (hp : p.length = a) (hpm : p.count true = m)
    (hJ : (p ++ s).count true = J) :
    cw (p ++ s) = 3 ^ (J - m) * cw p + 2 ^ a * cw s := by
  have : s.count true = J - m := by rw [List.count_append] at hJ; omega
  exact cw_concat hp this

/-- Concatenation set `P × S = {p ++ s}`. -/
def cat (P S : Finset (List Bool)) : Finset (List Bool) := (P ×ˢ S).image (fun q => q.1 ++ q.2)

lemma cat_injOn {P S : Finset (List Bool)} {a : ℕ} (hP : ∀ p ∈ P, p.length = a) :
    Set.InjOn (fun q : List Bool × List Bool => q.1 ++ q.2) ↑(P ×ˢ S) := by
  rintro ⟨p, s⟩ h ⟨p', s'⟩ h' he
  simp only [coe_product, Set.mem_prod, mem_coe] at h h'
  have := List.append_inj (s₁ := p) (s₂ := p') he (by rw [hP p h.1, hP p' h'.1])
  have h2 : s = s' := this.2
  rw [this.1, h2]

lemma Coll_cat {P S : Finset (List Bool)} {a : ℕ} (hP : ∀ p ∈ P, p.length = a) (N : ℤ)
    (y : List Bool → ℤ) : Coll N y (cat P S) = Coll N (fun q => y (q.1 ++ q.2)) (P ×ˢ S) :=
  Coll_image N y _ _ (cat_injOn hP)

/-- **The map `y_w = T^K(r_w)`, characterised.**  `IsYmap J K y C`: for every `w ∈ C`,
`0 ≤ y_w < 3^J` and `2^K·y_w ≡ c_w (mod 3^J)`.  For words of length `K` with `J` odd letters this
determines `y_w` (`IsYmap_unique`), and `y_w = T^K(r_w)` satisfies it (td-avg Prop 1,
critic-357 item 1). -/
def IsYmap (J K : ℕ) (y : List Bool → ℤ) (C : Finset (List Bool)) : Prop :=
  ∀ w ∈ C, 0 ≤ y w ∧ y w < 3 ^ J ∧ (3 : ℤ) ^ J ∣ 2 ^ K * y w - cw w

theorem IsYmap_unique {J K : ℕ} {y y' : List Bool → ℤ} {C : Finset (List Bool)}
    (hy : IsYmap J K y C) (hy' : IsYmap J K y' C) : ∀ w ∈ C, y w = y' w := by
  intro w hw
  obtain ⟨h0, h1, h2⟩ := hy w hw
  obtain ⟨h0', h1', h2'⟩ := hy' w hw
  have hd : (3 : ℤ) ^ J ∣ 2 ^ K * (y w - y' w) := by
    have := dvd_sub h2 h2'
    convert this using 1; ring
  have hd' := (isCoprime_three_two J K).dvd_of_dvd_mul_left hd
  have := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- `IsYmap` is satisfiable on every set of words (so the hypotheses below are not vacuous):
take `y_w := (2^{−K}·c_w) mod 3^J`. -/
theorem IsYmap_exists (J K : ℕ) (C : Finset (List Bool)) : ∃ y, IsYmap J K y C := by
  obtain ⟨u, v, huv⟩ := (isCoprime_three_two J K).symm
  refine ⟨fun w => (u * cw w) % 3 ^ J, fun w _ => ⟨Int.emod_nonneg _ (by positivity),
    Int.emod_lt_of_pos _ (by positivity), ?_⟩⟩
  refine ⟨-(v * cw w) - 2 ^ K * ((u * cw w) / 3 ^ J), ?_⟩
  show (2 : ℤ) ^ K * ((u * cw w) % 3 ^ J) - cw w = _
  rw [Int.emod_def]
  linear_combination (cw w) * huv

/-- **u versus y** (td-avg §0: `y_w ≡ −3^J u_w mod 2^n`).  If `2^n ∣ 3^J·u_w + y_w` on `C`, then
the `n`-bit windows `u_w` and the residues `y_w mod 2^n` have the same collisions. -/
theorem Coll_u_eq_Coll_y {J n : ℕ} {u y : List Bool → ℤ} {C : Finset (List Bool)}
    (hu : ∀ w ∈ C, (2 : ℤ) ^ n ∣ 3 ^ J * u w + y w) :
    Coll (2 ^ n) u C = Coll (2 ^ n) y C := by
  unfold Coll Xc
  congr 1
  refine filter_congr (fun q hq => ?_)
  rw [mem_product] at hq
  have h := dvd_sub (hu q.2 hq.2) (hu q.1 hq.1)
  have hc : IsCoprime ((2 : ℤ) ^ n) ((3 : ℤ) ^ J) := (isCoprime_three_two J n).symm
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor
  · intro hu'
    have : (2 : ℤ) ^ n ∣ (3 ^ J * u q.2 + y q.2 - (3 ^ J * u q.1 + y q.1)) -
        3 ^ J * (u q.2 - u q.1) := dvd_sub h (dvd_mul_of_dvd_right hu' _)
    convert this using 1; ring
  · intro hy'
    have : (2 : ℤ) ^ n ∣ 3 ^ J * (u q.2 - u q.1) := by
      have := dvd_sub h hy'
      convert this using 1; ring
    exact hc.dvd_of_dvd_mul_left this


/-- **Long windows** (td-avg Prop 1): if `3^J ≤ 2^n` then `Coll_n(C) = Coll3_J(C)`. -/
theorem coll_long_window {J K n : ℕ} {y : List Bool → ℤ} {C : Finset (List Bool)}
    (hy : IsYmap J K y C) (hn : (3 : ℤ) ^ J ≤ 2 ^ n) :
    Coll ((2 : ℤ) ^ n) y C = Coll ((3 : ℤ) ^ J) cw C := by
  unfold Coll Xc
  congr 1
  refine filter_congr (fun q hq => ?_)
  rw [mem_product] at hq
  obtain ⟨a0, a1, a2⟩ := hy q.1 hq.1
  obtain ⟨b0, b1, b2⟩ := hy q.2 hq.2
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor
  · intro h
    have he : y q.2 - y q.1 = 0 :=
      Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> linarith)
    have := dvd_sub a2 b2
    have e : (2 : ℤ) ^ K * y q.1 - cw q.1 - (2 ^ K * y q.2 - cw q.2) = cw q.2 - cw q.1 := by
      have : y q.2 = y q.1 := by linarith
      rw [this]; ring
    rwa [e] at this
  · intro h
    have h1 : (3 : ℤ) ^ J ∣ 2 ^ K * (y q.2 - y q.1) := by
      have := dvd_add (dvd_sub b2 a2) h
      convert this using 1; ring
    have h2 := (isCoprime_three_two J K).dvd_of_dvd_mul_left h1
    have he : y q.2 - y q.1 = 0 :=
      Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> linarith)
    rw [he]; exact dvd_zero _

/-! ## Part 2. Lemma 3: sub-multiplicativity of `Coll3` -/

/-- `Coll3` with modulus `3^k`: `#{(p,p') ∈ P² : c_p ≡ c_{p'} (mod 3^k)}`. -/
abbrev Coll3 (k : ℕ) (P : Finset (List Bool)) : ℕ := Coll ((3 : ℤ) ^ k) cw P

/-- **Lemma 3, two blocks, on pairs.**  `P₁` of one length `a₁`, `P₂` with `k₂` odd letters each:
`#{c_{p₁p₂} ≡ c_{p₁'p₂'} mod 3^{k₁+k₂}} ≤ Coll3_{k₁}(P₁)·Coll3_{k₂}(P₂)`. -/
theorem coll3_pairs_le {P₁ P₂ : Finset (List Bool)} {a₁ k₁ k₂ : ℕ}
    (hP₁ : ∀ p ∈ P₁, p.length = a₁) (hP₂ : ∀ p ∈ P₂, p.count true = k₂) :
    Coll ((3 : ℤ) ^ (k₁ + k₂)) (fun q => cw (q.1 ++ q.2)) (P₁ ×ˢ P₂) ≤ Coll3 k₁ P₁ * Coll3 k₂ P₂ := by
  classical
  have hcat : ∀ q ∈ P₁ ×ˢ P₂, cw (q.1 ++ q.2) = 3 ^ k₂ * cw q.1 + 2 ^ a₁ * cw q.2 := by
    intro q hq; rw [mem_product] at hq; exact cw_concat (hP₁ _ hq.1) (hP₂ _ hq.2)
  unfold Coll3  -- the basic divisibility for a colliding pair of pairs
  have hdiff : ∀ q ∈ (P₁ ×ˢ P₂) ×ˢ (P₁ ×ˢ P₂),
      cw (q.1.1 ++ q.1.2) ≡ cw (q.2.1 ++ q.2.2) [ZMOD 3 ^ (k₁ + k₂)] →
      (3 : ℤ) ^ (k₁ + k₂) ∣ 3 ^ k₂ * (cw q.2.1 - cw q.1.1) + 2 ^ a₁ * (cw q.2.2 - cw q.1.2) := by
    intro q hq hc
    rw [mem_product] at hq
    have := Int.ModEq.dvd hc
    rw [hcat _ hq.1, hcat _ hq.2] at this
    convert this using 1; ring
  unfold Coll Xc
  set Q := ((P₁ ×ˢ P₂) ×ˢ (P₁ ×ˢ P₂)).filter
    (fun q => cw (q.1.1 ++ q.1.2) ≡ cw (q.2.1 ++ q.2.2) [ZMOD 3 ^ (k₁ + k₂)])
  set T₂ := (P₂ ×ˢ P₂).filter (fun q => cw q.1 ≡ cw q.2 [ZMOD 3 ^ k₂])
  have hmaps : ∀ q ∈ Q, (q.1.2, q.2.2) ∈ T₂ := by
    intro q hq
    rw [mem_filter] at hq
    have hm := hq.1
    rw [mem_product, mem_product, mem_product] at hm
    rw [mem_filter, mem_product]
    refine ⟨⟨hm.1.2, hm.2.2⟩, ?_⟩
    have h1 := hdiff q hq.1 hq.2
    have h2 : (3 : ℤ) ^ k₂ ∣ 2 ^ a₁ * (cw q.2.2 - cw q.1.2) := by
      have h3 : (3 : ℤ) ^ k₂ ∣ 3 ^ (k₁ + k₂) := pow_dvd_pow 3 (by omega)
      have := dvd_sub (h3.trans h1) (dvd_mul_right ((3 : ℤ) ^ k₂) (cw q.2.1 - cw q.1.1))
      simpa using this
    exact Int.modEq_iff_dvd.mpr ((isCoprime_three_two k₂ a₁).dvd_of_dvd_mul_left h2)
  have hfib : ∀ b ∈ T₂, (Q.filter (fun q => (q.1.2, q.2.2) = b)).card ≤
      ((P₁ ×ˢ P₁).filter (fun q => cw q.1 ≡ cw q.2 [ZMOD 3 ^ k₁])).card := by
    intro b _
    set F := Q.filter (fun q => (q.1.2, q.2.2) = b)
    rcases F.eq_empty_or_nonempty with hF | ⟨q₀, hq₀⟩
    · rw [hF]; simp
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = cw q₀.1.1 - cw q₀.2.1 := ⟨_, rfl⟩
    have hq₀' := mem_filter.mp hq₀
    have hq₀Q := mem_filter.mp hq₀'.1
    calc F.card ≤ ((P₁ ×ˢ P₁).filter (fun r => cw r.1 ≡ cw r.2 + δ [ZMOD 3 ^ k₁])).card := by
          refine card_le_card_of_injOn (fun q => (q.1.1, q.2.1)) ?_ ?_
          · intro q hq
            have hq' := mem_filter.mp hq
            have hqQ := mem_filter.mp hq'.1
            have hm := hqQ.1
            rw [mem_product, mem_product, mem_product] at hm
            rw [mem_coe, mem_filter, mem_product]
            refine ⟨⟨hm.1.1, hm.2.1⟩, ?_⟩
            have h1 := hdiff q hqQ.1 hqQ.2
            have h0 := hdiff q₀ hq₀Q.1 hq₀Q.2
            have hb : (q.1.2, q.2.2) = (q₀.1.2, q₀.2.2) := hq'.2.trans hq₀'.2.symm
            simp only [Prod.mk.injEq] at hb
            rw [hb.1, hb.2] at h1
            have h4 : (3 : ℤ) ^ k₁ * 3 ^ k₂ ∣ (cw q.2.1 + δ - cw q.1.1) * 3 ^ k₂ := by
              rw [← pow_add]
              have := dvd_sub h1 h0
              convert this using 1; rw [hδ]; ring
            exact Int.modEq_iff_dvd.mpr
              ((mul_dvd_mul_iff_right (by positivity : (3 : ℤ) ^ k₂ ≠ 0)).mp h4)
          · intro q hq q' hq' he
            have hb := (mem_filter.mp hq).2
            have hb' := (mem_filter.mp hq').2
            simp only [Prod.mk.injEq] at he
            have hb'' := hb.trans hb'.symm
            simp only [Prod.mk.injEq] at hb''
            ext <;> simp [he.1, he.2, hb''.1, hb''.2]
      _ ≤ _ := by
          have := Xc_shift_le ((3 : ℤ) ^ k₁) cw δ P₁
          unfold Coll Xc at this
          exact this
  exact card_le_mul_card_image_of_maps_to hmaps _ hfib

/-- **Lemma 3, two blocks.**  `Coll3_{k₁+k₂}(P₁ × P₂) ≤ Coll3_{k₁}(P₁)·Coll3_{k₂}(P₂)` for
`P₁` of one length and `P₂` with `k₂` odd letters per word. -/
theorem coll3_cat_le {P₁ P₂ : Finset (List Bool)} {a₁ k₁ k₂ : ℕ}
    (hP₁ : ∀ p ∈ P₁, p.length = a₁) (hP₂ : ∀ p ∈ P₂, p.count true = k₂) :
    Coll3 (k₁ + k₂) (cat P₁ P₂) ≤ Coll3 k₁ P₁ * Coll3 k₂ P₂ := by
  rw [Coll3, Coll_cat hP₁]
  exact coll3_pairs_le hP₁ hP₂

/-- Iterated concatenation of a list of blocks. -/
def blockProd : List (Finset (List Bool)) → Finset (List Bool)
  | [] => {[]}
  | P :: Ps => cat P (blockProd Ps)

lemma blockProd_count (Bs : List (Finset (List Bool) × ℕ × ℕ))
    (hB : ∀ b ∈ Bs, ∀ p ∈ b.1, p.length = b.2.1 ∧ p.count true = b.2.2) :
    ∀ w ∈ blockProd (Bs.map Prod.fst), w.count true = (Bs.map (fun b => b.2.2)).sum := by
  induction Bs with
  | nil => intro w hw; simp [blockProd] at hw; simp [hw]
  | cons b Bs ih =>
    intro w hw
    simp only [List.map_cons, blockProd, cat, mem_image, mem_product] at hw
    obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩ := hw
    have h1 := (hB b (by simp) p hp).2
    have h2 := ih (fun b' hb' => hB b' (by simp [hb'])) s hs
    simp only [List.count_append, h1, h2, List.map_cons, List.sum_cons]

/-- **Lemma 3** (td-avg §2): for blocks `P_i` (all words of `P_i` of length `ℓ_i` with `k_i` odd
letters), `Coll3_{Σk_i}(P_1 × ⋯ × P_B) ≤ Π_i Coll3_{k_i}(P_i)`. -/
theorem coll3_blockProd_le (Bs : List (Finset (List Bool) × ℕ × ℕ))
    (hB : ∀ b ∈ Bs, ∀ p ∈ b.1, p.length = b.2.1 ∧ p.count true = b.2.2) :
    Coll3 (Bs.map (fun b => b.2.2)).sum (blockProd (Bs.map Prod.fst)) ≤
      (Bs.map (fun b => Coll3 b.2.2 b.1)).prod := by
  induction Bs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.prod_nil, blockProd]
    have := Coll_le_sq_card ((3 : ℤ) ^ 0) cw ({[]} : Finset (List Bool))
    simpa [Coll3] using this
  | cons b Bs ih =>
    have hB' : ∀ b' ∈ Bs, ∀ p ∈ b'.1, p.length = b'.2.1 ∧ p.count true = b'.2.2 :=
      fun b' hb' => hB b' (by simp [hb'])
    simp only [List.map_cons, List.sum_cons, List.prod_cons, blockProd]
    calc Coll3 (b.2.2 + (Bs.map (fun b => b.2.2)).sum) (cat b.1 (blockProd (Bs.map Prod.fst)))
        ≤ Coll3 b.2.2 b.1 * Coll3 (Bs.map (fun b => b.2.2)).sum (blockProd (Bs.map Prod.fst)) :=
          coll3_cat_le (fun p hp => (hB b (by simp) p hp).1) (blockProd_count Bs hB')
      _ ≤ _ := Nat.mul_le_mul_left _ (ih hB')


/-! ## Part 3. Lemma 2: product classes -/

section Lemma2

variable {P S : Finset (List Bool)} {a j m K : ℕ} {y : List Bool → ℤ}

/-- The basic congruence: for `w = ps`, `w' = p's'`,
`2^K(y_w − y_{w'}) ≡ 3^j(c_p − c_{p'}) + 2^a(c_s − c_{s'}) (mod 3^{m+j})`. -/
lemma key_dvd (hP : ∀ p ∈ P, p.length = a) (hS : ∀ s ∈ S, s.count true = j)
    (hy : IsYmap (m + j) K y (cat P S)) {p p' s s' : List Bool} (hp : p ∈ P) (hp' : p' ∈ P)
    (hs : s ∈ S) (hs' : s' ∈ S) :
    (3 : ℤ) ^ (m + j) ∣ 2 ^ K * (y (p ++ s) - y (p' ++ s')) -
      (3 ^ j * (cw p - cw p') + 2 ^ a * (cw s - cw s')) := by
  have h1 := (hy (p ++ s) (mem_image.mpr ⟨(p, s), mk_mem_product hp hs, rfl⟩)).2.2
  have h2 := (hy (p' ++ s') (mem_image.mpr ⟨(p', s'), mk_mem_product hp' hs', rfl⟩)).2.2
  rw [cw_concat (hP p hp) (hS s hs)] at h1
  rw [cw_concat (hP p' hp') (hS s' hs')] at h2
  have := dvd_sub h1 h2
  convert this using 1; ring

lemma y_bounds (hy : IsYmap (m + j) K y (cat P S)) {p s : List Bool} (hp : p ∈ P) (hs : s ∈ S) :
    0 ≤ y (p ++ s) ∧ y (p ++ s) < 3 ^ (m + j) := by
  have h := hy (p ++ s) (mem_image.mpr ⟨(p, s), mk_mem_product hp hs, rfl⟩)
  exact ⟨h.1, h.2.1⟩

/-- **Lemma 2 (td-avg §2, in the exact `y`-form), on pairs.**  `P` of one length `a`, `S` with
`j` odd letters per word, `J = m + j`, `y_w` as in `IsYmap`.  If `2·3^m ≤ D·2^n` then
`#{((p,s),(p',s')) : y_{ps} ≡ y_{p's'} (mod 2^n)} ≤ D·|S|²·Coll3_m(P)`. -/
theorem lemma2_pairs (hP : ∀ p ∈ P, p.length = a) (hS : ∀ s ∈ S, s.count true = j)
    (hy : IsYmap (m + j) K y (cat P S)) (n D : ℕ) (hD : 2 * 3 ^ m ≤ D * 2 ^ n) :
    Coll ((2 : ℤ) ^ n) (fun q => y (q.1 ++ q.2)) (P ×ˢ S) ≤ D * S.card ^ 2 * Coll3 m P := by
  classical
  unfold Coll3 Coll Xc
  set Q := ((P ×ˢ S) ×ˢ (P ×ˢ S)).filter
    (fun q => y (q.1.1 ++ q.1.2) ≡ y (q.2.1 ++ q.2.2) [ZMOD 2 ^ n])
  have hmaps : ∀ q ∈ Q, (q.1.2, q.2.2) ∈ S ×ˢ S := by
    intro q hq
    have hm := (mem_filter.mp hq).1
    rw [mem_product, mem_product, mem_product] at hm
    exact mk_mem_product hm.1.2 hm.2.2
  -- membership data of an element of `Q`
  have hQ : ∀ q ∈ Q, (q.1.1 ∈ P ∧ q.1.2 ∈ S ∧ q.2.1 ∈ P ∧ q.2.2 ∈ S) ∧
      (2 : ℤ) ^ n ∣ y (q.1.1 ++ q.1.2) - y (q.2.1 ++ q.2.2) := by
    intro q hq
    have hq' := mem_filter.mp hq
    have hm := hq'.1
    rw [mem_product, mem_product, mem_product] at hm
    refine ⟨⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩, ?_⟩
    have := (Int.ModEq.dvd hq'.2)
    rw [← dvd_neg]; convert this using 1; ring
  have h3pos : (0 : ℤ) < 3 ^ j := by positivity
  have h2pos : (0 : ℤ) < 2 ^ n := by positivity
  have hDz : (2 : ℤ) * 3 ^ m ≤ D * 2 ^ n := by exact_mod_cast hD
  have hfib : ∀ b ∈ S ×ˢ S, (Q.filter (fun q => (q.1.2, q.2.2) = b)).card ≤
      D * ((P ×ˢ P).filter (fun q => cw q.1 ≡ cw q.2 [ZMOD 3 ^ m])).card := by
    intro b _
    set F := Q.filter (fun q => (q.1.2, q.2.2) = b)
    let G : (List Bool × List Bool) × (List Bool × List Bool) → ℤ :=
      fun q => (y (q.1.1 ++ q.1.2) - y (q.2.1 ++ q.2.2)) / 2 ^ n
    have hGF : ∀ q ∈ F, q ∈ Q ∧ (q.1.2, q.2.2) = b := fun q hq => mem_filter.mp hq
    have hGmul : ∀ q ∈ F, 2 ^ n * G q = y (q.1.1 ++ q.1.2) - y (q.2.1 ++ q.2.2) := by
      intro q hq
      rw [mul_comm]; exact Int.ediv_mul_cancel (hQ q (hGF q hq).1).2
    -- the congruence in terms of `G`
    have hGkey : ∀ q ∈ F, (3 : ℤ) ^ (m + j) ∣ 2 ^ K * (2 ^ n * G q) -
        (3 ^ j * (cw q.1.1 - cw q.2.1) + 2 ^ a * (cw b.1 - cw b.2)) := by
      intro q hq
      obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := hQ q (hGF q hq).1
      have hb := (hGF q hq).2
      rw [hGmul q hq, ← hb]
      exact key_dvd hP hS hy h1 h3 h2 h4
    have step1 : F.card ≤ ((P ×ˢ P).filter (fun q => cw q.1 ≡ cw q.2 [ZMOD 3 ^ m])).card *
        (F.image G).card := by
      refine card_le_mul_card_image F _ (fun t ht => ?_)
      obtain ⟨q₀, hq₀, rfl⟩ := mem_image.mp ht
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = cw q₀.1.1 - cw q₀.2.1 := ⟨_, rfl⟩
      calc (F.filter (fun q => G q = G q₀)).card
          ≤ ((P ×ˢ P).filter (fun r => cw r.1 ≡ cw r.2 + δ [ZMOD 3 ^ m])).card := by
            refine card_le_card_of_injOn (fun q => (q.1.1, q.2.1)) ?_ ?_
            · intro q hq
              rw [mem_coe, mem_filter] at hq
              obtain ⟨⟨h1, _, h3, _⟩, _⟩ := hQ q (hGF q hq.1).1
              rw [mem_coe, mem_filter, mem_product]
              refine ⟨⟨h1, h3⟩, ?_⟩
              have e1 := hGkey q hq.1
              have e0 := hGkey q₀ hq₀
              rw [hq.2] at e1
              have h4 : (3 : ℤ) ^ m * 3 ^ j ∣ (cw q.2.1 + δ - cw q.1.1) * 3 ^ j := by
                rw [← pow_add]
                have := dvd_sub e1 e0
                convert this using 1; rw [hδ]; ring
              exact Int.modEq_iff_dvd.mpr
                ((mul_dvd_mul_iff_right (by positivity : (3 : ℤ) ^ j ≠ 0)).mp h4)
            · intro q hq q' hq' he
              rw [mem_coe, mem_filter] at hq hq'
              have hb := (hGF q hq.1).2.trans (hGF q' hq'.1).2.symm
              simp only [Prod.mk.injEq] at he hb
              ext <;> simp [he.1, he.2, hb.1, hb.2]
        _ ≤ _ := by
            have := Xc_shift_le ((3 : ℤ) ^ m) cw δ P
            unfold Coll Xc at this
            exact this
    have step2 : (F.image G).card ≤ D := by
      refine card_le_of_spread _ (3 ^ j) D h3pos ?_ ?_
      · intro t ht t' ht'
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        obtain ⟨q', hq', rfl⟩ := mem_image.mp ht'
        have e1 := hGkey q hq
        have e2 := hGkey q' hq'
        have h3 : (3 : ℤ) ^ j ∣ 3 ^ (m + j) := pow_dvd_pow 3 (by omega)
        have h5 : (3 : ℤ) ^ j ∣ (G q - G q') * 2 ^ (K + n) := by
          have := dvd_add (dvd_sub (h3.trans e1) (h3.trans e2))
            (dvd_mul_right ((3 : ℤ) ^ j) ((cw q.1.1 - cw q.2.1) - (cw q'.1.1 - cw q'.2.1)))
          convert this using 1; ring
        exact (isCoprime_three_two j (K + n)).dvd_of_dvd_mul_right h5
      · intro t ht t' ht'
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        obtain ⟨q', hq', rfl⟩ := mem_image.mp ht'
        obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := hQ q (hGF q hq).1
        obtain ⟨⟨h1', h2', h3', h4'⟩, _⟩ := hQ q' (hGF q' hq').1
        have b1 := y_bounds hy h1 h2
        have b2 := y_bounds hy h3 h4
        have b3 := y_bounds hy h1' h2'
        have b4 := y_bounds hy h3' h4'
        have g1 := hGmul q hq
        have g2 := hGmul q' hq'
        have hlt : 2 ^ n * (G q - G q') < 2 ^ n * (D * 3 ^ j) := by
          have : (2 : ℤ) ^ n * (D * 3 ^ j) = D * 2 ^ n * 3 ^ j := by ring
          rw [this]
          have h3mj : (3 : ℤ) ^ (m + j) = 3 ^ m * 3 ^ j := pow_add 3 m j
          rw [h3mj] at b1 b2 b3 b4
          have : 2 * 3 ^ m * 3 ^ j ≤ D * 2 ^ n * (3 : ℤ) ^ j :=
            mul_le_mul_of_nonneg_right hDz h3pos.le
          nlinarith
        exact lt_of_mul_lt_mul_left hlt h2pos.le
    calc F.card ≤ _ * (F.image G).card := step1
      _ ≤ _ * D := Nat.mul_le_mul_left _ step2
      _ = _ := mul_comm _ _
  have := card_le_mul_card_image_of_maps_to hmaps _ hfib
  rw [card_product] at this
  calc Q.card ≤ _ := this
    _ = _ := by ring

/-- **Lemma 2** (td-avg §2, critic-357 item 2), on the concatenation set `P × S`.
Hypotheses: all `p ∈ P` have length `a`; all `s ∈ S` have `j` odd letters; `y` is the map
`w ↦ T^K(r_w)` characterised by `IsYmap (m+j) K` on `P × S`; `2·3^m ≤ D·2^n`.  Then
`Coll_n(P × S) := #{(w,w') : y_w ≡ y_{w'} (mod 2^n)} ≤ D·|S|²·Coll3_m(P)`.
This is the form `⌈2·3^m/2^n⌉`, which implies td-avg's `⌈4·3^m/2^n⌉`; with `D = 1` it needs
only `2·3^m ≤ 2^n`, i.e. `m ≤ ⌊(n−1)/θ⌋`. -/
theorem lemma2 (hP : ∀ p ∈ P, p.length = a) (hS : ∀ s ∈ S, s.count true = j)
    (hy : IsYmap (m + j) K y (cat P S)) (n D : ℕ) (hD : 2 * 3 ^ m ≤ D * 2 ^ n) :
    Coll ((2 : ℤ) ^ n) y (cat P S) ≤ D * S.card ^ 2 * Coll3 m P := by
  rw [Coll_cat hP]
  exact lemma2_pairs hP hS hy n D hD

/-- Lemma 2 with td-avg's constant: `4·3^m ≤ D·2^n` (e.g. `D = ⌈4·3^m/2^n⌉`, or `D = 1` when
`m ≤ ⌊(n−2)/θ⌋`). -/
theorem lemma2_tdavg (hP : ∀ p ∈ P, p.length = a) (hS : ∀ s ∈ S, s.count true = j)
    (hy : IsYmap (m + j) K y (cat P S)) (n D : ℕ) (hD : 4 * 3 ^ m ≤ D * 2 ^ n) :
    Coll ((2 : ℤ) ^ n) y (cat P S) ≤ D * S.card ^ 2 * Coll3 m P :=
  lemma2 hP hS hy n D (by have : 0 < 3 ^ m := by positivity
                          omega)

end Lemma2


/-! ## Part 4. Theorem 1: Minkowski assembly over prefix classes -/

/-- **Minkowski for collision counts.**  If `C = ⊔_{i∈I} C_i` (pairwise disjoint), then
`Coll(C) ≤ (Σ_i Coll(C_i)^{1/2})²`, for any modulus `N` and any `y`. -/
theorem coll_biUnion_le {ι α : Type*} [DecidableEq α] (N : ℤ) (y : α → ℤ) (I : Finset ι)
    (C : ι → Finset α) (hd : (I : Set ι).PairwiseDisjoint C) :
    (Coll N y (I.biUnion C) : ℝ) ≤ (∑ i ∈ I, Real.sqrt (Coll N y (C i))) ^ 2 := by
  have hsplit : Coll N y (I.biUnion C) = ∑ i ∈ I, ∑ i' ∈ I, Xc N y y (C i) (C i') := by
    unfold Coll
    rw [Xc_eq_double, sum_biUnion hd]
    refine sum_congr rfl (fun i _ => ?_)
    simp_rw [Xc_eq_double]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [sum_biUnion hd]
  have hX : ∀ i i', (Xc N y y (C i) (C i') : ℝ) ≤
      Real.sqrt (Coll N y (C i)) * Real.sqrt (Coll N y (C i')) := by
    intro i i'
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Xc_sq_le N y y (C i) (C i')
  rw [hsplit, sq, sum_mul_sum]
  push_cast
  exact sum_le_sum (fun i _ => sum_le_sum (fun i' _ => hX i i'))

/-- **Theorem 1** (td-avg §2).  Let `C = ⊔_{i∈I} P_i × S_i` (pairwise disjoint), where all words
of `P_i` have length `a_i`, all words of `S_i` have `j_i` odd letters, `m_i + j_i = J`, and
`2·3^{m_i} ≤ 2^n` (i.e. `m_i ≤ ⌊(n−1)/θ⌋`; td-avg's `m_i ≤ ⌊(n−2)/θ⌋` suffices).  Let `y` be the
map `w ↦ T^K(r_w)` (`IsYmap J K y C`).  Then
`Coll_n(C) ≤ (Σ_i |S_i|·Coll3_{m_i}(P_i)^{1/2})²`. -/
theorem theorem1 {ι : Type*} (I : Finset ι) (P S : ι → Finset (List Bool)) (a j m : ι → ℕ)
    (J K n : ℕ) (y : List Bool → ℤ)
    (hP : ∀ i ∈ I, ∀ p ∈ P i, p.length = a i) (hS : ∀ i ∈ I, ∀ s ∈ S i, s.count true = j i)
    (hJ : ∀ i ∈ I, m i + j i = J) (hm : ∀ i ∈ I, 2 * 3 ^ m i ≤ 2 ^ n)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => cat (P i) (S i)))
    (hy : IsYmap J K y (I.biUnion (fun i => cat (P i) (S i)))) :
    (Coll ((2 : ℤ) ^ n) y (I.biUnion (fun i => cat (P i) (S i))) : ℝ) ≤
      (∑ i ∈ I, ((S i).card : ℝ) * Real.sqrt (Coll3 (m i) (P i))) ^ 2 := by
  refine (coll_biUnion_le _ y I _ hd).trans ?_
  have hterm : ∀ i ∈ I, Real.sqrt (Coll ((2 : ℤ) ^ n) y (cat (P i) (S i))) ≤
      ((S i).card : ℝ) * Real.sqrt (Coll3 (m i) (P i)) := by
    intro i hi
    have hyi : IsYmap (m i + j i) K y (cat (P i) (S i)) := by
      rw [hJ i hi]
      exact fun w hw => hy w (mem_biUnion.mpr ⟨i, hi, hw⟩)
    have h := lemma2 (hP i hi) (hS i hi) hyi n 1 (by simpa using hm i hi)
    rw [one_mul] at h
    have h' : (Coll ((2 : ℤ) ^ n) y (cat (P i) (S i)) : ℝ) ≤
        ((S i).card : ℝ) ^ 2 * (Coll3 (m i) (P i) : ℝ) := by exact_mod_cast h
    calc Real.sqrt (Coll ((2 : ℤ) ^ n) y (cat (P i) (S i)))
        ≤ Real.sqrt (((S i).card : ℝ) ^ 2 * (Coll3 (m i) (P i) : ℝ)) := Real.sqrt_le_sqrt h'
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h0 : 0 ≤ ∑ i ∈ I, Real.sqrt (Coll ((2 : ℤ) ^ n) y (cat (P i) (S i))) :=
    sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  exact pow_le_pow_left₀ h0 (sum_le_sum hterm) 2

/-! ## Part 5. The L∞ analogue: largest fibres -/

/-- `MaxFib k P M`: every residue class mod `3^k` contains at most `M` of the `c_p`, `p ∈ P`. -/
def MaxFib (k : ℕ) (P : Finset (List Bool)) (M : ℕ) : Prop :=
  ∀ ρ : ℤ, (P.filter (fun p => cw p ≡ ρ [ZMOD 3 ^ k])).card ≤ M

lemma card_filter_cat_le (P S : Finset (List Bool)) (r : List Bool → Prop) [DecidablePred r] :
    ((cat P S).filter r).card ≤ ((P ×ˢ S).filter (fun q => r (q.1 ++ q.2))).card := by
  unfold cat
  rw [filter_image]
  exact card_image_le

/-- **L∞ Lemma 3** (critic-357 §4(b)): largest fibres are sub-multiplicative over blocks:
`MaxFib k₁ P₁ M₁`, `MaxFib k₂ P₂ M₂` ⇒ `MaxFib (k₁+k₂) (P₁ × P₂) (M₁·M₂)`. -/
theorem maxFib_cat {P₁ P₂ : Finset (List Bool)} {a₁ k₁ k₂ M₁ M₂ : ℕ}
    (hP₁ : ∀ p ∈ P₁, p.length = a₁) (hP₂ : ∀ p ∈ P₂, p.count true = k₂)
    (h₁ : MaxFib k₁ P₁ M₁) (h₂ : MaxFib k₂ P₂ M₂) : MaxFib (k₁ + k₂) (cat P₁ P₂) (M₁ * M₂) := by
  classical
  intro ρ
  refine (card_filter_cat_le _ _ _).trans ?_
  set F := (P₁ ×ˢ P₂).filter (fun q => cw (q.1 ++ q.2) ≡ ρ [ZMOD 3 ^ (k₁ + k₂)])
  have hF : ∀ q ∈ F, q.1 ∈ P₁ ∧ q.2 ∈ P₂ ∧
      (3 : ℤ) ^ (k₁ + k₂) ∣ ρ - (3 ^ k₂ * cw q.1 + 2 ^ a₁ * cw q.2) := by
    intro q hq
    have hq' := mem_filter.mp hq
    have hm := mem_product.mp hq'.1
    refine ⟨hm.1, hm.2, ?_⟩
    rw [← cw_concat (hP₁ _ hm.1) (hP₂ _ hm.2)]
    exact Int.ModEq.dvd hq'.2
  rcases F.eq_empty_or_nonempty with hE | ⟨q₀, hq₀⟩
  · rw [hE]; simp
  have hpow : (3 : ℤ) ^ (k₁ + k₂) = 3 ^ k₁ * 3 ^ k₂ := pow_add 3 k₁ k₂
  have step1 : F.card ≤ M₁ * (F.image Prod.snd).card := by
    refine card_le_mul_card_image F M₁ (fun p₂ hp₂ => ?_)
    obtain ⟨q₁, hq₁, rfl⟩ := mem_image.mp hp₂
    calc (F.filter (fun q => q.2 = q₁.2)).card
        ≤ (P₁.filter (fun p => cw p ≡ cw q₁.1 [ZMOD 3 ^ k₁])).card := by
          refine card_le_card_of_injOn Prod.fst ?_ ?_
          · intro q hq
            rw [mem_coe, mem_filter] at hq
            obtain ⟨h1, _, e1⟩ := hF q hq.1
            obtain ⟨_, _, e0⟩ := hF q₁ hq₁
            rw [hq.2] at e1
            rw [mem_coe, mem_filter]
            refine ⟨h1, ?_⟩
            have h4 : (3 : ℤ) ^ k₁ * 3 ^ k₂ ∣ (cw q₁.1 - cw q.1) * 3 ^ k₂ := by
              rw [← hpow]
              have := dvd_sub e1 e0
              convert this using 1; ring
            exact Int.modEq_iff_dvd.mpr
              ((mul_dvd_mul_iff_right (by positivity : (3 : ℤ) ^ k₂ ≠ 0)).mp h4)
          · intro q hq q' hq' he
            rw [mem_coe, mem_filter] at hq hq'
            exact Prod.ext he (hq.2.trans hq'.2.symm)
      _ ≤ M₁ := h₁ _
  have step2 : (F.image Prod.snd).card ≤ M₂ := by
    refine le_trans (card_le_card ?_) (h₂ (cw q₀.2))
    intro p₂ hp₂
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp₂
    obtain ⟨_, h2, e1⟩ := hF q hq
    obtain ⟨_, _, e0⟩ := hF q₀ hq₀
    rw [mem_filter]
    refine ⟨h2, Int.modEq_iff_dvd.mpr ?_⟩
    have h3 : (3 : ℤ) ^ k₂ ∣ 3 ^ (k₁ + k₂) := pow_dvd_pow 3 (by omega)
    have h5 : (3 : ℤ) ^ k₂ ∣ 2 ^ a₁ * (cw q₀.2 - cw q.2) := by
      have := dvd_sub (dvd_sub (h3.trans e1) (h3.trans e0))
        (dvd_mul_right ((3 : ℤ) ^ k₂) (cw q₀.1 - cw q.1))
      convert this using 1; ring
    exact (isCoprime_three_two k₂ a₁).dvd_of_dvd_mul_left h5
  calc F.card ≤ M₁ * (F.image Prod.snd).card := step1
    _ ≤ M₁ * M₂ := Nat.mul_le_mul_left _ step2

/-- **L∞ Lemma 2.**  `P` of one length `a`, `S` with `j` odd letters per word, `y` as in
`IsYmap (m+j) K` on `P × S`, `MaxFib m P M` and `3^m ≤ D·2^n`.  Then every residue class mod
`2^n` contains at most `D·|S|·M` of the `y_w`, `w ∈ P × S`.  (With `D = 1`: `m ≤ ⌊n/θ⌋`.) -/
theorem lemma2_maxFib {P S : Finset (List Bool)} {a j m K : ℕ} {y : List Bool → ℤ}
    (hP : ∀ p ∈ P, p.length = a) (hS : ∀ s ∈ S, s.count true = j)
    (hy : IsYmap (m + j) K y (cat P S)) {M : ℕ} (hM : MaxFib m P M) (n D : ℕ)
    (hD : 3 ^ m ≤ D * 2 ^ n) (ρ : ℤ) :
    ((cat P S).filter (fun w => y w ≡ ρ [ZMOD 2 ^ n])).card ≤ D * S.card * M := by
  classical
  refine (card_filter_cat_le _ _ _).trans ?_
  set F := (P ×ˢ S).filter (fun q => y (q.1 ++ q.2) ≡ ρ [ZMOD 2 ^ n])
  have hF : ∀ q ∈ F, q.1 ∈ P ∧ q.2 ∈ S ∧ y (q.1 ++ q.2) ≡ ρ [ZMOD 2 ^ n] := by
    intro q hq
    have hq' := mem_filter.mp hq
    have hm := mem_product.mp hq'.1
    exact ⟨hm.1, hm.2, hq'.2⟩
  have hmaps : ∀ q ∈ F, q.2 ∈ S := fun q hq => (hF q hq).2.1
  have hpow : (3 : ℤ) ^ (m + j) = 3 ^ m * 3 ^ j := pow_add 3 m j
  have hfib : ∀ s ∈ S, (F.filter (fun q => q.2 = s)).card ≤ D * M := by
    intro s _
    set Fs := F.filter (fun q => q.2 = s)
    have hFs : ∀ q ∈ Fs, (q.1 ∈ P ∧ q.2 ∈ S ∧ y (q.1 ++ q.2) ≡ ρ [ZMOD 2 ^ n]) ∧ q.2 = s :=
      fun q hq => ⟨hF q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
    let G : List Bool × List Bool → ℤ := fun q => y (q.1 ++ q.2)
    have hkey : ∀ q ∈ Fs, ∀ q' ∈ Fs,
        (3 : ℤ) ^ (m + j) ∣ 2 ^ K * (G q - G q') - 3 ^ j * (cw q.1 - cw q'.1) := by
      intro q hq q' hq'
      obtain ⟨⟨h1, h2, _⟩, e⟩ := hFs q hq
      obtain ⟨⟨h1', h2', _⟩, e'⟩ := hFs q' hq'
      have := key_dvd hP hS hy h1 h1' h2 h2'
      rw [e, e'] at this
      simp only [G, e, e']
      simpa using this
    have step1 : Fs.card ≤ M * (Fs.image G).card := by
      refine card_le_mul_card_image Fs M (fun v hv => ?_)
      obtain ⟨q₀, hq₀, rfl⟩ := mem_image.mp hv
      calc (Fs.filter (fun q => G q = G q₀)).card
          ≤ (P.filter (fun p => cw p ≡ cw q₀.1 [ZMOD 3 ^ m])).card := by
            refine card_le_card_of_injOn Prod.fst ?_ ?_
            · intro q hq
              rw [mem_coe, mem_filter] at hq
              rw [mem_coe, mem_filter]
              refine ⟨(hFs q hq.1).1.1, ?_⟩
              have e := hkey q₀ hq₀ q hq.1
              rw [hq.2, sub_self, mul_zero, zero_sub, dvd_neg, hpow] at e
              rw [mul_comm ((3 : ℤ) ^ j)] at e
              exact Int.modEq_iff_dvd.mpr
                ((mul_dvd_mul_iff_right (by positivity : (3 : ℤ) ^ j ≠ 0)).mp e)
            · intro q hq q' hq' he
              rw [mem_coe, mem_filter] at hq hq'
              exact Prod.ext he ((hFs q hq.1).2.trans (hFs q' hq'.1).2.symm)
        _ ≤ M := hM _
    have step2 : (Fs.image G).card ≤ D := by
      refine card_le_of_spread _ (2 ^ n * 3 ^ j) D (by positivity) ?_ ?_
      · intro t ht t' ht'
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        obtain ⟨q', hq', rfl⟩ := mem_image.mp ht'
        have h2 : (2 : ℤ) ^ n ∣ G q - G q' := by
          have := ((hFs q hq).1.2.2.trans (hFs q' hq').1.2.2.symm)
          have := Int.ModEq.dvd this.symm
          simpa [G] using this
        have h3 : (3 : ℤ) ^ j ∣ G q - G q' := by
          have e := hkey q hq q' hq'
          have h3 : (3 : ℤ) ^ j ∣ 3 ^ (m + j) := pow_dvd_pow 3 (by omega)
          have h5 : (3 : ℤ) ^ j ∣ 2 ^ K * (G q - G q') := by
            have := dvd_add (h3.trans e) (dvd_mul_right ((3 : ℤ) ^ j) (cw q.1 - cw q'.1))
            simpa using this
          exact (isCoprime_three_two j K).dvd_of_dvd_mul_left h5
        exact (isCoprime_three_two j n).symm.mul_dvd h2 h3
      · intro t ht t' ht'
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        obtain ⟨q', hq', rfl⟩ := mem_image.mp ht'
        obtain ⟨⟨h1, h2, _⟩, _⟩ := hFs q hq
        obtain ⟨⟨h1', h2', _⟩, _⟩ := hFs q' hq'
        have b1 := y_bounds hy h1 h2
        have b2 := y_bounds hy h1' h2'
        have hDz : ((3 : ℤ) ^ m) * 3 ^ j ≤ D * 2 ^ n * 3 ^ j :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity)
        rw [hpow] at b1 b2
        simp only [G]
        nlinarith
    calc Fs.card ≤ M * (Fs.image G).card := step1
      _ ≤ M * D := Nat.mul_le_mul_left _ step2
      _ = D * M := mul_comm _ _
  have := card_le_mul_card_image_of_maps_to hmaps _ hfib
  calc F.card ≤ D * M * S.card := this
    _ = _ := by ring

end CollatzConjecture.Ledger.BlockTwoCollisions
