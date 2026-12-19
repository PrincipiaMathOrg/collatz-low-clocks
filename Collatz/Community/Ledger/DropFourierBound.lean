import Collatz.Community.Ledger.DropFourierReduction
import Collatz.Community.Ledger.DropEndpointResidue
import Collatz.Ledger.OddMergerObstruction

/-! # §3 of the drop route (uN1/PROOF.md): the bound on `D`

`D = Σ_{i ∈ S⁰} e(ξ q_i / 2^μ)` over `S⁰ = {i : 2^(L-1) ≤ X_i mod 2^L, X_i mod 2^L ≡ 3 (mod 9)}`.

* `norm_D_sub_smoothed_le`: `‖D - Σ_ψ‖ ≤ #edge words`.
* `norm_D_le_edge_add_sum`: with §1.2, `‖D‖ ≤ #edge + Σ_{c<9,z<2^(L+μ)} ‖ĝ(9z-c2^(L+μ))‖·‖F(z)‖`.
* `sOf_injOn` (CRT: `(c,z) ↦` centred `9z - c2^(L+μ)` mod `9·2^(L+μ)` is injective),
  `card_odd_le` (at most `H+1` odd `|s| ≤ H`), `sum_inv_sq_int_le` (`Σ_{|s|>H} 1/s² ≤ 2/H`).
* **`norm_D_le`**: `‖D‖ ≤ edge + (H+1)/18·Mmax + 9·2^(h+2μ-1)/(H-1)·#V`, for a majorant `M`
  of every `k`-filtered exponential sum and `Mmax ≥ M z` on the `z ≡ 9⁻¹ s` with odd `|s| ≤ H`.
* `oddCount_eq_shortcutOddCount`: bridge to the ledger's `shortcutOddCount`.

The `q_i` enter only through the §1.1 congruence `q ≡ -3^k ⌊X/2^L⌋ (mod 2^μ)`
(`DropEndpointResidue.endpoint_eq_neg_pow_mul_top` with `N = μ`).
-/

namespace CollatzConjecture.DropFourierBound

open Complex Finset CollatzConjecture.DropFourierWeight CollatzConjecture.DropFourierExpansion

/-- `e(ξ q / 2^μ)` depends only on `q mod 2^μ`; with §1.1 it is `e(-ξ 3^k t / 2^μ)`. -/
theorem e_endpoint (μ k t q : ℕ) (ξ : ℤ)
    (hq : (q : ZMod (2 ^ μ)) = -((3 : ZMod (2 ^ μ)) ^ k * (t : ZMod (2 ^ μ)))) :
    e (ξ * q / 2 ^ μ) = e (-(ξ * 3 ^ k * t) / 2 ^ μ) := by
  have h1 : ((q + 3 ^ k * t : ℕ) : ZMod (2 ^ μ)) = 0 := by push_cast; rw [hq]; ring
  rw [CharP.cast_eq_zero_iff (ZMod (2 ^ μ)) (2 ^ μ)] at h1
  obtain ⟨j, hj⟩ := h1
  have hr : (ξ * q / 2 ^ μ : ℝ) = -(ξ * 3 ^ k * t) / 2 ^ μ + ((ξ * j : ℤ) : ℝ) := by
    have : (q : ℝ) = 2 ^ μ * j - 3 ^ k * t := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hj
      push_cast at this; linarith
    rw [this]; push_cast; field_simp; ring
  rw [hr, e_add, e_int, mul_one]

theorem weight_eq_one {L h ν : ℕ} (hhL : h < L)
    (h1 : 2 ^ (L - 1) + 2 ^ (L - h) ≤ ν) (h2 : ν ≤ 2 ^ L - 2 ^ (L - h)) : weight L h ν = 1 := by
  have hR : (0 : ℝ) < 2 ^ (L - h) := by positivity
  unfold weight trapNum trap
  have hle : (2 : ℕ) ^ (L - h) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : ((2 : ℤ) ^ (L - 1) + 2 ^ (L - h) ≤ (ν : ℤ)) := by exact_mod_cast h1
  have e2 : ((ν : ℤ) ≤ 2 ^ L - 2 ^ (L - h)) := by
    have : ν + 2 ^ (L - h) ≤ 2 ^ L := by omega
    have : (ν : ℤ) + 2 ^ (L - h) ≤ 2 ^ L := by exact_mod_cast this
    linarith
  have : max 0 (min ((2 : ℤ) ^ (L - h)) (min ((ν : ℤ) - 2 ^ (L - 1)) (2 ^ L - ν))) = 2 ^ (L - h) := by
    have : (0 : ℤ) ≤ 2 ^ (L - h) := by positivity
    omega
  rw [this]; push_cast; field_simp

/-- **§3, edge step.** `‖D - Σ_ψ‖ ≤ #edge`. -/
theorem norm_D_sub_smoothed_le {ι : Type*} (V : Finset ι) (X k q : ι → ℕ) (L μ h : ℕ) (ξ : ℤ)
    (hhL : h < L)
    (hq : ∀ i ∈ V, (q i : ZMod (2 ^ μ)) =
      -((3 : ZMod (2 ^ μ)) ^ k i * ((X i / 2 ^ L : ℕ) : ZMod (2 ^ μ)))) :
    ‖∑ i ∈ V.filter (fun i => 2 ^ (L - 1) ≤ X i % 2 ^ L ∧ X i % 2 ^ L % 9 = 3),
        e (ξ * q i / 2 ^ μ) -
      ∑ i ∈ V, (if X i % 2 ^ L % 9 = 3 then ((weight L h (X i % 2 ^ L) : ℝ) : ℂ) else 0) *
        e (-(ξ * 3 ^ k i * (X i / 2 ^ L : ℕ)) / 2 ^ μ)‖ ≤
      ((V.filter fun i => 2 ^ (L - 1) ≤ X i % 2 ^ L ∧
        (X i % 2 ^ L < 2 ^ (L - 1) + 2 ^ (L - h) ∨ 2 ^ L - 2 ^ (L - h) < X i % 2 ^ L)).card : ℝ) := by
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [e_endpoint μ (k i) (X i / 2 ^ L) (q i) ξ (hq i hi)]
  set n := X i % 2 ^ L
  have hn : n < 2 ^ L := Nat.mod_lt _ (by positivity)
  have hw0 := weight_nonneg L h n
  have hw1 := weight_le_one L h n
  by_cases h9 : n % 9 = 3
  · by_cases hA : 2 ^ (L - 1) ≤ n
    · simp only [hA, h9, and_self, if_true, true_and]
      rw [show ∀ x y : ℂ, x - y * x = (1 - y) * x from fun x y => by ring, norm_mul, norm_e,
        mul_one]
      by_cases hE : n < 2 ^ (L - 1) + 2 ^ (L - h) ∨ 2 ^ L - 2 ^ (L - h) < n
      · rw [if_pos hE]
        rw [show (1 : ℂ) - ((weight L h n : ℝ) : ℂ) = ((1 - weight L h n : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        push_cast; linarith
      · rw [if_neg hE]
        push_neg at hE
        rw [weight_eq_one hhL hE.1 hE.2]
        simp
    · have hw : weight L h n = 0 := weight_eq_zero_of_le (by omega)
      simp [hA, h9, hw]
  · simp only [h9, and_false, if_false, zero_mul, sub_zero, norm_zero]
    split_ifs <;> norm_num

/-- **§3, Fourier step.** `‖D‖ ≤ #edge + Σ_{c,z} ‖ĝ(9z - cP)‖·‖F(z)‖`. -/
theorem norm_D_le_edge_add_sum {ι : Type*} (V : Finset ι) (X k q : ι → ℕ) (L μ h : ℕ) (ξ : ℤ)
    (hhL : h < L) (hX : ∀ i ∈ V, X i < 2 ^ (L + μ))
    (hq : ∀ i ∈ V, (q i : ZMod (2 ^ μ)) =
      -((3 : ZMod (2 ^ μ)) ^ k i * ((X i / 2 ^ L : ℕ) : ZMod (2 ^ μ)))) :
    ‖∑ i ∈ V.filter (fun i => 2 ^ (L - 1) ≤ X i % 2 ^ L ∧ X i % 2 ^ L % 9 = 3),
        e (ξ * q i / 2 ^ μ)‖ ≤
      ((V.filter fun i => 2 ^ (L - 1) ≤ X i % 2 ^ L ∧
        (X i % 2 ^ L < 2 ^ (L - 1) + 2 ^ (L - h) ∨ 2 ^ L - 2 ^ (L - h) < X i % 2 ^ L)).card : ℝ) +
      ∑ c ∈ range 9, ∑ z ∈ range (2 ^ (L + μ)),
        ‖ghat L μ h (9 * z - c * 2 ^ (L + μ))‖ *
          ‖∑ i ∈ V.filter (fun i => (2 ^ μ : ℤ) ∣ z + ξ * 3 ^ k i),
            e ((z * X i : ℝ) / (2 ^ (L + μ) : ℕ))‖ := by
  have h1 := norm_D_sub_smoothed_le V X k q L μ h ξ hhL hq
  have h2 := norm_smoothed_le V (fun ν => ((weight L h ν : ℝ) : ℂ)) L μ ξ X k hX
  simp only [← ghat_eq_ghatOf] at h2
  have := norm_le_norm_sub_add
    (∑ i ∈ V.filter (fun i => 2 ^ (L - 1) ≤ X i % 2 ^ L ∧ X i % 2 ^ L % 9 = 3),
        e (ξ * q i / 2 ^ μ))
    (∑ i ∈ V, (if X i % 2 ^ L % 9 = 3 then ((weight L h (X i % 2 ^ L) : ℝ) : ℂ) else 0) *
        e (-(ξ * 3 ^ k i * (X i / 2 ^ L : ℕ)) / 2 ^ μ))
  linarith

/-- `ĝ` has period `9·2^(L+μ)` in `s` (so it may be evaluated at the centred representative). -/
theorem ghat_add_period (L μ h : ℕ) (s j : ℤ) :
    ghat L μ h (s + 9 * 2 ^ (L + μ) * j) = ghat L μ h s := by
  unfold ghat
  refine congrArg _ (Finset.sum_congr rfl fun ν _ => congrArg _ ?_)
  have : (-(((s + 9 * 2 ^ (L + μ) * j : ℤ) : ℝ) * ν) / (9 * 2 ^ (L + μ)) : ℝ) =
      -((s : ℝ) * ν) / (9 * 2 ^ (L + μ)) + ((-(j * ν) : ℤ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, e_add, e_int, mul_one]

/-! Tail of `Σ 1/s²` (for the `|s| > H` part of §3). -/

theorem sum_Ioc_inv_sq_le (H : ℕ) (hH : 1 ≤ H) (N : ℕ) (hN : H ≤ N) :
    ∑ t ∈ Ioc H N, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 1 / H - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hHN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hH.trans hHN
    have key : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / (N + 1 : ℕ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

theorem sum_inv_sq_le_of_gt (H : ℕ) (hH : 1 ≤ H) (T : Finset ℕ) (hT : ∀ t ∈ T, H < t) :
    ∑ t ∈ T, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 1 / H := by
  have hsub : T ⊆ Ioc H (T.sup id ⊔ H) := by
    intro t ht
    rw [Finset.mem_Ioc]
    exact ⟨hT t ht, le_sup_of_le_left (Finset.le_sup (f := id) ht)⟩
  calc ∑ t ∈ T, (1 : ℝ) / (t : ℝ) ^ 2 ≤ ∑ t ∈ Ioc H (T.sup id ⊔ H), (1 : ℝ) / (t : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 1 / H - 1 / ((T.sup id ⊔ H : ℕ) : ℝ) := sum_Ioc_inv_sq_le H hH _ le_sup_right
    _ ≤ 1 / H := by
      have : (0 : ℝ) ≤ 1 / ((T.sup id ⊔ H : ℕ) : ℝ) := by positivity
      linarith

theorem sum_inv_sq_int_le (H : ℕ) (hH : 1 ≤ H) (S : Finset ℤ) (hS : ∀ s ∈ S, (H : ℤ) < |s|) :
    ∑ s ∈ S, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 / H := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image Int.natAbs)
    (g := Int.natAbs) (fun s hs => Finset.mem_image_of_mem _ hs) (fun s => (1 : ℝ) / (s : ℝ) ^ 2)
  rw [← hfib]
  have hT : ∀ t ∈ S.image Int.natAbs, H < t := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have h1 := hS s hs
    have h2 : ((s.natAbs : ℕ) : ℤ) = |s| := Int.natCast_natAbs s
    omega
  calc ∑ t ∈ S.image Int.natAbs, ∑ s ∈ S.filter (fun s => s.natAbs = t), (1 : ℝ) / (s : ℝ) ^ 2
      ≤ ∑ t ∈ S.image Int.natAbs, 2 * ((1 : ℝ) / (t : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have heq : ∀ s ∈ S.filter (fun s => s.natAbs = t), (1 : ℝ) / (s : ℝ) ^ 2 =
            (1 : ℝ) / (t : ℝ) ^ 2 := by
          intro s hs
          rw [Finset.mem_filter] at hs
          rw [← hs.2, Nat.cast_natAbs, Int.cast_abs, sq_abs]
        rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
        have hcard : (S.filter (fun s => s.natAbs = t)).card ≤ 2 := by
          calc (S.filter (fun s => s.natAbs = t)).card ≤ ({(t : ℤ), -(t : ℤ)} : Finset ℤ).card := by
                apply Finset.card_le_card
                intro s hs
                rw [Finset.mem_filter] at hs
                simp only [Finset.mem_insert, Finset.mem_singleton]
                omega
            _ ≤ 2 := Finset.card_le_two
        have : ((S.filter (fun s => s.natAbs = t)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
        have : (0 : ℝ) ≤ 1 / (t : ℝ) ^ 2 := by positivity
        nlinarith
    _ = 2 * ∑ t ∈ S.image Int.natAbs, (1 : ℝ) / (t : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 2 * (1 / H) := by gcongr; exact sum_inv_sq_le_of_gt H hH _ hT
    _ = 2 / H := by ring

/-! ## Centred representatives and the `(c, z) ↦ s` reindexing -/

/-- Centred representative of `x` mod `Q`: the `s ≡ x` with `-Q < 2s ≤ Q`. -/
def centred (Q x : ℤ) : ℤ := if 2 * (x % Q) ≤ Q then x % Q else x % Q - Q

theorem centred_spec {Q : ℤ} (hQ : 0 < Q) (x : ℤ) :
    (∃ j : ℤ, x = centred Q x + Q * j) ∧ 2 * |centred Q x| ≤ Q := by
  have h1 := Int.emod_add_ediv_mul x Q
  have h2 := Int.emod_nonneg x hQ.ne'
  have h3 := Int.emod_lt_of_pos x hQ
  unfold centred
  split_ifs with h
  · refine ⟨⟨x / Q, by linarith⟩, ?_⟩
    rw [abs_of_nonneg h2]; exact h
  · refine ⟨⟨x / Q + 1, by linarith⟩, ?_⟩
    rw [abs_of_neg (by linarith)]; linarith

/-- The frequency attached to `(c, z)`: the centred representative of `9z - c·2^(L+μ)`
modulo `9·2^(L+μ)`. -/
def sOf (L μ : ℕ) (p : ℕ × ℕ) : ℤ :=
  centred (9 * 2 ^ (L + μ)) (9 * (p.2 : ℤ) - (p.1 : ℤ) * 2 ^ (L + μ))

theorem sOf_spec (L μ : ℕ) (p : ℕ × ℕ) :
    (∃ j : ℤ, 9 * (p.2 : ℤ) - (p.1 : ℤ) * 2 ^ (L + μ) = sOf L μ p + 9 * 2 ^ (L + μ) * j) ∧
      2 * |sOf L μ p| ≤ 9 * 2 ^ (L + μ) :=
  centred_spec (by positivity) _

theorem isCoprime_nine_two_pow (n : ℕ) : IsCoprime (9 : ℤ) (2 ^ n) :=
  IsCoprime.pow_right ⟨1, -4, by norm_num⟩

/-- CRT: `(c, z) ↦ s` is injective on `[0,9) × [0,2^(L+μ))`. -/
theorem sOf_injOn (L μ : ℕ) :
    Set.InjOn (sOf L μ) ((range 9 ×ˢ range (2 ^ (L + μ)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p hp p' hp' he
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hp hp'
  obtain ⟨⟨j, hj⟩, -⟩ := sOf_spec L μ p
  obtain ⟨⟨j', hj'⟩, -⟩ := sOf_spec L μ p'
  set P : ℤ := 2 ^ (L + μ) with hPdef
  have hPpos : (0 : ℤ) < P := by positivity
  have hPz : (p.2 : ℤ) < P := by rw [hPdef]; exact_mod_cast hp.2
  have hPz' : (p'.2 : ℤ) < P := by rw [hPdef]; exact_mod_cast hp'.2
  have hdiff : 9 * ((p.2 : ℤ) - p'.2) - ((p.1 : ℤ) - p'.1) * P = 9 * P * (j - j') := by
    rw [he] at hj; linarith
  -- 9 ∣ (c - c') P, hence 9 ∣ c - c', hence c = c'
  have h9 : (9 : ℤ) ∣ ((p.1 : ℤ) - p'.1) * P :=
    ⟨((p.2 : ℤ) - p'.2) - P * (j - j'), by linarith⟩
  have h9' := (isCoprime_nine_two_pow (L + μ)).dvd_of_dvd_mul_right (by rw [← hPdef]; exact h9)
  have hc : (p.1 : ℤ) - p'.1 = 0 :=
    Int.eq_zero_of_abs_lt_dvd h9' (by rw [abs_lt]; constructor <;> omega)
  have hz9 : 9 * ((p.2 : ℤ) - p'.2) = 9 * (P * (j - j')) := by
    rw [hc, zero_mul, sub_zero] at hdiff; linarith
  have hPd : P ∣ (p.2 : ℤ) - p'.2 := ⟨j - j', by linarith⟩
  have hz : (p.2 : ℤ) - p'.2 = 0 :=
    Int.eq_zero_of_abs_lt_dvd hPd (by rw [abs_lt]; constructor <;> omega)
  exact Prod.ext (by omega) (by omega)

/-- At most `H + 1` odd integers have `|s| ≤ H`. -/
theorem card_odd_le {α : Type*} (T : Finset α) (f : α → ℤ) (hinj : Set.InjOn f T) (H : ℕ)
    (hT : ∀ a ∈ T, |f a| ≤ H ∧ Odd (f a)) : (T.card : ℝ) ≤ H + 1 := by
  have : T.card ≤ (range (H + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun a => ((f a + H) / 2).toNat) ?_ ?_
    · intro a ha
      obtain ⟨h1, h2⟩ := hT a ha
      rw [abs_le] at h1
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro a ha b hb hab
      obtain ⟨h1, ⟨u, hu⟩⟩ := hT a ha
      obtain ⟨h2, ⟨v, hv⟩⟩ := hT b hb
      rw [abs_le] at h1 h2
      simp only at hab
      apply hinj ha hb
      omega
  rw [Finset.card_range] at this
  exact_mod_cast this

/-! ## §3: the bound on `D` -/

/-- **§3 (uN1/PROOF.md), bound on `D`.** With `S⁰ = {i : 2^(L-1) ≤ X_i mod 2^L, X_i mod 2^L ≡ 3 (9)}`,
`‖Σ_{S⁰} e(ξ q_i/2^μ)‖ ≤ edge + (H+1)/18 · Mmax + 9·2^(h+2μ-1)/(H-1) · #V`, where `M` majorises
every `k`-filtered exponential sum at frequency `z` and `Mmax` bounds `M` on the `z` with
`9z ≡ s (mod 2^(L+μ))` for an odd `|s| ≤ H`. -/
theorem norm_D_le {ι : Type*} (V : Finset ι) (X k q : ι → ℕ) (L μ h H : ℕ) (ξ : ℤ)
    (hξ : Odd ξ) (hμ : 1 ≤ μ) (hh : 2 ≤ h) (hhL : h < L) (hH : 2 ≤ H)
    (hX : ∀ i ∈ V, X i < 2 ^ (L + μ))
    (hq : ∀ i ∈ V, (q i : ZMod (2 ^ μ)) = -((3 : ZMod (2 ^ μ)) ^ k i * ((X i / 2 ^ L : ℕ) : ZMod (2 ^ μ))))
    (edge : ℕ)
    (hedge : (V.filter fun i => 2 ^ (L - 1) ≤ X i % 2 ^ L ∧
        (X i % 2 ^ L < 2 ^ (L - 1) + 2 ^ (L - h) ∨ 2 ^ L - 2 ^ (L - h) < X i % 2 ^ L)).card ≤ edge)
    (M : ℕ → ℝ)
    (hM : ∀ z : ℕ, z < 2 ^ (L + μ) → ∀ p : ℕ → Prop, [DecidablePred p] →
      ‖∑ i ∈ V.filter (fun i => p (k i)), e ((z * X i : ℝ) / (2 ^ (L + μ) : ℕ))‖ ≤ M z)
    (Mmax : ℝ)
    (hMmax : ∀ z : ℕ, z < 2 ^ (L + μ) → ∀ s : ℤ, Odd s → |s| ≤ H →
      9 * (z : ℤ) ≡ s [ZMOD 2 ^ (L + μ)] → M z ≤ Mmax) :
    ‖∑ i ∈ V.filter (fun i => 2 ^ (L - 1) ≤ X i % 2 ^ L ∧ X i % 2 ^ L % 9 = 3),
        e (ξ * q i / 2 ^ μ)‖ ≤
      edge + (H + 1) / 18 * Mmax + 9 * 2 ^ (h + 2 * μ - 1) / (H - 1) * V.card := by
  classical
  have hstep := norm_D_le_edge_add_sum V X k q L μ h ξ hhL hX hq
  set P : ℕ := 2 ^ (L + μ) with hPdef
  have hP2 : 2 ≤ P := by
    rw [hPdef]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (L + μ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the exponential sum attached to z
  set F : ℕ → ℝ := fun z => ‖∑ i ∈ V.filter (fun i => (2 ^ μ : ℤ) ∣ z + ξ * 3 ^ k i),
      e ((z * X i : ℝ) / (2 ^ (L + μ) : ℕ))‖ with hF
  have hF0 : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  have hFM : ∀ z, z < P → F z ≤ M z := fun z hz =>
    hM z hz (fun k' => (2 ^ μ : ℤ) ∣ (z : ℤ) + ξ * 3 ^ k')
  have hFV : ∀ z, F z ≤ V.card := by
    intro z
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_filter_le _ _
  have hFeven : ∀ z : ℕ, Even z → F z = 0 := by
    intro z hz
    have hempty : V.filter (fun i => (2 ^ μ : ℤ) ∣ z + ξ * 3 ^ k i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hd
      have h2 : (2 : ℤ) ∣ z + ξ * 3 ^ k i :=
        (dvd_pow_self 2 (by omega : μ ≠ 0)).trans hd
      have hodd : Odd (ξ * 3 ^ k i) := hξ.mul (Odd.pow (by decide))
      have hzev : Even (z : ℤ) := by exact_mod_cast hz
      have : Odd ((z : ℤ) + ξ * 3 ^ k i) := Even.add_odd hzev hodd
      exact (Int.not_even_iff_odd.2 this) (even_iff_two_dvd.2 h2)
    simp only [hF, hempty, Finset.sum_empty, norm_zero]
  -- Mmax ≥ 0 (take s = 1)
  have hPcast : ((2 : ℤ) ^ (L + μ)) = ((P : ℕ) : ℤ) := by rw [hPdef]; push_cast; rfl
  have hMmax0 : 0 ≤ Mmax := by
    obtain ⟨m, hzP, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (Nat.Coprime.pow_right (L + μ) (by norm_num : Nat.Coprime 9 2)) (by omega : 1 < P)
    have hmod : 9 * (m : ℤ) ≡ 1 [ZMOD 2 ^ (L + μ)] := by
      rw [hPcast, ← ZMod.intCast_eq_intCast_iff]
      have h1 : ((9 * m % P : ℕ) : ZMod P) = 1 := by rw [hm]; simp
      rw [ZMod.natCast_mod] at h1
      push_cast
      exact_mod_cast h1
    have := hMmax m hzP 1 odd_one (by simp; omega) hmod
    linarith [hF0 m, hFM m hzP]
  -- reindex the (c, z) sum by the centred frequency
  set pairs : Finset (ℕ × ℕ) := range 9 ×ˢ range P with hpairs
  have hsum : (∑ c ∈ range 9, ∑ z ∈ range P,
      ‖ghat L μ h (9 * z - c * 2 ^ (L + μ))‖ * F z) =
      ∑ p ∈ pairs, ‖ghat L μ h (sOf L μ p)‖ * F p.2 := by
    rw [hpairs, Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => ?_
    obtain ⟨⟨j, hj⟩, -⟩ := sOf_spec L μ (c, z)
    simp only at hj
    rw [hj, ghat_add_period]
  set K : ℝ := 9 * 2 ^ (h + 2 * μ) / 4 * V.card with hK
  have hK0 : 0 ≤ K := by positivity
  -- per-term bound
  have hterm : ∀ p ∈ pairs, ‖ghat L μ h (sOf L μ p)‖ * F p.2 ≤
      (if |sOf L μ p| ≤ H ∧ Odd (sOf L μ p) then Mmax / 18 else 0) +
        (if (H : ℤ) < |sOf L μ p| then K * (1 / (sOf L μ p : ℝ) ^ 2) else 0) := by
    intro p hp
    rw [hpairs, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    obtain ⟨⟨j, hj⟩, hsP⟩ := sOf_spec L μ p
    set s := sOf L μ p
    have hz : p.2 < 2 ^ (L + μ) := hp.2
    by_cases hs : (H : ℤ) < |s|
    · have hnot : ¬(|s| ≤ H ∧ Odd s) := fun h' => by linarith [h'.1]
      rw [if_neg hnot, if_pos hs, zero_add]
      have hs0 : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs; omega
      have hg := norm_ghat_le_sq (μ := μ) hh hhL.le hs0 hsP
      have hsq : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
      calc ‖ghat L μ h s‖ * F p.2 ≤ (9 * 2 ^ (h + 2 * μ) / (4 * (s : ℝ) ^ 2)) * V.card :=
            mul_le_mul hg (hFV _) (hF0 _) (by positivity)
        _ = K * (1 / (s : ℝ) ^ 2) := by rw [hK]; field_simp
    · rw [if_neg hs, add_zero]
      have hsH : |s| ≤ H := not_lt.mp hs
      -- parity: z ≡ s (mod 2)
      have hP2' : (2 : ℤ) ^ (L + μ) = 2 * 2 ^ (L + μ - 1) := by
        rw [← pow_succ']; congr 1; omega
      set P2 : ℤ := 2 ^ (L + μ - 1)
      have hlin : 9 * (p.2 : ℤ) = s + 2 * ((p.1 : ℤ) * P2 + 9 * P2 * j) := by
        rw [hP2'] at hj; linarith
      by_cases ho : Odd s
      · rw [if_pos ⟨hsH, ho⟩]
        have hmodeq : 9 * (p.2 : ℤ) ≡ s [ZMOD 2 ^ (L + μ)] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨-(p.1 : ℤ) - 9 * j, by linarith⟩
        have hMz := hMmax p.2 hz s ho hsH hmodeq
        have hg := norm_ghat_le (μ := μ) (h := h) (by omega : 1 ≤ L) s
        calc ‖ghat L μ h s‖ * F p.2 ≤ (1 / 18) * Mmax :=
              mul_le_mul hg ((hFM _ hz).trans hMz) (hF0 _) (by norm_num)
          _ = Mmax / 18 := by ring
      · rw [if_neg (fun h' => ho h'.2)]
        have hsev : s % 2 = 0 := by
          rcases Int.emod_two_eq_zero_or_one s with h0 | h1
          · exact h0
          · exact absurd (Int.odd_iff.2 h1) ho
        generalize (p.1 : ℤ) * P2 + 9 * P2 * j = w at hlin
        have hzev : Even p.2 := by
          rw [Nat.even_iff]
          have : ((p.2 : ℤ)) % 2 = 0 := by omega
          omega
        rw [hFeven _ hzev, mul_zero]
  have hbound : ∑ p ∈ pairs, ‖ghat L μ h (sOf L μ p)‖ * F p.2 ≤
      (H + 1) / 18 * Mmax + K * ((2 : ℝ) / H) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hinj := sOf_injOn L μ
    have hA : (((pairs.filter fun p => |sOf L μ p| ≤ H ∧ Odd (sOf L μ p)).card : ℕ) : ℝ) ≤ H + 1 :=
      card_odd_le _ (sOf L μ) (hinj.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1))
        H (fun a ha => (Finset.mem_filter.1 ha).2)
    have hB : ∑ p ∈ pairs.filter (fun p => (H : ℤ) < |sOf L μ p|), (1 : ℝ) / (sOf L μ p : ℝ) ^ 2 ≤
        (2 : ℝ) / H := by
      rw [← Finset.sum_image (f := fun s : ℤ => 1 / (s : ℝ) ^ 2)
        (hinj.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1))]
      refine sum_inv_sq_int_le H (by omega) _ ?_
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      exact (Finset.mem_filter.1 hp).2
    have e1 : ((pairs.filter fun p => |sOf L μ p| ≤ H ∧ Odd (sOf L μ p)).card : ℝ) * (Mmax / 18)
        ≤ (H + 1) / 18 * Mmax := by
      have := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ Mmax / 18)
      linarith
    have e2 := mul_le_mul_of_nonneg_left hB hK0
    linarith
  have hfin : K * ((2 : ℝ) / H) ≤ 9 * 2 ^ (h + 2 * μ - 1) / (H - 1) * V.card := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) - 1 := by
      have : (2 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    have hpow : (2 : ℝ) ^ (h + 2 * μ) = 2 * 2 ^ (h + 2 * μ - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hK, hpow]
    have hHpos : (0 : ℝ) < H := by linarith
    have hV : (0 : ℝ) ≤ V.card := by positivity
    have hX : (0 : ℝ) ≤ 2 ^ (h + 2 * μ - 1) := by positivity
    rw [show 9 * (2 * 2 ^ (h + 2 * μ - 1)) / 4 * (V.card : ℝ) * (2 / H) =
      9 * 2 ^ (h + 2 * μ - 1) / H * V.card by field_simp; ring]
    gcongr
    linarith
  have hedge' : (((V.filter fun i => 2 ^ (L - 1) ≤ X i % 2 ^ L ∧
        (X i % 2 ^ L < 2 ^ (L - 1) + 2 ^ (L - h) ∨ 2 ^ L - 2 ^ (L - h) < X i % 2 ^ L)).card : ℕ) : ℝ)
        ≤ edge := by exact_mod_cast hedge
  rw [hsum] at hstep
  linarith

/-! ## Bridge between the two odd-count definitions -/

/-- `DropEndpointResidue.oddCount` agrees with the ledger's `shortcutOddCount`
(OddMergerObstruction), so later files can use either. -/
theorem oddCount_eq_shortcutOddCount (L n : ℕ) :
    DropEndpointResidue.oddCount L n = shortcutOddCount L n := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => rw [DropEndpointResidue.oddCount, shortcutOddCount, ih, Nat.add_comm]

end CollatzConjecture.DropFourierBound
