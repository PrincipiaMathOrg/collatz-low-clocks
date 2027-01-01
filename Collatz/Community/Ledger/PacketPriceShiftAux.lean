import Collatz.Community.Ledger.PacketPriceShiftBasis

/-!
# Estimates for anton's shifted form (4): places, height, counting arithmetic

Mathematics: anton (n-0cc5c6763d, §3), checked by joshuaalsalihi (n-e761b10615).
Lean: lean-184 (plan of lean-183).

* `place_bound`: one coordinate `y·u` (`u` a `{2,3}`-unit) contributes at most `y·|W|_2`
  over `{∞,3}` and the place `2` when its `2`-adic form is `W·u`;
* `hbig_le`: the height of a point of integers times units with `O(L)` data is `e^{O(L)}`;
* `abs_sum_box_le`: exponent bounds on the box;
* `prod_fiber_le`: `∏_κ y_{g κ} ≤ (∏_i y_i)^N` when every fibre has at most `N` points;
* `final_arith`: `Q^{N(R)} z^{N(R-1)} ≤ e^{-εL/2}` from `Qz ≤ e^{-εL}`, `Q ≤ e^{ML}` and
  `N(R) ≤ (1+θ) N(R-1)`, `Mθ ≤ ε/2`.

No sorry, no axiom, no native_decide.
-/

noncomputable section
open Filter Topology Submodule
open scoped BigOperators

namespace PacketWindow
namespace Price

open Setup

theorem place_bound (y : ℤ) (hy : 1 ≤ y) (W : ℚ) (α β : ℤ) :
    |(((y : ℚ) * u23 α β : ℚ) : ℝ)| * (((padicNorm 3 ((y : ℚ) * u23 α β)) : ℚ) : ℝ) *
      (((padicNorm 2 (W * u23 α β)) : ℚ) : ℝ) ≤ (y : ℝ) * (((padicNorm 2 W) : ℚ) : ℝ) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hu := abs_u23_mul_pn α β
  simp only [padicNorm.mul, Rat.cast_mul, abs_mul]
  have h3 := pn_int_le 3 y
  have h3' := pn_nonneg' 3 (y : ℚ)
  have hW := pn_nonneg' 2 W
  have hyy : |((y : ℚ) : ℝ)| = (y : ℝ) := by
    rw [Rat.cast_intCast, abs_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < y))]
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ y)
  calc _ = (|((y : ℚ) : ℝ)| * (((padicNorm 3 (y : ℚ)) : ℚ) : ℝ) *
        (((padicNorm 2 W) : ℚ) : ℝ)) * (|((u23 α β : ℚ) : ℝ)| *
        (((padicNorm 2 (u23 α β)) : ℚ) : ℝ) * (((padicNorm 3 (u23 α β)) : ℚ) : ℝ)) := by ring
    _ = (y : ℝ) * (((padicNorm 3 (y : ℚ)) : ℚ) : ℝ) * (((padicNorm 2 W) : ℚ) : ℝ) := by
        rw [hu, hyy, mul_one]
    _ ≤ (y : ℝ) * 1 * (((padicNorm 2 W) : ℚ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hW
        exact mul_le_mul_of_nonneg_left h3 hy0
    _ = _ := by ring

theorem hbig_le {ι : Type} [Fintype ι] (x : ι → ℚ) (c α β : ι → ℤ)
    (hx : ∀ κ, x κ = (c κ : ℚ) * u23 (α κ) (β κ)) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ κ, |(c κ : ℝ)| ≤ Real.exp K) (hab : ∀ κ, |(α κ : ℝ)| + 2 * |(β κ : ℝ)| ≤ K) :
    Hbig {2, 3} x ≤ Real.exp (6 * Fintype.card ι * K) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hB : ∀ f : ι → ℝ, (∀ κ, 0 ≤ f κ) → (∀ κ, f κ ≤ Real.exp (2 * K)) →
      ∏ κ, f κ ≤ Real.exp (2 * Fintype.card ι * K) := by
    intro f h0 h1
    calc ∏ κ, f κ ≤ ∏ _κ : ι, Real.exp (2 * K) :=
          Finset.prod_le_prod₀ (fun κ _ => h0 κ) fun κ _ => h1 κ
      _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.card_univ]; ring_nf
  have hK1 : 1 ≤ Real.exp K := Real.one_le_exp hK
  have hKK : Real.exp K ≤ Real.exp (2 * K) := Real.exp_le_exp.mpr (by linarith)
  have hinf : ∀ κ, max 1 |((x κ : ℚ) : ℝ)| ≤ Real.exp (2 * K) := by
    intro κ
    rw [hx κ]
    refine (max_abs_le (c κ) (α κ) (β κ)).trans ?_
    rw [show Real.exp (2 * K) = Real.exp K * Real.exp K by rw [← Real.exp_add]; ring_nf]
    exact mul_le_mul (max_le hK1 (hc κ)) (Real.exp_le_exp.mpr (hab κ)) (Real.exp_pos _).le
      (Real.exp_pos _).le
  have hp2 : ∀ κ, max 1 (((padicNorm 2 (x κ)) : ℚ) : ℝ) ≤ Real.exp (2 * K) := by
    intro κ
    refine max_le (Real.one_le_exp (by linarith)) ?_
    rw [hx κ]
    simp only [padicNorm.mul, Rat.cast_mul, pn2]
    refine (mul_le_of_le_one_left (by positivity) (pn_int_le 2 _)).trans ?_
    push_cast
    refine (two_zpow_neg_le _).trans ((Real.exp_le_exp.mpr ?_).trans hKK)
    have := hab κ; have := abs_nonneg ((β κ : ℤ) : ℝ); linarith
  have hp3 : ∀ κ, max 1 (((padicNorm 3 (x κ)) : ℚ) : ℝ) ≤ Real.exp (2 * K) := by
    intro κ
    refine max_le (Real.one_le_exp (by linarith)) ?_
    rw [hx κ]
    simp only [padicNorm.mul, Rat.cast_mul, pn3]
    refine (mul_le_of_le_one_left (by positivity) (pn_int_le 3 _)).trans ?_
    push_cast
    refine (three_zpow_neg_le _).trans ((Real.exp_le_exp.mpr ?_).trans hKK)
    have := hab κ; have := abs_nonneg ((α κ : ℤ) : ℝ); linarith
  unfold Hbig
  rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
  have h1 := hB _ (fun κ => by positivity) hinf
  have h2 := hB _ (fun κ => by positivity) hp2
  have h3 := hB _ (fun κ => by positivity) hp3
  have p2 : 0 ≤ ∏ κ, max 1 (((padicNorm 2 (x κ)) : ℚ) : ℝ) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have p3 : 0 ≤ ∏ κ, max 1 (((padicNorm 3 (x κ)) : ℚ) : ℝ) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have p1 : 0 ≤ ∏ κ, max 1 |((x κ : ℚ) : ℝ)| := Finset.prod_nonneg fun _ _ => by positivity
  calc _ ≤ Real.exp (2 * Fintype.card ι * K) *
        (Real.exp (2 * Fintype.card ι * K) * Real.exp (2 * Fintype.card ι * K)) :=
        mul_le_mul h1 (mul_le_mul h2 h3 p3 (Real.exp_pos _).le) (mul_nonneg p2 p3)
          (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

theorem abs_le_of_mem_box {k R : ℕ} {t : Fin k → ℤ} (ht : t ∈ box k R) (j : Fin k) :
    |(t j : ℝ)| ≤ R := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at ht
  obtain ⟨h1, h2⟩ := ht j
  rw [abs_le]
  constructor
  · have : (-(R : ℤ) : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h1
    push_cast at this; linarith
  · exact_mod_cast h2

theorem abs_sum_box_le {k R : ℕ} {t : Fin k → ℤ} (ht : t ∈ box k R) (e : Fin k → ℤ) (X : ℝ)
    (hX : 0 ≤ X) (he : ∀ j, |(e j : ℝ)| ≤ X) :
    |((∑ j, t j * e j : ℤ) : ℝ)| ≤ k * R * X := by
  push_cast
  calc |∑ j, (t j : ℝ) * (e j : ℝ)| ≤ ∑ j, |(t j : ℝ) * (e j : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, (R : ℝ) * X := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (abs_le_of_mem_box ht j) (he j) (abs_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem prod_fiber_le {ι : Type} [Fintype ι] {m : ℕ} (g : ι → Fin m) (y : Fin m → ℝ)
    (hy : ∀ i, 1 ≤ y i) (N : ℕ)
    (hc : ∀ i, (Finset.univ.filter (fun κ => g κ = i)).card ≤ N) :
    ∏ κ, y (g κ) ≤ (∏ i, y i) ^ N := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun κ _ => Finset.mem_univ _),
    ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun κ _ => by linarith [hy (g κ)])
    fun i _ => ?_
  have : ∏ κ ∈ Finset.univ.filter (fun κ => g κ = i), y (g κ) =
      y i ^ (Finset.univ.filter (fun κ => g κ = i)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun κ hκ => by rw [(Finset.mem_filter.mp hκ).2]
  rw [this]
  exact pow_le_pow_right₀ (hy i) (hc i)

theorem final_arith (Q z ε M θ L : ℝ) (N1 N2 : ℕ) (hQ1 : 1 ≤ Q)
    (hQM : Q ≤ Real.exp (M * L)) (hz : 0 ≤ z) (hQz : Q * z ≤ Real.exp (-(ε * L)))
    (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2) (hθ : (N2 : ℝ) ≤ (1 + θ) * N1) (hMθ : M * θ ≤ ε / 2)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hε : 0 < ε) :
    Q ^ N2 * z ^ N1 ≤ Real.exp (-(ε / 2 * L)) := by
  have e : Q ^ N2 * z ^ N1 = (Q * z) ^ N1 * Q ^ (N2 - N1) := by
    rw [mul_pow, show Q ^ N2 = Q ^ N1 * Q ^ (N2 - N1) by
      rw [← pow_add, Nat.add_sub_cancel' hN12]]
    ring
  rw [e]
  have h1 : (Q * z) ^ N1 ≤ Real.exp (-(ε * L)) ^ N1 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hz) hQz N1
  have h2 : Q ^ (N2 - N1) ≤ Real.exp (M * L) ^ (N2 - N1) :=
    pow_le_pow_left₀ (by linarith) hQM _
  rw [← Real.exp_nat_mul] at h1 h2
  have hd : ((N2 - N1 : ℕ) : ℝ) ≤ θ * N1 := by
    rw [Nat.cast_sub hN12]; linarith
  have hN1r : (1 : ℝ) ≤ N1 := by exact_mod_cast hN1
  have hdn : (0 : ℝ) ≤ ((N2 - N1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (Q * z) ^ N1 * Q ^ (N2 - N1)
      ≤ Real.exp (N1 * -(ε * L)) * Real.exp (((N2 - N1 : ℕ) : ℝ) * (M * L)) :=
        mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (N1 * -(ε * L) + ((N2 - N1 : ℕ) : ℝ) * (M * L)) := by rw [Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hML : 0 ≤ M * L := mul_nonneg hM hL
        have a1 : ((N2 - N1 : ℕ) : ℝ) * (M * L) ≤ θ * N1 * (M * L) :=
          mul_le_mul_of_nonneg_right hd hML
        have a2 : θ * N1 * (M * L) = (M * θ) * (N1 * L) := by ring
        have a3 : (M * θ) * (N1 * L) ≤ ε / 2 * (N1 * L) :=
          mul_le_mul_of_nonneg_right hMθ (by positivity)
        have a4 : ε / 2 * L ≤ ε / 2 * (N1 * L) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          nlinarith
        nlinarith

end Price
end PacketWindow

end
