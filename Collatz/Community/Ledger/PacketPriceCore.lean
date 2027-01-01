import Collatz.Community.Ledger.PacketPriceNoLoss
import Collatz.Community.Ledger.PacketPriceGreedy

/-!
# anton's shifted linear form (4), the no-moving-coefficient case, from `SubspaceHyp`

Mathematics: anton (n-0cc5c6763d, §3), checked by joshuaalsalihi (n-e761b10615).
Lean: lean-183.

Helpers: germs along an ultrafilter, limits of bounded sequences, polynomial growth.
-/

noncomputable section
open Filter Topology
open scoped BigOperators

namespace PacketWindow
namespace Price

open Setup

section helpers

variable (F : Ultrafilter ℕ)

theorem germ_sum {ι : Type} (s : Finset ι) (c : ι → ℚ) (f : ι → ℕ → ℚ) :
    (∑ i ∈ s, c i • ((f i : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ)) =
      ((fun n => ∑ i ∈ s, c i * f i n : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    have : (fun n => ∑ i ∈ insert a s, c i * f i n : ℕ → ℚ) =
        (c a • f a) + (fun n => ∑ i ∈ s, c i * f i n) := by
      funext n; simp [Finset.sum_insert ha]
    rw [this, Germ.coe_add, Germ.coe_smul]

theorem germ_eq_zero_iff (f : ℕ → ℚ) :
    ((f : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) = 0 ↔ ∀ᶠ n in (F : Filter ℕ), f n = 0 := by
  rw [← Germ.coe_zero, Germ.coe_eq]; rfl

theorem germ_eq_iff (f g : ℕ → ℚ) :
    ((f : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) = g ↔ ∀ᶠ n in (F : Filter ℕ), f n = g n :=
  Germ.coe_eq

theorem exists_tendsto_of_bdd (f : ℕ → ℝ) (M : ℝ)
    (h : ∀ᶠ n in (F : Filter ℕ), |f n| ≤ M) : ∃ ℓ, Tendsto f (F : Filter ℕ) (𝓝 ℓ) := by
  have hc : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  obtain ⟨x, -, hx⟩ := hc.ultrafilter_le_nhds (F.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [h] with n hn
    exact abs_le.mp hn)
  exact ⟨x, hx⟩

/-- A monotone sequence of positive naturals with polynomial growth has, for every
`θ > 0`, a step `R ≥ 1` with ratio `≤ 1 + θ`. -/
theorem exists_small_step (N : ℕ → ℕ) (k : ℕ) (h0 : 1 ≤ N 0)
    (hpoly : ∀ R, N R ≤ (2 * R + 1) ^ k) (θ : ℝ) (hθ : 0 < θ) :
    ∃ R, 1 ≤ R ∧ (N R : ℝ) ≤ (1 + θ) * N (R - 1) := by
  by_contra hcon
  push_neg at hcon
  have hgrow : ∀ R, (1 + θ) ^ R ≤ (N R : ℝ) := by
    intro R
    induction R with
    | zero => simp; exact_mod_cast h0
    | succ R ih =>
      have := hcon (R + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [pow_succ]
      nlinarith
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 1 + θ by linarith)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3 ^ k by positivity))
  obtain ⟨R, hR⟩ := (hev.and (eventually_ge_atTop 1)).exists
  obtain ⟨hR1, hR2⟩ := hR
  have hpos : (0 : ℝ) < (1 + θ) ^ R := by positivity
  rw [div_lt_div_iff₀ hpos (by positivity), one_mul] at hR1
  have h3 : ((2 * R + 1 : ℕ) : ℝ) ^ k ≤ (3 : ℝ) ^ k * (R : ℝ) ^ k := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR2
    linarith
  have h4 : (N R : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast hpoly R
  have := hgrow R
  nlinarith

theorem log_abs_u23 (a b : ℤ) :
    Real.log |((u23 a b : ℚ) : ℝ)| = a * Real.log 2 + b * Real.log 3 := by
  rw [u23_cast, abs_of_pos (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow]

end helpers


section setup

/-- The unit `U^t = ∏ u_j^{t_j}` with `u_j = 2^{a_j} 3^{b_j}`. -/
def Uf {k : ℕ} (a b : Fin k → ℕ → ℤ) (t : Fin k → ℤ) (n : ℕ) : ℚ :=
  u23 (∑ j, t j * a j n) (∑ j, t j * b j n)

/-- The generator `Y_i U^t`. -/
def gf {k m : ℕ} (Y : Fin m → ℕ → ℤ) (a b : Fin k → ℕ → ℤ) (p : Fin m × (Fin k → ℤ))
    (n : ℕ) : ℚ :=
  (Y p.1 n : ℚ) * Uf a b p.2 n

/-- The box `[-R, R]^k`. -/
def box (k R : ℕ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

theorem card_box (k R : ℕ) : (box k R).card = (2 * R + 1) ^ k := by
  unfold box
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

theorem box_mono {k R R' : ℕ} (h : R ≤ R') : box k R ⊆ box k R' := by
  intro t ht
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at ht ⊢
  intro j; obtain ⟨h1, h2⟩ := ht j
  constructor <;> omega

theorem zero_mem_box (k R : ℕ) : (0 : Fin k → ℤ) ∈ box k R := by
  simp [box]

theorem add_single_mem_box {k R : ℕ} (hR : 1 ≤ R) {t : Fin k → ℤ} (ht : t ∈ box k (R - 1))
    (j : Fin k) : t + Pi.single j 1 ∈ box k R := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at ht ⊢
  intro i; obtain ⟨h1, h2⟩ := ht i
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> push_cast [Nat.cast_sub hR] at h1 h2 ⊢ <;> constructor <;> omega

theorem Uf_zero {k : ℕ} (a b : Fin k → ℕ → ℤ) (n : ℕ) : Uf a b 0 n = 1 := by
  simp [Uf, u23_zero]

theorem Uf_add_single {k : ℕ} (a b : Fin k → ℕ → ℤ) (t : Fin k → ℤ) (j : Fin k) (n : ℕ) :
    Uf a b (t + Pi.single j 1) n = Uf a b t n * u23 (a j n) (b j n) := by
  unfold Uf
  rw [← u23_add]
  congr 1 <;> simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem Uf_ne {k : ℕ} (a b : Fin k → ℕ → ℤ) (t : Fin k → ℤ) (n : ℕ) : Uf a b t n ≠ 0 :=
  u23_ne _ _

theorem log_abs_Uf {k : ℕ} (a b : Fin k → ℕ → ℤ) (t : Fin k → ℤ) (n : ℕ) :
    Real.log |((Uf a b t n : ℚ) : ℝ)| =
      ∑ j, (t j : ℝ) * ((a j n : ℝ) * Real.log 2 + (b j n : ℝ) * Real.log 3) := by
  unfold Uf
  rw [log_abs_u23]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Two-sided exponential bounds from a limit of `log|f|/L`. -/
theorem bounds_of_tendsto (F : Ultrafilter ℕ) {L : ℕ → ℝ} (hL : Tendsto L (F : Filter ℕ) atTop)
    (f : ℕ → ℝ) (hf : ∀ n, f n ≠ 0) (ℓ : ℝ)
    (h : Tendsto (fun n => Real.log |f n| / L n) (F : Filter ℕ) (𝓝 ℓ)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in (F : Filter ℕ),
      Real.exp ((ℓ - δ) * L n) ≤ |f n| ∧ |f n| ≤ Real.exp ((ℓ + δ) * L n) := by
  filter_upwards [h.eventually (Ioo_mem_nhds (show ℓ - δ < ℓ by linarith)
    (show ℓ < ℓ + δ by linarith)), hL.eventually (eventually_gt_atTop 0)] with n hn hl
  obtain ⟨h1, h2⟩ := hn
  rw [lt_div_iff₀ hl] at h1
  rw [div_lt_iff₀ hl] at h2
  have hpos : 0 < |f n| := abs_pos.mpr (hf n)
  constructor
  · rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr h1.le
  · rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr h2.le

end setup

end Price
end PacketWindow

end
