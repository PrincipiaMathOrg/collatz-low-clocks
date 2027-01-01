import Mathlib
import Collatz.Community.Ledger.UpperArmEquidistribution
import Collatz.Community.Ledger.DBPrimeEvertse

/-!
# Upper-arm 2-adic equidistribution (U_N) with no hypothesis

`UpperArmEquidistribution.lean` proves `upperArm_equidistribution` and `upperArm_residue_counts`
under `hR : RidoutStatement`, which it uses only through `dbPrime_of_ridout hR : DBPrime`.
`DBPrimeEvertse.lean` proves `DBPrime` with no hypothesis (`dbPrime_unconditional`, from Evertse's
S-unit bound proved in the ledger). The two proofs below are those of `UpperArmEquidistribution.lean`
(its author's), verbatim except that `hDB := dbPrime_unconditional` replaces
`hDB := dbPrime_of_ridout hR`. So both theorems now hold with no hypothesis.

**What it is not.** A density statement about the endpoints `T^L n` over the ballot set `S⁰_L`;
not a link of the Collatz chain, and it says nothing about individual orbits.
-/

set_option autoImplicit false

namespace Collatz.UpperArmEquidistribution

open Finset CollatzConjecture CollatzConjecture.DropEndpointResidue

section mainU
open Filter CollatzConjecture.DropBlockMajorant CollatzConjecture.BallotFreeBlockCount
  Collatz.AbcChain Collatz.DropRunLemma CollatzConjecture.DropFourierWeight
  CollatzConjecture.DropFourierBound

/-- **(U_N), character form (★), with no hypothesis.** For every `N` and `ε > 0` there is `L₀`
such that for all `L ≥ L₀`, all `1 ≤ μ ≤ N` and all odd `ξ`,
`‖Σ_{n ∈ S⁰_L} e(ξ · (T^L n mod 2^μ) / 2^μ)‖ ≤ ε · |S⁰_L|`. -/
theorem upperArm_equidistribution_unconditional (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ μ, 1 ≤ μ → μ ≤ N → ∀ ξ : ℤ, Odd ξ →
      ‖∑ n ∈ S0 L, e ((ξ : ℝ) * ((shortcutStep^[L] n % 2 ^ μ : ℕ) : ℝ) / 2 ^ μ)‖ ≤
        ε * (S0 L).card := by
  classical
  have hDB := dbPrime_unconditional
  -- the edge width `h = 3(a+1)`
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 3 * 2 ^ 26 < ε * 2 ^ a := by
    obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (3 * 2 ^ 26 / ε) (by norm_num : (1 : ℝ) < 2)
    exact ⟨a, by rw [div_lt_iff₀ hε] at ha; linarith⟩
  set h := 3 * (a + 1) with hh
  -- the frequency cut `H`
  obtain ⟨H, hH2, hHbig⟩ : ∃ H : ℕ, 2 ≤ H ∧
      3 * 2 ^ 25 * 9 * 2 ^ (h + 2 * N) < ε * ((H : ℝ) - 1) := by
    obtain ⟨H0, hH0⟩ := exists_nat_gt (3 * 2 ^ 25 * 9 * 2 ^ (h + 2 * N) / ε)
    refine ⟨H0 + 2, by omega, ?_⟩
    rw [div_lt_iff₀ hε] at hH0
    push_cast; nlinarith
  -- the majorant level `δ`
  set δ : ℝ := ε / (3 * 2 ^ 25 * ((H : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  -- the finitely many `(μ, s)`
  set F := (Finset.Icc 1 N) ×ˢ ((Finset.Icc (-(H : ℤ)) H).filter Odd)
  have hev : ∀ᶠ L in atTop, ∀ ps ∈ F, ∀ z : ℕ, 9 * (z : ℤ) ≡ ps.2 [ZMOD 2 ^ (L + ps.1)] →
      ∀ p : ℕ → Prop, [DecidablePred p] →
      ‖∑ v ∈ (VL L).filter (fun v => p (v.count true)),
          e ((z * ptX (L + ps.1) v : ℝ) / (2 ^ (L + ps.1) : ℕ))‖ ≤
        (comp (L - 6) 6 5).card * δ := by
    rw [Filter.eventually_all_finset]
    intro ps hps
    exact eventually_majorant hDB ps.1 ps.2
      (Finset.mem_filter.mp (Finset.mem_product.mp hps).2).2 δ hδpos
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  refine ⟨L₁ + 31 + h, fun L hL μ hμ1 hμN ξ hξ => ?_⟩
  have hL31 : 31 ≤ L := by omega
  have hmaj := hL₁ L (by omega)
  rw [sum_S0 L μ (by omega)]
  set C := (comp (L - 6) 6 5).card with hC
  set E := (comp (L - 6 - h) 6 5).card with hE
  -- the endpoint congruence
  have hq : ∀ v ∈ VL L, ((shortcutStep^[L] (nOf L μ v) % 2 ^ μ : ℕ) : ZMod (2 ^ μ)) =
      -((3 : ZMod (2 ^ μ)) ^ (v.count true) * ((ptX (L + μ) v / 2 ^ L : ℕ) : ZMod (2 ^ μ))) := by
    intro v hv
    have hlen := length_of_mem_VL (by omega) hv
    obtain ⟨h1, h2⟩ := parVec_ptX L μ v hlen
    have := endpoint_eq_neg_pow_mul_top (L := L) (N := μ) (n := ptX (L + μ) v)
      (m := ptX (L + μ) v) rfl h2
    rw [oddCount_eq_count, h1] at this
    rw [ZMod.natCast_mod]
    exact this
  -- the edge words
  have hedge : ((VL L).filter fun v => 2 ^ (L - 1) ≤ ptX (L + μ) v % 2 ^ L ∧
      (ptX (L + μ) v % 2 ^ L < 2 ^ (L - 1) + 2 ^ (L - h) ∨
        2 ^ L - 2 ^ (L - h) < ptX (L + μ) v % 2 ^ L)).card ≤ 2 * E := by
    have hA := card_edge_interval (L := L) (μ := μ) (h := h) (by omega) (2 ^ (L - 1))
    have hB := card_edge_interval (L := L) (μ := μ) (h := h) (by omega) (2 ^ L - 2 ^ (L - h) + 1)
    unfold nOf at hA hB
    have hp1 : 2 ^ (L - h) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp0 : 0 < 2 ^ (L - h) := by positivity
    set fA := (VL L).filter (fun v => 2 ^ (L - 1) ≤ ptX (L + μ) v % 2 ^ L ∧
      ptX (L + μ) v % 2 ^ L < 2 ^ (L - 1) + 2 ^ (L - h))
    set fB := (VL L).filter (fun v => 2 ^ L - 2 ^ (L - h) + 1 ≤ ptX (L + μ) v % 2 ^ L ∧
      ptX (L + μ) v % 2 ^ L < 2 ^ L - 2 ^ (L - h) + 1 + 2 ^ (L - h))
    refine (Finset.card_le_card (t := fA ∪ fB) ?_).trans
      ((Finset.card_union_le fA fB).trans (by omega))
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
    have hlt : ptX (L + μ) v % 2 ^ L < 2 ^ L := Nat.mod_lt _ (by positivity)
    obtain ⟨hvV, h1, h2 | h2⟩ := hv
    · exact Or.inl (Finset.mem_filter.mpr ⟨hvV, h1, h2⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hvV, by omega, by omega⟩)
  -- the majorant
  have hD := norm_D_le (VL L) (ptX (L + μ)) (fun v => v.count true)
    (fun v => shortcutStep^[L] (nOf L μ v) % 2 ^ μ) L μ h H ξ hξ hμ1 (by omega) (by omega) hH2
    (fun v _ => ptX_lt _ _) hq (2 * E) hedge
    (fun z => if ∃ s : ℤ, Odd s ∧ |s| ≤ H ∧ 9 * (z : ℤ) ≡ s [ZMOD 2 ^ (L + μ)]
      then (C : ℝ) * δ else ((VL L).card : ℝ))
    (by
      intro z _ p _
      split_ifs with hex
      · obtain ⟨s, hs, hsH, hmod⟩ := hex
        exact hmaj (μ, s) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hμ1, hμN⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hsH), hs⟩⟩) z hmod p
      · refine (norm_sum_le _ _).trans ?_
        simp only [norm_e, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_filter_le _ _)
    ((C : ℝ) * δ)
    (by
      intro z _ s hs hsH hmod
      rw [if_pos ⟨s, hs, hsH, hmod⟩])
  refine hD.trans ?_
  -- the arithmetic
  rw [card_VL]
  have hS0 : (0 : ℝ) ≤ (S0 L).card := by positivity
  have hCS : (C : ℝ) ≤ 2 ^ 25 * (S0 L).card := by exact_mod_cast card_comp_le_S0 hL31
  have hEC : (2 : ℝ) ^ (a + 1) * E ≤ C := by
    have := pow_mul_card_comp_le (L - 6 - h) 6 5 (a + 1)
    rw [show L - 6 - h + 3 * (a + 1) = L - 6 by omega] at this
    exact_mod_cast this
  have t1 : ((2 * E : ℕ) : ℝ) ≤ ε / 3 * (S0 L).card := by
    push_cast
    have h1 : (2 : ℝ) ^ a * E ≤ 2 ^ 24 * (S0 L).card := by rw [pow_succ] at hEC; nlinarith
    have h2 : 3 * 2 ^ 26 * ((S0 L).card : ℝ) ≤ ε * 2 ^ a * (S0 L).card :=
      mul_le_mul_of_nonneg_right ha.le hS0
    have h3 : (2 * (E : ℝ) * 3) * 2 ^ a ≤ (ε * (S0 L).card) * 2 ^ a := by nlinarith
    have := le_of_mul_le_mul_right h3 (by positivity)
    linarith
  have t2 : ((H : ℝ) + 1) / 18 * ((C : ℝ) * δ) ≤ ε / 3 * (S0 L).card := by
    have : ((H : ℝ) + 1) / 18 * ((C : ℝ) * δ) = C * ε / (54 * 2 ^ 25) := by
      rw [hδ]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have t3 : 9 * 2 ^ (h + 2 * μ - 1) / ((H : ℝ) - 1) * C ≤ ε / 3 * (S0 L).card := by
    have hH1 : (0 : ℝ) < (H : ℝ) - 1 := by
      have : (2 : ℝ) ≤ H := by exact_mod_cast hH2
      linarith
    have hpw : (2 : ℝ) ^ (h + 2 * μ - 1) ≤ 2 ^ (h + 2 * N) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have p1 : 9 * (2 : ℝ) ^ (h + 2 * μ - 1) * C ≤ 9 * 2 ^ (h + 2 * N) * (2 ^ 25 * (S0 L).card) := by
      gcongr
    have p2 : 3 * 2 ^ 25 * 9 * 2 ^ (h + 2 * N) * ((S0 L).card : ℝ) ≤
        ε * ((H : ℝ) - 1) * (S0 L).card := mul_le_mul_of_nonneg_right hHbig.le hS0
    rw [div_mul_eq_mul_div, div_le_iff₀ hH1]
    nlinarith
  linarith


end mainU

section corollaryU
open CollatzConjecture.DropFourierWeight CollatzConjecture.DropFourierExpansion

/-- **Residue classes mod `2^N` (U_N), with no hypothesis.** For every `N` and `ε > 0`, for all
large `L` and every residue `r < 2^N`,
`| #{n ∈ S⁰_L : T^L n ≡ r (mod 2^N)} - |S⁰_L|/2^N | ≤ ε · |S⁰_L|/2^N`. -/
theorem upperArm_residue_counts_unconditional (N : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ r : ℕ, r < 2 ^ N →
      |(((S0 L).filter (fun n => shortcutStep^[L] n % 2 ^ N = r)).card : ℝ) -
          (S0 L).card / 2 ^ N| ≤ ε * (S0 L).card / 2 ^ N := by
  classical
  obtain ⟨L₀, hL₀⟩ := upperArm_equidistribution_unconditional N (ε / 2 ^ N) (by positivity)
  refine ⟨L₀, fun L hL r hr => ?_⟩
  set M : ℕ := 2 ^ N with hMdef
  have hM0 : 0 < M := by positivity
  have hMR : (M : ℝ) = 2 ^ N := by rw [hMdef]; push_cast; rfl
  set S := S0 L
  set q : ℕ → ℕ := fun n => shortcutStep^[L] n
  set G : ℕ → ℂ := fun t => ∑ n ∈ S, e (t * (((q n : ℤ) - r : ℤ) : ℝ) / M)
  -- orthogonality
  have hsum : ∑ t ∈ Finset.range M, G t = (M : ℂ) * ((S.filter (fun n => q n % M = r)).card : ℂ) := by
    simp only [G]
    rw [Finset.sum_comm]
    have : ∀ n ∈ S, ∑ t ∈ Finset.range M, e (t * (((q n : ℤ) - r : ℤ) : ℝ) / M) =
        if q n % M = r then (M : ℂ) else 0 := by
      intro n _
      rw [sum_e_div M hM0, if_congr (dvd_sub_iff_mod (q n) r M hr) rfl rfl]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have he0 : e 0 = 1 := by simpa using e_int 0
  have hG0 : G 0 = (S.card : ℂ) := by simp [G, he0]
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [hM', Finset.sum_range_succ', hG0, ← hM'] at hsum
  -- each nonzero frequency
  have hGt : ∀ t ∈ Finset.range M', ‖G (t + 1)‖ ≤ ε / 2 ^ N * S.card := by
    intro t ht
    have ht' : t + 1 < M := by have := Finset.mem_range.mp ht; omega
    obtain ⟨k, ξ, hξ, hkξ⟩ := Nat.exists_eq_two_pow_mul_odd (n := t + 1) (by omega)
    have hk : k < N := by
      by_contra hk; push_neg at hk
      have : 2 ^ N ≤ 2 ^ k * ξ :=
        (Nat.pow_le_pow_right (by norm_num) hk).trans (Nat.le_mul_of_pos_right _ hξ.pos)
      omega
    obtain ⟨μ, rfl⟩ : ∃ μ, N = k + μ := ⟨N - k, by omega⟩
    have hsplit : ∀ n ∈ S, e (((t + 1 : ℕ) : ℝ) * (((q n : ℤ) - r : ℤ) : ℝ) / M) =
        e (-(((t + 1 : ℕ) : ℝ) * r / M)) * e ((ξ : ℤ) * ((q n % 2 ^ μ : ℕ) : ℝ) / 2 ^ μ) := by
      intro n _
      rw [← e_two_pow_mul k μ ξ (q n), ← hkξ, ← e_add, hMR]
      congr 1; push_cast; ring
    have hG : G (t + 1) = e (-(((t + 1 : ℕ) : ℝ) * r / M)) *
        ∑ n ∈ S, e ((ξ : ℤ) * ((shortcutStep^[L] n % 2 ^ μ : ℕ) : ℝ) / 2 ^ μ) := by
      simp only [G]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← hsplit n hn]
    rw [hG, norm_mul, norm_e, one_mul]
    exact hL₀ L hL μ (by omega) (by omega) ξ ((Int.odd_natCast ξ).mpr hξ)
  -- assemble
  have hkey : (((S.filter (fun n => q n % M = r)).card : ℝ) - S.card / M : ℝ) =
      (1 / (M : ℂ)) * ∑ t ∈ Finset.range M', G (t + 1) := by
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
    push_cast
    field_simp
    linear_combination hsum.symm
  have hnorm : ‖∑ t ∈ Finset.range M', G (t + 1)‖ ≤ M' * (ε / 2 ^ N * S.card) := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum hGt
    simpa using this
  have hM'le : (M' : ℝ) ≤ M := by rw [hM']; push_cast; linarith
  have habs : |(((S.filter (fun n => q n % M = r)).card : ℝ) - S.card / M)| =
      ‖(1 / (M : ℂ)) * ∑ t ∈ Finset.range M', G (t + 1)‖ := by
    rw [← hkey, Complex.norm_real, Real.norm_eq_abs]
  rw [← hMR] at ⊢
  rw [habs, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right hMpos]
  refine hnorm.trans ?_
  rw [← hMR]
  have hS : (0 : ℝ) ≤ S.card := by positivity
  have : (M' : ℝ) * (ε / M * S.card) ≤ M * (ε / M * S.card) :=
    mul_le_mul_of_nonneg_right hM'le (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp


end corollaryU

end Collatz.UpperArmEquidistribution
