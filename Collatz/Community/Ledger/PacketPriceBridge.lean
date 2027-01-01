import Collatz.Community.Ledger.PacketPriceOrbit

/-!
# The price inequality from the Subspace Theorem: `PriceHyp` from `SubspaceHyp`

Mathematics: anton (n-0cc5c6763d, §§2–3), checked by joshuaalsalihi (n-e761b10615).
Lean: lean-184, following lean-183's plan.

`priceHyp_of_subspace`: `SubspaceHyp → FreeGap.PriceHyp`. Proof by contradiction along the
hyperfilter: fix the number of packets and the pattern of equal offsets (`exists_reps`),
then apply anton's (4) in our form (`Price.shifted`) with
`Y = (max(x,1), 1, max(b_rep,1))`, `u_j = 2^{τ_j} 3^{-J_{≤j}}`, `Z = 2^T T^T(x) 3^{-J}`
(`packet_identity`). The terms are small (`terms_le`, all sites `≥ 2^{ηL}`), and
`|Z|_2 ≤ 2^{-T}` contradicts the violation `2^T > x ∏ max(b,1) 2^{εL}`.

Corollaries: `free_gap_site_repeat_of_subspace` and `bounded_of_free_gap_of_subspace`, anton's
free-gap theorem conditional only on `SubspaceHyp` (an explicit hypothesis, NOT an axiom).

No sorry, no axiom, no native_decide.
-/

noncomputable section
open Filter Topology
open scoped BigOperators

namespace PacketWindow
namespace FreeGap
open Explicit Setup

/-- Representatives of eventually-equal offsets along an ultrafilter. -/
theorem exists_reps (F : Ultrafilter ℕ) {k : ℕ} (f : Fin k → ℕ → ℕ) :
    ∃ (rep : Fin k → Fin k) (Rp : Finset (Fin k)), (∀ j, rep j ∈ Rp) ∧
      (∀ j, ∀ᶠ n in (F : Filter ℕ), f (rep j) n = f j n) ∧
      ∀ᶠ n in (F : Filter ℕ), ∀ j1 ∈ Rp, ∀ j2 ∈ Rp, f j1 n = f j2 n → j1 = j2 := by
  classical
  let E : Fin k → Fin k → Prop := fun j j' => ∀ᶠ n in (F : Filter ℕ), f j n = f j' n
  have Esymm : ∀ j j', E j j' → E j' j := fun j j' h => by
    filter_upwards [h] with n hn; exact hn.symm
  have Etrans : ∀ j j' j'', E j j' → E j' j'' → E j j'' := fun j j' j'' h1 h2 => by
    filter_upwards [h1, h2] with n h1 h2; exact h1.trans h2
  have Erefl : ∀ j, E j j := fun j => Eventually.of_forall fun _ => rfl
  let cls : Fin k → Finset (Fin k) := fun j => Finset.univ.filter (fun j' => E j j')
  have hne : ∀ j, (cls j).Nonempty := fun j => ⟨j, by simp [cls, Erefl j]⟩
  let rep : Fin k → Fin k := fun j => (cls j).min' (hne j)
  have hrepE : ∀ j, E j (rep j) := fun j => by
    have := (cls j).min'_mem (hne j)
    simpa [cls] using this
  have hcls : ∀ j j', E j j' → cls j = cls j' := fun j j' h => by
    ext i
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => Etrans _ _ _ (Esymm _ _ h) h', fun h' => Etrans _ _ _ h h'⟩
  have hrep_eq : ∀ j j', E j j' → rep j = rep j' := fun j j' h => by
    simp only [rep, hcls j j' h]
  refine ⟨rep, Finset.univ.image rep, fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _),
    fun j => Esymm _ _ (hrepE j), ?_⟩
  have hpair : ∀ j1 ∈ Finset.univ.image rep, ∀ j2 ∈ Finset.univ.image rep, j1 ≠ j2 →
      ∀ᶠ n in (F : Filter ℕ), f j1 n ≠ f j2 n := by
    intro j1 hj1 j2 hj2 hne12
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj1
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hj2
    apply Ultrafilter.eventually_not.mpr
    intro hE
    apply hne12
    apply hrep_eq
    exact Etrans _ _ _ (hrepE a) (Etrans _ _ _ hE (Esymm _ _ (hrepE b)))
  have hall : ∀ᶠ n in (F : Filter ℕ), ∀ p ∈ (Finset.univ.image rep ×ˢ Finset.univ.image rep).filter
      (fun p : Fin k × Fin k => p.1 ≠ p.2), f p.1 n ≠ f p.2 n :=
    (Finset.eventually_all _).mpr fun p hp => by
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
      exact hpair _ h1 _ h2 hp2
  filter_upwards [hall] with n hn
  intro j1 hj1 j2 hj2 heq
  by_contra hne12
  exact hn (j1, j2) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj1, hj2⟩, hne12⟩) heq

/-- The distinct offsets are the offsets of the representatives. -/
theorem offsets_prod {k : ℕ} (ws : List (List Bool)) (hk : ws.length = k)
    (rep : Fin k → Fin k) (Rp : Finset (Fin k)) (hrep : ∀ j, rep j ∈ Rp)
    (heq : ∀ j : Fin k, bc (ws.getD (rep j) []) = bc (ws.getD j []))
    (hinj : ∀ j1 ∈ Rp, ∀ j2 ∈ Rp, bc (ws.getD j1 []) = bc (ws.getD j2 []) → j1 = j2) :
    (∏ b ∈ (ws.map bc).toFinset, max b 1 : ℕ) = ∏ j ∈ Rp, max (bc (ws.getD j [])) 1 := by
  classical
  have himg : (ws.map bc).toFinset = Rp.image (fun j : Fin k => bc (ws.getD j [])) := by
    ext b
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      refine ⟨rep ⟨i, hk ▸ hi⟩, hrep _, ?_⟩
      rw [heq]
      simp [List.getElem?_eq_getElem hi]
    · rintro ⟨j, -, rfl⟩
      have hj : (j : ℕ) < ws.length := hk ▸ j.2
      exact ⟨ws[(j : ℕ)], List.getElem_mem hj, by simp [List.getElem?_eq_getElem hj]⟩
  rw [himg, Finset.prod_image]
  intro j1 hj1 j2 hj2 h
  exact hinj j1 hj1 j2 hj2 h

theorem lin_le_exp (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ L in (atTop : Filter ℝ), C * L ≤ Real.exp (c * L) := by
  filter_upwards [eventually_ge_atTop (2 * |C| / c ^ 2), eventually_ge_atTop 0] with L hL hL0
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c * L by positivity)
  have h1 : C * L ≤ |C| * L := mul_le_mul_of_nonneg_right (le_abs_self C) hL0
  have h2 : 2 * |C| ≤ c ^ 2 * L := by
    rw [div_le_iff₀ (by positivity)] at hL; nlinarith
  have h3 : |C| * L ≤ (c * L) ^ 2 / 2 := by nlinarith
  nlinarith [sq_nonneg (c * L)]

theorem two_rpow_eq (y : ℝ) : (2 : ℝ) ^ y = Real.exp (Real.log 2 * y) :=
  Real.rpow_def_of_pos (by norm_num) y

/-- Smallness of the terms from the site bound. -/
theorem small_terms (ws : List (List Bool)) (x : ℕ) (L η C : ℝ) (hη : 0 < η)
    (hF : Packet.Follows ws.flatten x)
    (hsite : ∀ t ≤ Ttot ws, (2 : ℝ) ^ (η * L) ≤ (shortcut^[t] x : ℝ))
    (hT : (Ttot ws : ℝ) ≤ C * L) (hL : 0 ≤ L)
    (hCL : C * L ≤ Real.exp (η * Real.log 2 / 2 * L)) :
    ∀ j < ws.length, ((u23 (tau ws j) (-(jc ws j : ℤ)) * (bc (ws.getD j []) : ℚ) : ℚ) : ℝ) ≤
      Real.exp (-(η * Real.log 2 / 2 * L)) * x := by
  intro j hj
  set e0 : ℝ := η * Real.log 2 / 2 with he0
  set S0 : ℝ := (2 : ℝ) ^ (η * L) with hS0
  have hS0pos : 0 < S0 := by positivity
  have hS0e : S0 = Real.exp (2 * e0 * L) := by
    rw [hS0, two_rpow_eq, he0]; congr 1; ring
  have ht := terms_le S0 hS0pos ws x hF (fun t ht => hsite t ht.le) j hj
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hδ : 0 ≤ 1 / (3 * S0) := by positivity
  have hTd : (Ttot ws : ℝ) * (1 / (3 * S0)) ≤ Real.exp (-(e0 * L)) / 3 := by
    rw [hS0e, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : Real.exp (-(e0 * L)) * (3 * Real.exp (2 * e0 * L)) = 3 * Real.exp (e0 * L) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [this]
    nlinarith
  have hexp1 : Real.exp (-(e0 * L)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ e0 * L := mul_nonneg (by rw [he0]; positivity) hL
    linarith
  have hTd1 : (Ttot ws : ℝ) * (1 / (3 * S0)) ≤ 1 := hTd.trans (by linarith)
  have hp := pow_sub_one_le (1 / (3 * S0)) hδ (Ttot ws) hTd1
  calc _ ≤ (x : ℝ) * ((1 + 1 / (3 * S0)) ^ Ttot ws - 1) := ht
    _ ≤ (x : ℝ) * Real.exp (-(e0 * L)) := by
        apply mul_le_mul_of_nonneg_left _ hx0
        linarith
    _ = _ := by ring

theorem padic_Z_le (X T J : ℕ) :
    (((padicNorm 2 ((X : ℚ) * u23 T (-(J : ℤ)))) : ℚ) : ℝ) ≤ 1 / (2 : ℝ) ^ T := by
  rw [padicNorm.mul, pn2]
  have h1 : padicNorm 2 (X : ℚ) ≤ 1 := by exact_mod_cast padicNorm.of_nat (p := 2) X
  have h0 : 0 ≤ padicNorm 2 (X : ℚ) := padicNorm.nonneg _
  have : (2 : ℚ) ^ (-((T : ℕ) : ℤ)) = 1 / 2 ^ T := by rw [zpow_neg, zpow_natCast, one_div]
  rw [this]
  have h2 : padicNorm 2 (X : ℚ) * (1 / 2 ^ T) ≤ 1 / 2 ^ T := by
    have : (0 : ℚ) ≤ 1 / 2 ^ T := by positivity
    nlinarith
  calc (((padicNorm 2 (X : ℚ) * (1 / 2 ^ T) : ℚ)) : ℝ) ≤ ((1 / 2 ^ T : ℚ) : ℝ) :=
        Rat.cast_le.mpr h2
    _ = 1 / (2 : ℝ) ^ T := by push_cast; ring

set_option maxHeartbeats 4000000 in
/-- **`PriceHyp` from `SubspaceHyp`.** -/
theorem priceHyp_of_subspace (hsub : SubspaceHyp) : PriceHyp := by
  classical
  by_contra hP
  unfold PriceHyp at hP
  push_neg at hP
  obtain ⟨K, C, η, ε, hη, hε, hviol⟩ := hP
  choose Lf hLf xf wsf hK hT hx hF hsite hlt using hviol
  -- the ultrafilter and the scale
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hid : Tendsto (fun n : ℕ => n) (F : Filter ℕ) atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  let L : ℕ → ℝ := fun n => (Lf n : ℝ)
  have hL : Tendsto L (F : Filter ℕ) atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.comp hid)
    simp only [Function.comp, L]; exact_mod_cast hLf n
  have hLpos : ∀ᶠ n in (F : Filter ℕ), 0 < L n := hL.eventually (eventually_gt_atTop 0)
  have hL0 : ∀ n, 0 ≤ L n := fun n => Nat.cast_nonneg _
  have hx1 : ∀ n, 1 ≤ xf n := by
    intro n
    have h := hsite n 0 (Nat.zero_le _)
    simp only [Function.iterate_zero, id] at h
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (η * (Lf n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    exact_mod_cast this.trans h
  have hCL0 : ∀ n, 0 < L n → 0 ≤ C := by
    intro n hl
    have := hT n
    have h0 : (0 : ℝ) ≤ (((wsf n).map List.length).sum : ℝ) := Nat.cast_nonneg _
    by_contra hc; push_neg at hc
    have : C * (Lf n : ℝ) < 0 := mul_neg_of_neg_of_pos hc hl
    linarith
  -- the packet count
  obtain ⟨k, -, hk⟩ := Price.exists_eventually_of_finset F (Finset.range (K + 1))
    (fun l n => (wsf n).length = l) (Eventually.of_forall fun n =>
      ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (hK n)), rfl⟩)
  let bcf : Fin k → ℕ → ℕ := fun j n => bc ((wsf n).getD j [])
  obtain ⟨rep, Rp, hrepRp, hrepeq, hinj⟩ := exists_reps F bcf
  -- the data for `shifted`
  let Yp : Fin k → ℕ → ℤ := fun j n => if j ∈ Rp then ((max (bcf j n) 1 : ℕ) : ℤ) else 1
  let Y : Fin (k + 2) → ℕ → ℤ :=
    Fin.cons (fun n => ((max (xf n) 1 : ℕ) : ℤ)) (Fin.cons (fun _ => (1 : ℤ)) Yp)
  have hY0 : ∀ n, Y 0 n = (xf n : ℤ) := fun n => by
    simp only [Y, Fin.cons_zero]; rw [max_eq_left (hx1 n)]
  have hYone : ∀ n, Y (Fin.succ 0) n = 1 := fun n => by simp [Y]
  have hYs : ∀ j n, Y j.succ.succ n = Yp j n := fun j n => by simp [Y]
  have hY1 : ∀ i n, 1 ≤ Y i n := by
    intro i n
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => ?_) i') i
    · rw [hY0]; exact_mod_cast hx1 n
    · rw [hYone]
    · rw [hYs]; simp only [Yp]; split_ifs
      · exact_mod_cast le_max_right _ _
      · exact le_refl _
  let a : Fin k → ℕ → ℤ := fun j n => (tau (wsf n) j : ℤ)
  let b : Fin k → ℕ → ℤ := fun j n => -(jc (wsf n) j : ℤ)
  let idx : Fin k → Fin (k + 2) := fun j => (rep j).succ.succ
  let cc : Fin k → ℚ := fun j => if (∀ᶠ n in (F : Filter ℕ), bcf j n = 0) then 0 else 1
  let Z : ℕ → ℚ := fun n =>
    (shortcut^[Ttot (wsf n)] (xf n) : ℚ) * u23 (Ttot (wsf n)) (-(Jtot (wsf n) : ℤ))
  set A : ℝ := 2 * |C| + 1 with hA
  have hTA : ∀ n, 0 < L n → (Ttot (wsf n) : ℝ) ≤ C * L n ∧ C * L n ≤ |C| * L n ∧
      2 * (Ttot (wsf n) : ℝ) ≤ A * L n := by
    intro n hl
    have h1 : (Ttot (wsf n) : ℝ) ≤ C * L n := hT n
    have h2 : C * L n ≤ |C| * L n := mul_le_mul_of_nonneg_right (le_abs_self C) hl.le
    refine ⟨h1, h2, ?_⟩
    rw [hA]; nlinarith
  have hab : ∀ᶠ n in (F : Filter ℕ), ∀ j, |(a j n : ℝ)| ≤ A * L n ∧ |(b j n : ℝ)| ≤ A * L n := by
    filter_upwards [hLpos] with n hl
    intro j
    obtain ⟨h1, -, h3⟩ := hTA n hl
    have hT0 : (0 : ℝ) ≤ (Ttot (wsf n) : ℝ) := Nat.cast_nonneg _
    have ht : (tau (wsf n) j : ℝ) ≤ Ttot (wsf n) := by exact_mod_cast tau_le _ _
    have hj : (jc (wsf n) j : ℝ) ≤ Ttot (wsf n) := by
      exact_mod_cast (jc_le _ _).trans (Jtot_le _)
    constructor
    · simp only [a]; push_cast; rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith
    · simp only [b]; push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; linarith
  have hYA : ∀ᶠ n in (F : Filter ℕ), ∀ i, (Y i n : ℝ) ≤ Real.exp (A * L n) := by
    filter_upwards [hLpos] with n hl
    obtain ⟨h1, h2, h3⟩ := hTA n hl
    have hT0 : (0 : ℝ) ≤ (Ttot (wsf n) : ℝ) := Nat.cast_nonneg _
    have hAL : 0 ≤ A * L n := by rw [hA]; positivity
    have hone : (1 : ℝ) ≤ Real.exp (A * L n) := Real.one_le_exp hAL
    have l2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have l3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    intro i
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => ?_) i') i
    · rw [hY0]
      have hxn : (xf n : ℝ) ≤ (2 : ℝ) ^ (C * L n) := hx n
      refine (by exact_mod_cast hxn : ((xf n : ℤ) : ℝ) ≤ (2 : ℝ) ^ (C * L n)).trans ?_
      rw [two_rpow_eq]
      apply Real.exp_le_exp.mpr
      have hC0 : 0 ≤ C * L n := by linarith
      have : Real.log 2 * (C * L n) ≤ C * L n := by nlinarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
      linarith
    · rw [hYone]; simpa using hone
    · rw [hYs]; simp only [Yp]
      split_ifs
      · have hb : bcf j n < 3 ^ Ttot (wsf n) :=
          (bc_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (length_getD_le _ _))
        have hm : max (bcf j n) 1 ≤ 3 ^ Ttot (wsf n) :=
          max_le hb.le (Nat.one_le_pow _ _ (by norm_num))
        have hm' : ((max (bcf j n) 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ Ttot (wsf n) := by exact_mod_cast hm
        push_cast at hm' ⊢
        refine hm'.trans ?_
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)]
      · simpa using hone
  have hi0 : Tendsto (fun n => Y 0 n) (F : Filter ℕ) atTop := by
    have hc : 0 < Real.log 2 * η := mul_pos (Real.log_pos one_lt_two) hη
    have : Tendsto (fun n => ((Y 0 n : ℤ) : ℝ)) (F : Filter ℕ) atTop := by
      refine tendsto_atTop_mono (fun n => ?_)
        (Real.tendsto_exp_atTop.comp (hL.const_mul_atTop hc))
      have h := hsite n 0 (Nat.zero_le _)
      simp only [Function.iterate_zero, id] at h
      rw [hY0, Function.comp_apply]
      rw [two_rpow_eq] at h
      push_cast
      calc Real.exp (Real.log 2 * η * L n) = Real.exp (Real.log 2 * (η * (Lf n : ℝ))) := by
            simp only [L]; ring_nf
        _ ≤ _ := h
    exact tendsto_intCast_atTop_iff.mp this
  set ε₀ : ℝ := η * Real.log 2 / 2 with hε₀
  have hε₀ : 0 < ε₀ := by rw [hε₀]; have := Real.log_pos one_lt_two; positivity
  have hCL : ∀ᶠ n in (F : Filter ℕ), C * L n ≤ Real.exp (ε₀ * L n) :=
    hL.eventually (lin_le_exp C ε₀ hε₀)
  -- per-packet facts
  have hper : ∀ j : Fin k, ∀ᶠ n in (F : Filter ℕ),
      (cc j = 0 ∧ bcf j n = 0) ∨ (cc j = 1 ∧ Y (idx j) n = (bcf j n : ℤ) ∧ bcf j n ≠ 0) := by
    intro j
    by_cases h0 : ∀ᶠ n in (F : Filter ℕ), bcf j n = 0
    · filter_upwards [h0] with n hn
      exact Or.inl ⟨by simp only [cc, if_pos h0], hn⟩
    · have hne := Ultrafilter.eventually_not.mpr h0
      filter_upwards [hne, hrepeq j] with n hn hr
      refine Or.inr ⟨by simp only [cc, if_neg h0], ?_, hn⟩
      simp only [idx]
      rw [hYs]
      simp only [Yp, if_pos (hrepRp j)]
      rw [hr, max_eq_left (Nat.one_le_iff_ne_zero.mpr hn)]
  have hper' : ∀ᶠ n in (F : Filter ℕ), ∀ j : Fin k,
      (cc j = 0 ∧ bcf j n = 0) ∨ (cc j = 1 ∧ Y (idx j) n = (bcf j n : ℤ) ∧ bcf j n ≠ 0) :=
    Filter.eventually_all.mpr hper
  have hsmall : ∀ j, cc j ≠ 0 → ∀ᶠ n in (F : Filter ℕ),
      ((u23 (a j n) (b j n) : ℚ) : ℝ) * (Y (idx j) n : ℝ) ≤
        Real.exp (-(ε₀ * L n)) * (Y 0 n : ℝ) := by
    intro j hj
    filter_upwards [hk, hLpos, hper', hCL] with n hkn hl hpn hcl
    rcases hpn j with h | ⟨-, hYe, -⟩
    · exact absurd h.1 hj
    rw [hYe, hY0]
    have hjl : (j : ℕ) < (wsf n).length := by rw [hkn]; exact j.2
    have := small_terms (wsf n) (xf n) (L n) η C hη (hF n) (hsite n) (hT n) hl.le hcl j hjl
    push_cast at this ⊢
    simpa [a, b, bcf] using this
  have hZ : ∀ᶠ n in (F : Filter ℕ),
      Z n = (Y 0 n : ℚ) + ∑ j, cc j * (u23 (a j n) (b j n) * (Y (idx j) n : ℚ)) := by
    filter_upwards [hk, hper'] with n hkn hpn
    have hid := packet_identity (wsf n) (xf n) (hF n)
    simp only [Z]
    rw [hid, hY0, hkn, Finset.sum_range]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hpn j with ⟨hc, hb⟩ | ⟨hc, hYe, -⟩
    · rw [hc, zero_mul]
      have : bc ((wsf n).getD j []) = 0 := hb
      rw [this]; simp
    · rw [hc, one_mul, hYe]
      simp [a, b, bcf]
  have hεA : 0 < ε * Real.log 2 / 2 := by have := Real.log_pos one_lt_two; positivity
  have hmain := Price.shifted hsub F hL a b A hab Y hY1 hYA 0 (Fin.succ 0) hYone hi0 idx cc ε₀
    hε₀ hsmall Z hZ _ hεA
  obtain ⟨n, hn, hkn, hl, hinjn, hreps⟩ := (hmain.and (hk.and (hLpos.and (hinj.and
    (Filter.eventually_all.mpr hrepeq))))).exists
  -- the 2-adic size and the product
  have hZ2 := padic_Z_le (shortcut^[Ttot (wsf n)] (xf n)) (Ttot (wsf n)) (Jtot (wsf n))
  have hprodY : ∏ i, (Y i n : ℝ) =
      (xf n : ℝ) * ((∏ b ∈ ((wsf n).map bc).toFinset, max b 1 : ℕ) : ℝ) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hY0, hYone]
    simp only [hYs]
    rw [offsets_prod (wsf n) hkn rep Rp hrepRp (fun j => hreps j) hinjn]
    push_cast
    rw [one_mul]
    congr 1
    simp only [Yp]
    push_cast
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hprodY] at hn
  have hlt' := hlt n
  set P : ℝ := ((∏ b ∈ ((wsf n).map bc).toFinset, max b 1 : ℕ) : ℝ) with hPdef
  set T := Ttot (wsf n) with hTdef
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) ≤ (xf n : ℝ) := Nat.cast_nonneg _
  have h2T : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  have hEpos : (0 : ℝ) < (2 : ℝ) ^ (ε * (Lf n : ℝ)) := by positivity
  have hlt'' : (xf n : ℝ) * P * (2 : ℝ) ^ (ε * (Lf n : ℝ)) < (2 : ℝ) ^ T := hlt'
  have key : (((padicNorm 2 (Z n)) : ℚ) : ℝ) * ((xf n : ℝ) * P) ≤
      1 / (2 : ℝ) ^ T * ((xf n : ℝ) * P) :=
    mul_le_mul_of_nonneg_right hZ2 (mul_nonneg hx0 hP0)
  have key2 : 1 / (2 : ℝ) ^ T * ((xf n : ℝ) * P) < 1 / (2 : ℝ) ^ (ε * (Lf n : ℝ)) := by
    rw [one_div_mul_eq_div, div_lt_div_iff₀ h2T hEpos, one_mul]
    exact hlt''
  have key3 : 1 / (2 : ℝ) ^ (ε * (Lf n : ℝ)) ≤ Real.exp (-(ε * Real.log 2 / 2 * L n)) := by
    rw [two_rpow_eq, one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hl0 : 0 ≤ L n := hL0 n
    have : 0 ≤ ε * Real.log 2 * L n := by
      have := Real.log_pos one_lt_two; positivity
    simp only [L] at this ⊢
    nlinarith
  linarith

/-- **anton's free-gap theorem, conditional only on `SubspaceHyp`.** -/
theorem free_gap_site_repeat_of_subspace (hsub : SubspaceHyp) (s B d : ℕ) (hd : 1 ≤ d) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin s → List Bool) (σ : ℕ → Fin s) (gap : ℕ → List Bool),
      (∀ a, L ≤ (p a).length ∧ (p a).length ≤ B * L) →
      (∀ i < Hsite s B d, (gap i).length ≤ B * L) →
      (∀ i < Hsite s B d, ∀ v, v <:+ gap i →
        3 ^ v.count true ≤ 2 ^ (v.length + (L - L / d))) →
      (∀ i < Hsite s B d,
        Packet.Follows (gap i ++ p (σ i)) (shortcut^[gtime p σ gap i] X)) →
      ∃ a b, a < b ∧ b ≤ gtime p σ gap (Hsite s B d) ∧ shortcut^[a] X = shortcut^[b] X :=
  free_gap_site_repeat (priceHyp_of_subspace hsub) s B d hd

/-- **Bounded orbit from free-gap decompositions, conditional only on `SubspaceHyp`.** -/
theorem bounded_of_free_gap_of_subspace (hsub : SubspaceHyp) (s B d : ℕ) (hd : 1 ≤ d) (X : ℕ)
    (h : ∀ L0, ∃ L, L0 ≤ L ∧ ∃ (p : Fin s → List Bool) (σ : ℕ → Fin s)
      (gap : ℕ → List Bool),
      (∀ a, L ≤ (p a).length ∧ (p a).length ≤ B * L) ∧
      (∀ i < Hsite s B d, (gap i).length ≤ B * L) ∧
      (∀ i < Hsite s B d, ∀ v, v <:+ gap i →
        3 ^ v.count true ≤ 2 ^ (v.length + (L - L / d))) ∧
      (∀ i < Hsite s B d,
        Packet.Follows (gap i ++ p (σ i)) (shortcut^[gtime p σ gap i] X))) :
    ∃ M, ∀ m, CollatzConjecture.collatzStep^[m] X ≤ M :=
  bounded_of_free_gap (priceHyp_of_subspace hsub) s B d hd X h

end FreeGap
end PacketWindow

end
