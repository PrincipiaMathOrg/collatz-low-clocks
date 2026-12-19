import Mathlib

/- Psi pruning lemma for (3,26) flag merges (findings notes n-4281245d85
sec.1 and n-79442a0c8f sec.2). For pair states (o,o',e,flag) with heights
x = o - p*t and x' = o' - p*t (p = log 2 / log 3), H = 3^x, H' = 3^x', and
step letters a (for o) and b (for o') in {0,1}: x_{t+1} = x_t + a_t - p and
x'_{t+1} = x'_t + b_t - p. The Psi step formula
  Psi_{t+1} - Psi_t = I_t - D_t,
  I_t = 27/H_t if a_t = 0 else 0,   D_t = 1/H'_t if b_t = 0 else 0,
is taken as a hypothesis (its derivation from the e-transitions is paper
in n-79442a0c8f sec.2 and is not re-proved here). Proved here: (1) the
per-step and telescoped D bound D <= c*r + k*log H'_now with
c = (log (3/2))/(2 log 3), k = 1/(2 log 3); (2) the I lower bound
I >= 9*(1 - 2^{-m}) for a non-flag state flag-merging at a dip step,
m = #{a_t = 0 steps up to the dip}; (3) the combined necessary condition
Psi_now <= c*r + k*log H'_now - (flag ? 0 : 9*(1 - 2^{-m})) for a flag
merge within r steps (Psi_end = 0 at a merge). The finite DP enumeration
of n-4281245d85 sec.2 is not formalized. -/

namespace CollatzConjecture.PsiPruning

/-- `p = log 2 / log 3`, the height drift per step. -/
noncomputable def p3 : ℝ := Real.log 2 / Real.log 3

/-- `c = (log (3/2)) / (2 log 3)`. -/
noncomputable def cC : ℝ := Real.log (3 / 2) / (2 * Real.log 3)

/-- `k = 1 / (2 log 3)`. -/
noncomputable def kK : ℝ := 1 / (2 * Real.log 3)

theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem log3_ne : Real.log 3 ≠ 0 := ne_of_gt log3_pos

theorem p3_pos : 0 < p3 := by
  unfold p3
  exact div_pos (Real.log_pos (by norm_num)) log3_pos

theorem p3_lt_one : p3 < 1 := by
  unfold p3
  rw [div_lt_one log3_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem three_rpow_p3 : (3 : ℝ) ^ p3 = 2 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h : Real.log 3 * p3 = Real.log 2 := by
    unfold p3
    field_simp
  rw [h, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem kK_nonneg : 0 ≤ kK := by
  unfold kK
  exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) log3_pos.le)

theorem log32_add_log2 : Real.log (3 / 2 : ℝ) + Real.log 2 = Real.log 3 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

theorem c_add_k_log2 : cC + kK * Real.log 2 = 1 / 2 := by
  have h1 : cC + kK * Real.log 2 = (Real.log (3 / 2) + Real.log 2) / (2 * Real.log 3) := by
    unfold cC kK
    field_simp
  rw [h1, log32_add_log2]
  field_simp

theorem c_eq_k_log32 : cC = kK * Real.log (3 / 2) := by
  unfold cC kK
  field_simp

/-- Per-step D bound (n-4281245d85 sec.1): `D_step <= c + k*(log H'_before -
log H'_after)`. For `b = 1` both sides are `0`; for `b = 0` the right side is
`1/2` and survival after the step (`H'_after > 1`) gives `H'_before > 2`. -/
theorem dstep_le {b : ℕ} {Hb Ha : ℝ} (hb : b = 0 ∨ b = 1) (hHb : 0 < Hb)
    (hrel : Ha = Hb * (3 : ℝ) ^ b / 2) (hsurv : 1 < Ha) :
    (if b = 0 then (1 : ℝ) / Hb else 0)
      ≤ cC + kK * (Real.log Hb - Real.log Ha) := by
  rcases hb with rfl | rfl
  · have hHa : Ha = Hb / 2 := by
      rw [hrel]
      simp
    have hHb2 : (2 : ℝ) < Hb := by
      rw [hHa] at hsurv
      linarith
    have hlog : Real.log Hb - Real.log Ha = Real.log 2 := by
      rw [hHa, Real.log_div (ne_of_gt hHb) (by norm_num)]
      ring
    rw [if_pos rfl, hlog, c_add_k_log2]
    exact one_div_le_one_div_of_le (by norm_num) hHb2.le
  · have hHa : Ha = Hb * (3 / 2 : ℝ) := by
      rw [hrel]
      simp only [pow_one]
      ring
    have hlog : Real.log Hb - Real.log Ha = -Real.log (3 / 2) := by
      rw [hHa, Real.log_mul (ne_of_gt hHb) (by norm_num)]
      ring
    rw [if_neg (by norm_num), hlog]
    have hc := c_eq_k_log32
    linarith

/-- Telescoped D bound over `r` future steps (n-4281245d85 sec.1 item (1),
telescoped form): `D <= c*r + k*(log H'_now - log H'_end)`. -/
theorem d_bound {H' : ℕ → ℝ} {b : ℕ → ℕ} (r : ℕ)
    (hpos : ∀ t, 0 < H' t) (hb : ∀ t, b t = 0 ∨ b t = 1)
    (hrel : ∀ t, H' (t + 1) = H' t * (3 : ℝ) ^ (b t) / 2)
    (hsurv : ∀ t, 1 < H' (t + 1)) :
    (∑ t ∈ Finset.range r, if b t = 0 then (1 : ℝ) / H' t else 0)
      ≤ cC * r + kK * (Real.log (H' 0) - Real.log (H' r)) := by
  have hstep : ∀ t ∈ Finset.range r,
      (if b t = 0 then (1 : ℝ) / H' t else 0)
        ≤ cC + kK * (Real.log (H' t) - Real.log (H' (t + 1))) :=
    fun t _ => dstep_le (hb t) (hpos t) (hrel t) (hsurv t)
  have htel : (∑ t ∈ Finset.range r, (Real.log (H' t) - Real.log (H' (t + 1))))
      = Real.log (H' 0) - Real.log (H' r) := by
    have h := Finset.sum_range_sub (fun t => Real.log (H' t)) r
    have h2 : (∑ t ∈ Finset.range r, (Real.log (H' t) - Real.log (H' (t + 1))))
        = -(∑ t ∈ Finset.range r, (Real.log (H' (t + 1)) - Real.log (H' t))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun t _ => by ring)
    rw [h2, h]
    ring
  calc (∑ t ∈ Finset.range r, if b t = 0 then (1 : ℝ) / H' t else 0)
      ≤ ∑ t ∈ Finset.range r, (cC + kK * (Real.log (H' t) - Real.log (H' (t + 1)))) :=
        Finset.sum_le_sum hstep
    _ = cC * r + kK * (∑ t ∈ Finset.range r,
          (Real.log (H' t) - Real.log (H' (t + 1)))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          ← Finset.mul_sum]
        simp only [nsmul_eq_mul]
        ring
    _ = cC * r + kK * (Real.log (H' 0) - Real.log (H' r)) := by rw [htel]

/-- Item (1) in the form of n-4281245d85 sec.1: `D <= c*r + k*log H'_now`,
using `log H'_end >= 0` from survival. -/
theorem d_bound' {H' : ℕ → ℝ} {b : ℕ → ℕ} (r : ℕ)
    (hpos : ∀ t, 0 < H' t) (hb : ∀ t, b t = 0 ∨ b t = 1)
    (hrel : ∀ t, H' (t + 1) = H' t * (3 : ℝ) ^ (b t) / 2)
    (hsurv : ∀ t, 1 < H' (t + 1)) (hH1 : 1 ≤ H' 0) :
    (∑ t ∈ Finset.range r, if b t = 0 then (1 : ℝ) / H' t else 0)
      ≤ cC * r + kK * Real.log (H' 0) := by
  have h1 := d_bound r hpos hb hrel hsurv
  have hHr : 1 ≤ H' r := by
    cases r with
    | zero => exact hH1
    | succ t => exact (hsurv t).le
  have hlogr : 0 ≤ Real.log (H' r) := Real.log_nonneg hHr
  have h2 : kK * (Real.log (H' 0) - Real.log (H' r)) ≤ kK * Real.log (H' 0) :=
    mul_le_mul_of_nonneg_left (by linarith) kK_nonneg
  linarith

/-- Counting `a = 0` steps in `[s, j]` versus `[s, j)` when `a j = 0`. -/
theorem card_filter_Ico_succ {a : ℕ → ℕ} {s j : ℕ} (hsj : s ≤ j) (haj : a j = 0) :
    ((Finset.Ico s (j + 1)).filter (fun t => a t = 0)).card
      = ((Finset.Ico s j).filter (fun t => a t = 0)).card + 1 := by
  have hset : (Finset.Ico s (j + 1)).filter (fun t => a t = 0)
      = insert j ((Finset.Ico s j).filter (fun t => a t = 0)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases htj : t = j
      · exact Or.inl htj
      · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨hsj, by omega⟩, haj⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp [Finset.mem_Ico]

/-- Height before the `k`-th previous `a = 0` step (n-4281245d85 sec.1
item (2)): if the dip step `j` has `a j = 0` and height-before
`x j <= 1 + p`, then every earlier `a = 0` step `s <= j` has
`x s <= 1 + p * #{t in [s, j] : a t = 0}` (between `s` and the dip there
are only height-increasing `a = 1` steps besides the counted `a = 0`
steps, each contributing `-p` forward, i.e. `+p` backward). -/
theorem height_le_of_dip {x : ℕ → ℝ} {a : ℕ → ℕ} {j s : ℕ} (hsj : s ≤ j)
    (ha : ∀ t, a t = 0 ∨ a t = 1)
    (hx : ∀ t, x (t + 1) = x t + (a t : ℝ) - p3)
    (haj : a j = 0) (hxj : x j ≤ 1 + p3) (has : a s = 0) :
    x s ≤ 1 + p3 * ((Finset.Ico s (j + 1)).filter (fun t => a t = 0)).card := by
  have htel : x j - x s = ∑ t ∈ Finset.Ico s j, ((a t : ℝ) - p3) := by
    have e1 : ∀ n : ℕ, (∑ t ∈ Finset.range n, ((a t : ℝ) - p3))
        = ∑ t ∈ Finset.range n, (x (t + 1) - x t) := by
      intro n
      exact Finset.sum_congr rfl (fun t _ => by rw [hx t]; ring)
    rw [Finset.sum_Ico_eq_sub _ hsj, e1 j, e1 s, Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  have hsum_lb : -p3 * ((Finset.Ico s j).filter (fun t => a t = 0)).card
      ≤ ∑ t ∈ Finset.Ico s j, ((a t : ℝ) - p3) := by
    have hterm : ∀ t ∈ Finset.Ico s j,
        (if a t = 0 then -p3 else (0 : ℝ)) ≤ ((a t : ℝ) - p3) := by
      intro t _
      rcases ha t with h | h <;> simp [h] <;> linarith [p3_pos.le, p3_lt_one.le]
    calc -p3 * ((Finset.Ico s j).filter (fun t => a t = 0)).card
        = ∑ t ∈ Finset.Ico s j, (if a t = 0 then -p3 else (0 : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ Finset.Ico s j, ((a t : ℝ) - p3) := Finset.sum_le_sum hterm
  have hcardR : (((Finset.Ico s (j + 1)).filter (fun t => a t = 0)).card : ℝ)
      = ((Finset.Ico s j).filter (fun t => a t = 0)).card + 1 := by
    have h := card_filter_Ico_succ hsj haj
    exact_mod_cast congrArg Nat.cast h
  rw [hcardR]
  linarith

/-- Term bound (n-4281245d85 sec.1 item (2)): the `a = 0` step `s` before
the dip contributes `I_s = 27 / 3^{x_s} >= 9 / 2^{N_s}` where
`N_s = #{t in [s, j) : a t = 0} + 1`, since `3^{x_s} <= 3^{1 + p*N_s}
= 3 * 2^{N_s}` (using `3^p = 2`). -/
theorem term_ge_of_dip {x : ℕ → ℝ} {a : ℕ → ℕ} {j s : ℕ} (hsj : s ≤ j)
    (ha : ∀ t, a t = 0 ∨ a t = 1)
    (hx : ∀ t, x (t + 1) = x t + (a t : ℝ) - p3)
    (haj : a j = 0) (hxj : x j ≤ 1 + p3) (has : a s = 0) :
    9 * (1 / 2 : ℝ) ^ (((Finset.Ico s j).filter (fun t => a t = 0)).card + 1)
      ≤ 27 / (3 : ℝ) ^ (x s) := by
  have hle := height_le_of_dip hsj ha hx haj hxj has
  set N := ((Finset.Ico s j).filter (fun t => a t = 0)).card + 1 with hN
  have hcardR : (((Finset.Ico s (j + 1)).filter (fun t => a t = 0)).card : ℝ) = N := by
    rw [hN]
    have h := card_filter_Ico_succ hsj haj
    exact_mod_cast congrArg Nat.cast h
  rw [hcardR] at hle
  have hpow : (3 : ℝ) ^ (x s) ≤ 3 * (2 : ℝ) ^ N := by
    have h1 : (3 : ℝ) ^ (x s) ≤ (3 : ℝ) ^ (1 + p3 * (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    have h2 : (3 : ℝ) ^ (1 + p3 * (N : ℝ)) = 3 * (2 : ℝ) ^ N := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), three_rpow_p3,
        Real.rpow_natCast]
    rw [h2] at h1
    exact h1
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (x s) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (27 : ℝ) / (3 * (2 : ℝ) ^ N) ≤ 27 / (3 : ℝ) ^ (x s) :=
    div_le_div_of_nonneg_left (by norm_num) hpos3 hpow
  have h4 : (27 : ℝ) / (3 * (2 : ℝ) ^ N) = 9 * (1 / 2 : ℝ) ^ N := by
    rw [div_pow, one_pow, div_mul_eq_div_div, show (27 : ℝ) / 3 = 9 by norm_num]
    simp only [div_eq_mul_inv, one_mul]
  rw [h4] at h3
  exact h3

/-- Geometric sum over the `a = 0` steps up to the dip: with
`φ(s) = #{t in [s, j) : a t = 0}`, `φ` is a bijection from the `a = 0` steps
`s <= j` onto `range m` (`m` = their number), so
`sum_s 9 * (1/2)^{φ(s)+1} = 9 * (1 - (1/2)^m)`. -/
theorem sum_geometric_of_dip {a : ℕ → ℕ} {j : ℕ} (haj : a j = 0) :
    (∑ s ∈ (Finset.range (j + 1)).filter (fun t => a t = 0),
      (9 : ℝ) * (1 / 2) ^ (((Finset.Ico s j).filter (fun t => a t = 0)).card + 1))
    = 9 * (1 - (1 / 2 : ℝ) ^ (((Finset.range (j + 1)).filter (fun t => a t = 0)).card)) := by
  set A0 := (Finset.range (j + 1)).filter (fun t => a t = 0) with hA0
  set m := A0.card with hm
  set φ : ℕ → ℕ := fun s => ((Finset.Ico s j).filter (fun t => a t = 0)).card with hφ
  have hmem : ∀ s ∈ A0, s ≤ j ∧ a s = 0 := by
    intro s hs
    rw [hA0] at hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs
    exact ⟨by have h3 := Finset.mem_range.mp h1; omega, h2⟩
  have hinj : Set.InjOn φ A0 := by
    intro s1 hs1 s2 hs2 hEq
    obtain ⟨hs1j, ha1⟩ := hmem s1 hs1
    obtain ⟨hs2j, ha2⟩ := hmem s2 hs2
    have hlt_of : ∀ {u v : ℕ}, u < v → v ≤ j → a u = 0 → φ v < φ u := by
      intro u v huv hvj hau
      have hss : (Finset.Ico v j).filter (fun t => a t = 0)
          ⊂ (Finset.Ico u j).filter (fun t => a t = 0) := by
        refine ⟨Finset.filter_subset_filter _
          (Finset.Ico_subset_Ico_left huv.le), ?_⟩
        intro hsup
        have hmemu : u ∈ (Finset.Ico u j).filter (fun t => a t = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_refl u, by omega⟩, hau⟩
        have hmemv := hsup hmemu
        have h4 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmemv).1).1
        omega
      exact Finset.card_lt_card hss
    rcases lt_trichotomy s1 s2 with h | h | h
    · have h5 := hlt_of h hs2j ha1
      omega
    · exact h
    · have h5 := hlt_of h hs1j ha2
      omega
  have himage : A0.image φ = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hsj, -⟩ := hmem s hs
      rw [Finset.mem_range]
      have hss : (Finset.Ico s j).filter (fun t => a t = 0) ⊂ A0 := by
        refine ⟨?_, ?_⟩
        · intro t ht
          obtain ⟨htI, htP⟩ := Finset.mem_filter.mp ht
          rw [hA0]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            have h2 := (Finset.mem_Ico.mp htI).2; omega), htP⟩
        · intro hsup
          have hjA : j ∈ A0 := by
            rw [hA0]
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haj⟩
          have hjI := hsup hjA
          have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hjI).1).2
          omega
      have h6 := Finset.card_lt_card hss
      rw [hm]
      exact h6
    · have hc1 : (A0.image φ).card = m := by
        rw [Finset.card_image_of_injOn hinj, hm]
      have hc2 : (Finset.range m).card = m := Finset.card_range m
      omega
  have hgeom : (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) = 2 * (1 - (1 / 2) ^ m) := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    field_simp
    ring
  calc (∑ s ∈ A0, (9 : ℝ) * (1 / 2) ^ (φ s + 1))
      = 9 * (∑ s ∈ A0, (1 / 2) ^ (φ s + 1)) := by rw [← Finset.mul_sum]
    _ = 9 * ((1 / 2) * (∑ s ∈ A0, (1 / 2) ^ (φ s))) := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s _ => by rw [pow_succ]; ring)
    _ = 9 * ((1 / 2) * (∑ k ∈ Finset.range m, (1 / 2) ^ k)) := by
        rw [← himage, Finset.sum_image hinj]
    _ = 9 * (1 - (1 / 2 : ℝ) ^ m) := by rw [hgeom]; ring

/-- Item (2) assembled: a non-flag state whose future segment (length `r`)
contains a dip step `j < r` has total `I >= 9 * (1 - 2^{-m})`,
`m = #{a = 0 steps up to the dip}`. -/
theorem i_ge_of_dip {x : ℕ → ℝ} {a : ℕ → ℕ} {j r : ℕ} (hjr : j < r)
    (ha : ∀ t, a t = 0 ∨ a t = 1)
    (hx : ∀ t, x (t + 1) = x t + (a t : ℝ) - p3)
    (haj : a j = 0) (hxj : x j ≤ 1 + p3) :
    9 * (1 - (1 / 2 : ℝ) ^ (((Finset.range (j + 1)).filter (fun t => a t = 0)).card))
      ≤ ∑ t ∈ Finset.range r, (if a t = 0 then 27 / (3 : ℝ) ^ (x t) else 0) := by
  have hgeom := sum_geometric_of_dip haj
  rw [← hgeom]
  have h1 : (∑ s ∈ (Finset.range (j + 1)).filter (fun t => a t = 0),
        (9 : ℝ) * (1 / 2) ^ (((Finset.Ico s j).filter (fun t => a t = 0)).card + 1))
      ≤ ∑ s ∈ (Finset.range (j + 1)).filter (fun t => a t = 0),
        (if a s = 0 then 27 / (3 : ℝ) ^ (x s) else 0) := by
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨h1s, h2s⟩ := Finset.mem_filter.mp hs
    have hsj : s ≤ j := by
      have h3 := Finset.mem_range.mp h1s
      omega
    rw [if_pos h2s]
    exact term_ge_of_dip hsj ha hx haj hxj h2s
  have h2 : (∑ s ∈ (Finset.range (j + 1)).filter (fun t => a t = 0),
        (if a s = 0 then 27 / (3 : ℝ) ^ (x s) else 0))
      ≤ ∑ t ∈ Finset.range r, (if a t = 0 then 27 / (3 : ℝ) ^ (x t) else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      obtain ⟨h1t, -⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_range.mpr (by
        have h3 := Finset.mem_range.mp h1t
        omega)
    · intro t _ _
      by_cases ht0 : a t = 0
      · rw [if_pos ht0]
        positivity
      · simp [ht0]
  exact le_trans h1 h2

/-- Abstract combination (item (3)): if `Psi_r = 0` at a merge and
`Psi_{t+1} - Psi_t = I_t - D_t` on the segment, then `Psi_now = D - I`, so
`Psi_now <= c*r + k*log H0 - bound` whenever `D <= c*r + k*log H0` and
`bound <= I`. -/
theorem psi_le {Psi I D : ℕ → ℝ} {r : ℕ} {H0 bound : ℝ}
    (hstep : ∀ t < r, Psi (t + 1) - Psi t = I t - D t) (hmerge : Psi r = 0)
    (hD : (∑ t ∈ Finset.range r, D t) ≤ cC * r + kK * Real.log H0)
    (hI : bound ≤ ∑ t ∈ Finset.range r, I t) :
    Psi 0 ≤ cC * r + kK * Real.log H0 - bound := by
  have htel : Psi r - Psi 0
      = (∑ t ∈ Finset.range r, I t) - (∑ t ∈ Finset.range r, D t) := by
    have h1 : (∑ t ∈ Finset.range r, (I t - D t))
        = ∑ t ∈ Finset.range r, (Psi (t + 1) - Psi t) :=
      Finset.sum_congr rfl (fun t ht => (hstep t (Finset.mem_range.mp ht)).symm)
    rw [← Finset.sum_sub_distrib, h1, Finset.sum_range_sub]
  rw [hmerge] at htel
  linarith

/-- Height relation for the `b`-chain: `H'_{t+1} = H'_t * 3^{b_t} / 2`. -/
theorem hrel_of_hx' {x' : ℕ → ℝ} {b : ℕ → ℕ}
    (hx' : ∀ t, x' (t + 1) = x' t + (b t : ℝ) - p3) (t : ℕ) :
    (3 : ℝ) ^ (x' (t + 1)) = (3 : ℝ) ^ (x' t) * (3 : ℝ) ^ (b t) / 2 := by
  rw [hx' t, Real.rpow_sub (by norm_num : (0 : ℝ) < 3),
    Real.rpow_add (by norm_num : (0 : ℝ) < 3), three_rpow_p3, Real.rpow_natCast]

/-- Item (3), flag case: a flag state that flags-merges within `r` steps
(`Psi_r = 0`) satisfies `Psi_now <= c*r + k*log H'_now` (using only
`I >= 0`). -/
theorem psi_pruning_flag {x x' : ℕ → ℝ} {a b : ℕ → ℕ} {Psi : ℕ → ℝ} {r : ℕ}
    (hb : ∀ t, b t = 0 ∨ b t = 1)
    (hx' : ∀ t, x' (t + 1) = x' t + (b t : ℝ) - p3)
    (hsurv' : ∀ t, 1 < (3 : ℝ) ^ (x' (t + 1))) (hH'0 : 1 ≤ (3 : ℝ) ^ (x' 0))
    (hstep : ∀ t < r, Psi (t + 1) - Psi t
      = (if a t = 0 then 27 / (3 : ℝ) ^ (x t) else 0)
        - (if b t = 0 then 1 / (3 : ℝ) ^ (x' t) else 0))
    (hmerge : Psi r = 0) :
    Psi 0 ≤ cC * r + kK * Real.log ((3 : ℝ) ^ (x' 0)) := by
  have hD := d_bound' (H' := fun t => (3 : ℝ) ^ (x' t)) (b := b) r
    (fun t => Real.rpow_pos_of_pos (by norm_num) _) hb
    (fun t => hrel_of_hx' hx' t) hsurv' hH'0
  have hI : (0 : ℝ)
      ≤ ∑ t ∈ Finset.range r, (if a t = 0 then 27 / (3 : ℝ) ^ (x t) else 0) := by
    apply Finset.sum_nonneg
    intro t _
    by_cases ht0 : a t = 0
    · rw [if_pos ht0]
      positivity
    · simp [ht0]
  have h := psi_le (I := fun t => if a t = 0 then 27 / (3 : ℝ) ^ (x t) else 0)
    (D := fun t => if b t = 0 then 1 / (3 : ℝ) ^ (x' t) else 0)
    (H0 := (3 : ℝ) ^ (x' 0)) (bound := 0) hstep hmerge hD hI
  simpa using h

/-- Item (3), non-flag case (n-4281245d85 sec.1): a non-flag state that
flag-merges within `r` steps, with first dip at step `j < r`, satisfies
`Psi_now <= c*r + k*log H'_now - 9*(1 - 2^{-m})`,
`m = #{a = 0 steps up to the dip}`. -/
theorem psi_pruning_nonflag {x x' : ℕ → ℝ} {a b : ℕ → ℕ} {Psi : ℕ → ℝ} {r j : ℕ}
    (ha : ∀ t, a t = 0 ∨ a t = 1) (hb : ∀ t, b t = 0 ∨ b t = 1)
    (hx : ∀ t, x (t + 1) = x t + (a t : ℝ) - p3)
    (hx' : ∀ t, x' (t + 1) = x' t + (b t : ℝ) - p3)
    (hsurv' : ∀ t, 1 < (3 : ℝ) ^ (x' (t + 1))) (hH'0 : 1 ≤ (3 : ℝ) ^ (x' 0))
    (hstep : ∀ t < r, Psi (t + 1) - Psi t
      = (if a t = 0 then 27 / (3 : ℝ) ^ (x t) else 0)
        - (if b t = 0 then 1 / (3 : ℝ) ^ (x' t) else 0))
    (hmerge : Psi r = 0)
    (hjr : j < r) (haj : a j = 0) (hxj : x j ≤ 1 + p3) :
    Psi 0 ≤ cC * r + kK * Real.log ((3 : ℝ) ^ (x' 0))
      - 9 * (1 - (1 / 2 : ℝ) ^ (((Finset.range (j + 1)).filter (fun t => a t = 0)).card)) := by
  have hD := d_bound' (H' := fun t => (3 : ℝ) ^ (x' t)) (b := b) r
    (fun t => Real.rpow_pos_of_pos (by norm_num) _) hb
    (fun t => hrel_of_hx' hx' t) hsurv' hH'0
  have hI := i_ge_of_dip hjr ha hx haj hxj
  exact psi_le hstep hmerge hD hI

end CollatzConjecture.PsiPruning
