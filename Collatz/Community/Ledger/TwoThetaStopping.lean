import Mathlib

/- Two-theta option-sum factor + stopping lemma
(delegate lean-aea4555b9110, thinking-k n-ac08694895).
Arithmetic core only: F_A, F_D < 1 at (theta,rho) =
(4/3,5) and (11/6,35/4) via exact rational enclosures
of x = (1/3)(3/2)^theta and z = 2^(-theta), plus the
abstract antichain stopping lemma on a finite-branching
path tree. Cylinder/delta/Below/cap and the peak-tail
density bound are NOT claimed; nothing here establishes
the tail bound in Lean. Draft lean-a 2026-12-18. -/

namespace TwoThetaStopping

noncomputable def xOf (θ : ℝ) : ℝ := (1 / 3) * (3 / 2 : ℝ) ^ θ

noncomputable def sOf (θ : ℝ) (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(d : ℝ) * θ) * (xOf θ / (1 - xOf θ))

noncomputable def fA (θ ρ : ℝ) : ℝ :=
  (ρ + 1) / ρ * (sOf θ 1 + sOf θ 2 + sOf θ 3)
    + (16 : ℝ) ^ (-θ) / ρ

noncomputable def fD (θ ρ : ℝ) : ℝ :=
  (ρ + 1) * sOf θ 4 + ρ * (4 : ℝ) ^ (-θ)

theorem xOf_pos (θ : ℝ) : 0 < xOf θ := by
  unfold xOf
  positivity

/-- Generic factor bound from rational enclosures
`xOf θ ≤ xu < 1` and `2^(-θ) ≤ zu`. -/
theorem factor_lt_one_of_bounds {θ ρ xu zu : ℝ}
    (hρ : 0 < ρ) (hx : xOf θ ≤ xu) (hxu : xu < 1)
    (hz : (2 : ℝ) ^ (-θ) ≤ zu)
    (hFA : (ρ + 1) / ρ * ((zu + zu ^ 2 + zu ^ 3)
        * (xu / (1 - xu))) + zu ^ 4 / ρ < 1)
    (hFD : (ρ + 1) * (zu ^ 4 * (xu / (1 - xu)))
        + ρ * zu ^ 2 < 1) :
    fA θ ρ < 1 ∧ fD θ ρ < 1 := by
  set X := xOf θ with hXdef
  set Z := (2 : ℝ) ^ (-θ) with hZdef
  have hX : 0 < X := xOf_pos θ
  have hZ : 0 < Z := by
    rw [hZdef]; positivity
  have hzu : 0 ≤ zu := le_trans hZ.le hz
  have h1X : (0 : ℝ) < 1 - X := by linarith
  have h1xu : (0 : ℝ) < 1 - xu := by linarith
  have hdiv : X / (1 - X) ≤ xu / (1 - xu) := by
    rw [div_le_iff₀ h1X, div_mul_eq_mul_div, le_div_iff₀ h1xu]
    nlinarith [hx]
  have hdivnn : 0 ≤ X / (1 - X) :=
    div_nonneg hX.le h1X.le
  have hzpow : ∀ d : ℕ,
      (2 : ℝ) ^ (-(d : ℝ) * θ) = Z ^ d := by
    intro d
    rw [hZdef, ← Real.rpow_natCast, ← Real.rpow_mul
      (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have h16 : (16 : ℝ) ^ (-θ) = Z ^ 4 := by
    have e : (16 : ℝ) = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_num
    rw [e, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      hZdef, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have h4 : (4 : ℝ) ^ (-θ) = Z ^ 2 := by
    have e : (4 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_num
    rw [e, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      hZdef, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hs : ∀ d : ℕ,
      sOf θ d = Z ^ d * (X / (1 - X)) := by
    intro d
    unfold sOf
    rw [hzpow d]
  have hZ2 : Z ^ 2 ≤ zu ^ 2 :=
    pow_le_pow_left₀ hZ.le hz 2
  have hZ3 : Z ^ 3 ≤ zu ^ 3 :=
    pow_le_pow_left₀ hZ.le hz 3
  have hZ4 : Z ^ 4 ≤ zu ^ 4 :=
    pow_le_pow_left₀ hZ.le hz 4
  constructor
  · have hle : fA θ ρ ≤ (ρ + 1) / ρ
        * ((zu + zu ^ 2 + zu ^ 3) * (xu / (1 - xu)))
        + zu ^ 4 / ρ := by
      unfold fA
      rw [hs 1, hs 2, hs 3, h16]
      have hsum : Z ^ 1 * (X / (1 - X))
            + Z ^ 2 * (X / (1 - X))
            + Z ^ 3 * (X / (1 - X))
          = (Z + Z ^ 2 + Z ^ 3) * (X / (1 - X)) := by
        ring
      rw [hsum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ _
        · apply mul_le_mul _ hdiv hdivnn _
          · linarith [hz, hZ2, hZ3]
          · positivity
        · exact div_nonneg (by linarith) hρ.le
      · have hmul := mul_le_mul_of_nonneg_right hZ4
          (inv_nonneg.mpr hρ.le)
        simpa [div_eq_mul_inv] using hmul
    exact lt_of_le_of_lt hle hFA
  · have hle : fD θ ρ ≤ (ρ + 1)
        * (zu ^ 4 * (xu / (1 - xu))) + ρ * zu ^ 2 := by
      unfold fD
      rw [hs 4, h4]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul hZ4 hdiv hdivnn
          (pow_nonneg hzu 4)
      · exact mul_le_mul_of_nonneg_left hZ2 hρ.le
    exact lt_of_le_of_lt hle hFD

/-- Power identity for `xOf` at rational theta:
`(xOf θ)^n = (1/3)^n * (3/2)^(n*θ)` in the two cases
used below, proved directly per case. -/
theorem xOf_pow_three : (xOf (4 / 3)) ^ 3 = 3 / 16 := by
  have h : ((3 / 2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3
      = (3 / 2 : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ)
        by norm_num, Real.rpow_natCast]
  unfold xOf
  rw [mul_pow, h]
  norm_num

theorem xOf_pow_six :
    (xOf (11 / 6)) ^ 6 = (1 / 729) * (3 / 2 : ℝ) ^ 11 := by
  have h : ((3 / 2 : ℝ) ^ (11 / 6 : ℝ)) ^ 6
      = (3 / 2 : ℝ) ^ 11 := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      show (11 / 6 : ℝ) * ((6 : ℕ) : ℝ) = ((11 : ℕ) : ℝ)
        by norm_num, Real.rpow_natCast]
  unfold xOf
  rw [mul_pow, h]
  norm_num

theorem z_pow_three :
    ((2 : ℝ) ^ (-(4 / 3 : ℝ))) ^ 3 = 1 / 16 := by
  rw [← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (-(4 / 3 : ℝ)) * ((3 : ℕ) : ℝ)
      = -(((4 : ℕ) : ℝ)) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast]
  norm_num

theorem z_pow_six :
    ((2 : ℝ) ^ (-(11 / 6 : ℝ))) ^ 6 = 1 / 2048 := by
  rw [← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (-(11 / 6 : ℝ)) * ((6 : ℕ) : ℝ)
      = -(((11 : ℕ) : ℝ)) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast]
  norm_num

theorem lt_of_pow_lt {a b : ℝ} {n : ℕ} (hb : 0 ≤ b)
    (h : a ^ n < b ^ n) : a < b := by
  by_contra hc
  push_neg at hc
  exact not_lt.mpr (pow_le_pow_left₀ hb hc n) h

/-- First theta: `F_A(4/3,5) < 1` and `F_D(4/3,5) < 1`
as reals (paper values 0.99566, 0.98663). -/
theorem factor_43 : fA (4 / 3) 5 < 1 ∧ fD (4 / 3) 5 < 1 := by
  apply factor_lt_one_of_bounds (by norm_num)
    (xu := 5724 / 10000) (zu := 3969 / 10000)
  · apply le_of_lt
    apply lt_of_pow_lt (n := 3) (by norm_num)
    rw [xOf_pow_three]
    norm_num
  · norm_num
  · apply le_of_lt
    apply lt_of_pow_lt (n := 3) (by norm_num)
    rw [z_pow_three]
    norm_num
  · norm_num
  · norm_num

/-- Second theta: `F_A(11/6,35/4) < 1` and
`F_D(11/6,35/4) < 1` as reals (paper values at
rho = 35/4: 0.99720, 0.83076; n-ac08694895 used
rho = 10, the delegate specifies 35/4). -/
theorem factor_116 :
    fA (11 / 6) (35 / 4) < 1 ∧ fD (11 / 6) (35 / 4) < 1 := by
  apply factor_lt_one_of_bounds (by norm_num)
    (xu := 7010 / 10000) (zu := 2807 / 10000)
  · apply le_of_lt
    apply lt_of_pow_lt (n := 6) (by norm_num)
    rw [xOf_pow_six]
    norm_num
  · norm_num
  · apply le_of_lt
    apply lt_of_pow_lt (n := 6) (by norm_num)
    rw [z_pow_six]
    norm_num
  · norm_num
  · norm_num

/-- Stopping lemma, depth-bounded form. Nodes are paths
in a `k`-branching tree (root `[]`, children `p ++ [i]`);
weights are nonnegative and children sum to at most the
parent weight; then any antichain (stopped leaf set: no
element a prefix of another) has total weight at most
the root weight. -/
theorem stopping_aux : ∀ (N k : ℕ)
    (w : List (Fin k) → ℝ),
    (∀ p, 0 ≤ w p) →
    (∀ p, ∑ i, w (p ++ [i]) ≤ w p) →
    ∀ S : Finset (List (Fin k)),
    (∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) →
    (∀ p ∈ S, p.length ≤ N) →
    ∑ p ∈ S, w p ≤ w [] := by
  intro N
  induction N with
  | zero =>
      intro k w hw _ S _ hlen
      have hsub : S ⊆ {[]} := by
        intro p hp
        have h0 : p.length = 0 :=
          Nat.eq_zero_of_le_zero (hlen p hp)
        cases p with
        | nil => simp
        | cons a t => simp at h0
      calc ∑ p ∈ S, w p ≤ ∑ p ∈ ({[]} :
              Finset (List (Fin k))), w p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun i _ _ => hw i)
        _ = w [] := by simp
  | succ N ih =>
      intro k w hw hchild S hanti hlen
      by_cases hroot : ([] : List (Fin k)) ∈ S
      · have hSeq : S = {[]} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hroot, fun q hq => ?_⟩
          exact (hanti [] hroot q hq
            List.nil_prefix).symm
        simp [hSeq]
      · by_cases hk : k = 0
        · have hsub : S ⊆ {[]} := by
            intro p hp
            cases p with
            | nil => simp
            | cons a t =>
                have ha := a.2
                omega
          calc ∑ p ∈ S, w p ≤ ∑ p ∈ ({[]} :
                  Finset (List (Fin k))), w p :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun i _ _ => hw i)
            _ = w [] := by simp
        · obtain ⟨d⟩ : Nonempty (Fin k) :=
            ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
          set g : List (Fin k) → Fin k :=
            fun p => p.head?.getD d with hgdef
          have hfiber : ∀ i : Fin k,
              ∑ p ∈ S.filter (fun p => g p = i), w p
                ≤ w [i] := by
            intro i
            have hkey : ∀ p ∈ S.filter
                (fun p => g p = i),
                p = i :: p.tail ∧ p.tail.length ≤ N := by
              intro p hp
              rw [Finset.mem_filter] at hp
              obtain ⟨hpS, hgp⟩ := hp
              cases p with
              | nil => exact absurd hpS hroot
              | cons a t =>
                  have hai : a = i := by
                    simpa [hgdef] using hgp
                  refine ⟨by rw [hai]; simp, ?_⟩
                  have h := hlen (a :: t) hpS
                  simp at h ⊢
                  omega
            have hsum_eq :
                ∑ p ∈ S.filter (fun p => g p = i), w p
                  = ∑ q ∈ (S.filter
                      (fun p => g p = i)).image List.tail,
                      w (i :: q) := by
              rw [Finset.sum_image]
              · apply Finset.sum_congr rfl
                intro p hp
                have h1 := (hkey p hp).1
                conv_lhs => rw [h1]
              · intro p hp q hq htail
                rw [(hkey p hp).1, (hkey q hq).1, htail]
            rw [hsum_eq]
            have hbound := ih k (fun q => w (i :: q))
              (fun q => hw (i :: q))
              (by
                intro q
                have h := hchild (i :: q)
                refine le_trans ?_ h
                apply Finset.sum_le_sum
                intro j _
                have e : i :: (q ++ [j])
                    = (i :: q) ++ [j] := by simp
                rw [e])
              ((S.filter (fun p => g p = i)).image
                List.tail)
              (by
                intro q1 hq1 q2 hq2 hpre
                rw [Finset.mem_image] at hq1 hq2
                obtain ⟨p1, hp1, rfl⟩ := hq1
                obtain ⟨p2, hp2, rfl⟩ := hq2
                have e1 := (hkey p1 hp1).1
                have e2 := (hkey p2 hp2).1
                have hpre' : p1 <+: p2 := by
                  obtain ⟨t, ht⟩ := hpre
                  refine ⟨t, ?_⟩
                  rw [e1, e2]
                  simp [ht]
                have hp12 : p1 = p2 :=
                  hanti p1 (Finset.mem_filter.mp hp1).1
                    p2 (Finset.mem_filter.mp hp2).1 hpre'
                rw [hp12])
              (by
                intro q hq
                rw [Finset.mem_image] at hq
                obtain ⟨p, hp, rfl⟩ := hq
                exact (hkey p hp).2)
            simpa using hbound
          calc ∑ p ∈ S, w p
              = ∑ i, ∑ p ∈ S.filter
                  (fun p => g p = i), w p := by
                rw [Finset.sum_fiberwise_of_maps_to]
                intro p _
                exact Finset.mem_univ (g p)
            _ ≤ ∑ i, w [i] :=
                Finset.sum_le_sum fun i _ => hfiber i
            _ ≤ w [] := by
                have h := hchild []
                simpa using h

/-- Stopping lemma: finite rooted `k`-branching tree,
node weights `w ≥ 0`, children weight sum at most the
node weight at every node; then the sum over any
stopped leaf set (antichain: no ancestor of another)
is at most `w` at the root. -/
theorem stopping_lemma {k : ℕ} (w : List (Fin k) → ℝ)
    (hw : ∀ p, 0 ≤ w p)
    (hchild : ∀ p, ∑ i, w (p ++ [i]) ≤ w p)
    (S : Finset (List (Fin k)))
    (hanti : ∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) :
    ∑ p ∈ S, w p ≤ w [] :=
  stopping_aux (S.sup List.length) k w hw hchild S hanti
    (fun p hp => Finset.le_sup hp)

end TwoThetaStopping
