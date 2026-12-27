import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseFiveOrders
import Collatz.Community.Ledger.QBCdeaCombined

/-!
# Q(B) max-over-`s` CDEA elimination, with the beta identification

Part `lean-a00ef2e973bd`. The step model is `SharpFourPhaseSeq.qstep`:
`A : v ↦ (v-2)/2`, `C : v ↦ (v+c)/2`, `D : v ↦ (3v+c)/2`, `E : v ↦ (3v-2)/2`,
and `qbeta c l` runs the word `l` from `v = 0`. The block orders are the
`SharpFourPhaseFiveOrders` abbreviations: `o1 = ACDE`, `o2 = CDEA`, `o3 = DEAC`,
`o4 = EACD` (arguments are the counts of `A, C, D, E`).

This file discharges the caller hypotheses of `QBCdeaCombined`:

* `acde_sub_cdea`: `ACDE - CDEA = diffA` (all counts);
* `deac_sub_cdea`: `DEAC - CDEA = diffD` (all counts);
* `acdeTop_sub_cdea`: the extreme member `ACDE(s+a)` of the same `(r, k, δ)` family
  minus `CDEA(s)` is `diffM` (when `a ≤ d`).

**Main theorem** (`cdea_le_max_over_s`): for `δ ≤ 1`, `s ≤ r`, `s ≤ k` and
`thr δ ≤ c < 2` with `thr 0 = 32/117`, `thr 1 = 4886/30501`,
`β(C^(s+δ) D^(k-s) E^s A^(r-s))` is at most `β` of one of `ACDE(s')`, `DEAC(s')`,
`EACD(s')` for some `s' ≤ min r k`. The witness is `s' = s` or `s' = r`.

Scope: abstract step model only. Q(B), ChartAsk and the Collatz statements are NOT
established here.
-/

namespace CollatzConjecture.QBCdeaMaxOverSFinal

open SharpFourPhaseSeq SharpFourPhaseFiveOrders
open CollatzConjecture.QBCdeaMaxOverS CollatzConjecture.QBCdeaCombined

/-- Closed form of the four block orders used here. -/
theorem qbeta_o_closed (c : ℝ) (a g d e : ℕ) :
    qbeta c (o1 a g d e) = ((((1 - (1/2:ℝ)^a) * (-2)) * (1/2:ℝ)^g + (1 - (1/2:ℝ)^g) * c)
        * (3/2:ℝ)^d + (1 - (3/2:ℝ)^d) * (-c)) * (3/2:ℝ)^e + (1 - (3/2:ℝ)^e) * 2 ∧
    qbeta c (o2 a g d e) = ((((1 - (1/2:ℝ)^g) * c) * (3/2:ℝ)^d + (1 - (3/2:ℝ)^d) * (-c))
        * (3/2:ℝ)^e + (1 - (3/2:ℝ)^e) * 2) * (1/2:ℝ)^a + (1 - (1/2:ℝ)^a) * (-2) ∧
    qbeta c (o3 a g d e) = ((((1 - (3/2:ℝ)^d) * (-c)) * (3/2:ℝ)^e + (1 - (3/2:ℝ)^e) * 2)
        * (1/2:ℝ)^a + (1 - (1/2:ℝ)^a) * (-2)) * (1/2:ℝ)^g + (1 - (1/2:ℝ)^g) * c ∧
    qbeta c (o4 a g d e) = ((((1 - (3/2:ℝ)^e) * 2) * (1/2:ℝ)^a + (1 - (1/2:ℝ)^a) * (-2))
        * (1/2:ℝ)^g + (1 - (1/2:ℝ)^g) * c) * (3/2:ℝ)^d + (1 - (3/2:ℝ)^d) * (-c) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [o1, o2, o3, o4, SharpFourPhaseFiveOrders.qbeta_append, qbeta_blk, slope_append, slope_blk, mult, fix]
    ring

/-- `ACDE - CDEA = diffA`, same counts. -/
theorem acde_sub_cdea (c : ℝ) (a g d e : ℕ) :
    qbeta c (o1 a g d e) - qbeta c (o2 a g d e)
      = diffA c (c + 2) ((1/2:ℝ)^a) ((1/2:ℝ)^g) ((3/2:ℝ)^d) ((3/2:ℝ)^e) := by
  obtain ⟨h1, h2, -, -⟩ := qbeta_o_closed c a g d e
  rw [h1, h2, diffA]; ring

/-- `DEAC - CDEA = diffD`, same counts. -/
theorem deac_sub_cdea (c : ℝ) (a g d e : ℕ) :
    qbeta c (o3 a g d e) - qbeta c (o2 a g d e)
      = diffD c (c + 2) ((1/2:ℝ)^a) ((1/2:ℝ)^g) ((3/2:ℝ)^d) ((3/2:ℝ)^e) := by
  obtain ⟨-, h2, h3, -⟩ := qbeta_o_closed c a g d e
  rw [h3, h2, diffD]; ring

/-- The top member of the family: `ACDE` with no `A`, i.e. counts `(0, g+a, t, e+a)`,
minus `CDEA` with counts `(a, g, a+t, e)` is `diffM`. Independent of `g`. -/
theorem acdeTop_sub_cdea (c : ℝ) (a g t e : ℕ) :
    qbeta c (o1 0 (g + a) t (e + a)) - qbeta c (o2 a g (a + t) e)
      = diffM c (c + 2) ((1/2:ℝ)^a) ((3/2:ℝ)^e) ((3/2:ℝ)^(a + t)) a := by
  obtain ⟨h1, -, -, -⟩ := qbeta_o_closed c 0 (g + a) t (e + a)
  obtain ⟨-, h2, -, -⟩ := qbeta_o_closed c a g (a + t) e
  rw [h1, h2, diffM]
  simp only [pow_add, pow_zero]
  ring

/-- If `a > d` the same-`s` partners suffice: `X U V Y ≤ 1`. -/
theorem max_diff_nonneg_of_lt (c : ℝ) (hc : -2 ≤ c) {a d s δ : ℕ} (had : d < a) :
    0 ≤ max (diffA c (c + 2) ((1/2:ℝ)^a) ((1/2:ℝ)^(s + δ)) ((3/2:ℝ)^d) ((3/2:ℝ)^s))
      (diffD c (c + 2) ((1/2:ℝ)^a) ((1/2:ℝ)^(s + δ)) ((3/2:ℝ)^d) ((3/2:ℝ)^s)) := by
  rcases Nat.eq_zero_or_pos (s + δ) with h0 | h0
  · rw [h0]; simp [diffD]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt had
    apply max_diff_nonneg_of_prod_le_one (by linarith) (by positivity)
    · exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    · exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    · have e1 : (1/2:ℝ)^(d + t + 1) * (3/2:ℝ)^d * (3/2:ℝ)^s * (1/2:ℝ)^(s + δ)
          = ((3/4:ℝ)^d * (1/2:ℝ)^(t + 1)) * ((3/4:ℝ)^s * (1/2:ℝ)^δ) := by
        rw [show (3/4:ℝ) = 1/2 * (3/2) by norm_num, mul_pow, mul_pow]
        simp only [pow_add]; ring
      rw [e1]
      have k1 : (3/4:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have k2 : (1/2:ℝ)^(t+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have k3 : (3/4:ℝ)^s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have k4 : (1/2:ℝ)^δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have q1 : (3/4:ℝ)^d * (1/2:ℝ)^(t+1) ≤ 1 :=
        (mul_le_mul k1 k2 (by positivity) (by norm_num)).trans (by norm_num)
      have q2 : (3/4:ℝ)^s * (1/2:ℝ)^δ ≤ 1 :=
        (mul_le_mul k3 k4 (by positivity) (by norm_num)).trans (by norm_num)
      exact (mul_le_mul q1 q2 (by positivity) (by norm_num)).trans (by norm_num)

/-- The partner set of the `(r, k, δ)` family at parameter `s'`. -/
noncomputable def partners (c : ℝ) (r k δ s' : ℕ) : ℝ :=
  max (max (qbeta c (o1 (r - s') (s' + δ) (k - s') s'))
    (qbeta c (o3 (r - s') (s' + δ) (k - s') s'))) (qbeta c (o4 (r - s') (s' + δ) (k - s') s'))

/-- Reduction: once the combined diff inequality holds (needed only when `a ≤ d`),
CDEA(s) is beaten by a partner at `s' = s` or `s' = r`. -/
theorem exists_partner_of_diffs {c : ℝ} (hc : -2 ≤ c) {r k s δ : ℕ} (hsr : s ≤ r) (hsk : s ≤ k)
    (h : r ≤ k → 0 ≤ max (max
      (diffA c (c + 2) ((1/2:ℝ)^(r - s)) ((1/2:ℝ)^(s + δ)) ((3/2:ℝ)^(k - s)) ((3/2:ℝ)^s))
      (diffD c (c + 2) ((1/2:ℝ)^(r - s)) ((1/2:ℝ)^(s + δ)) ((3/2:ℝ)^(k - s)) ((3/2:ℝ)^s)))
      (diffM c (c + 2) ((1/2:ℝ)^(r - s)) ((3/2:ℝ)^s) ((3/2:ℝ)^(k - s)) (r - s))) :
    ∃ s' ≤ min r k, qbeta c (o2 (r - s) (s + δ) (k - s) s) ≤ partners c r k δ s' := by
  have hA := acde_sub_cdea c (r - s) (s + δ) (k - s) s
  have hD := deac_sub_cdea c (r - s) (s + δ) (k - s) s
  have same : ∀ x, 0 ≤ x → (x = diffA c (c + 2) ((1/2:ℝ)^(r - s)) ((1/2:ℝ)^(s + δ))
      ((3/2:ℝ)^(k - s)) ((3/2:ℝ)^s) ∨ x = diffD c (c + 2) ((1/2:ℝ)^(r - s))
      ((1/2:ℝ)^(s + δ)) ((3/2:ℝ)^(k - s)) ((3/2:ℝ)^s)) →
      ∃ s' ≤ min r k, qbeta c (o2 (r - s) (s + δ) (k - s) s) ≤ partners c r k δ s' := by
    rintro x hx (rfl | rfl)
    · refine ⟨s, le_min hsr hsk, ?_⟩
      unfold partners
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
    · refine ⟨s, le_min hsr hsk, ?_⟩
      unfold partners
      exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
  rcases le_or_gt r k with hrk | hrk
  · rcases le_max_iff.mp (h hrk) with h2 | hM
    · rcases le_max_iff.mp h2 with h3 | h3
      · exact same _ h3 (Or.inl rfl)
      · exact same _ h3 (Or.inr rfl)
    · refine ⟨r, le_min le_rfl hrk, ?_⟩
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hsr
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show a ≤ k - s by omega)
      have hM' := acdeTop_sub_cdea c a (s + δ) t s
      have e1 : s + a - (s + a) = 0 := by omega
      have e2 : s + a + δ = s + δ + a := by omega
      have e3 : k - (s + a) = t := by omega
      have e4 : s + a - s = a := by omega
      unfold partners
      rw [e1, e2, e3]
      rw [e4, ht] at hM ⊢
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  · rcases le_max_iff.mp (max_diff_nonneg_of_lt c hc (s := s) (δ := δ) (show k - s < r - s by omega))
      with h3 | h3
    · exact same _ h3 (Or.inl rfl)
    · exact same _ h3 (Or.inr rfl)

/-- **Max-over-`s` CDEA elimination, `δ = 0`, sharp threshold `32/117`.** -/
theorem cdea_le_max_over_s_delta0 {c : ℝ} (hc1 : 32 / 117 ≤ c) (hc2 : c < 2)
    {r k s : ℕ} (hsr : s ≤ r) (hsk : s ≤ k) :
    ∃ s' ≤ min r k, qbeta c (o2 (r - s) (s + 0) (k - s) s) ≤ partners c r k 0 s' :=
  exists_partner_of_diffs (by linarith) hsr hsk fun _ => by
    simpa using combined_delta0 (a := r - s) (d := k - s) (s := s) hc1 hc2

/-- **Max-over-`s` CDEA elimination, `δ = 1`, sharp threshold `4886/30501`.** -/
theorem cdea_le_max_over_s_delta1 {c : ℝ} (hc1 : 4886 / 30501 ≤ c) (hc2 : c < 2)
    {r k s : ℕ} (hsr : s ≤ r) (hsk : s ≤ k) :
    ∃ s' ≤ min r k, qbeta c (o2 (r - s) (s + 1) (k - s) s) ≤ partners c r k 1 s' :=
  exists_partner_of_diffs (by linarith) hsr hsk fun _ =>
    combined_delta1 (a := r - s) (d := k - s) (s := s) hc1 hc2

/-- The threshold: `thr 0 = 32/117`, `thr δ = 4886/30501` for `δ ≥ 1`. -/
noncomputable def thr (δ : ℕ) : ℝ := if δ = 0 then 32 / 117 else 4886 / 30501

/-- **Main theorem (part statement).** For `δ ≤ 1`, `s ≤ r`, `s ≤ k` and
`thr δ ≤ c < 2`, `β(C^(s+δ) D^(k-s) E^s A^(r-s))` is at most the largest of
`β(ACDE(s'))`, `β(DEAC(s'))`, `β(EACD(s'))` for some `s' ∈ [0, min r k]`. -/
theorem cdea_le_max_over_s {c : ℝ} {r k s δ : ℕ} (hδ : δ ≤ 1) (hsr : s ≤ r) (hsk : s ≤ k)
    (hc1 : thr δ ≤ c) (hc2 : c < 2) :
    ∃ s' ≤ min r k, qbeta c (o2 (r - s) (s + δ) (k - s) s) ≤ partners c r k δ s' := by
  interval_cases δ
  · exact cdea_le_max_over_s_delta0 (by simpa [thr] using hc1) hc2 hsr hsk
  · exact cdea_le_max_over_s_delta1 (by simpa [thr] using hc1) hc2 hsr hsk

end CollatzConjecture.QBCdeaMaxOverSFinal
