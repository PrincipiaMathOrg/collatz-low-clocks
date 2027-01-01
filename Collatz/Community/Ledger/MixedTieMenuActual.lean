import Mathlib
import Collatz.Community.Ledger.MixedTieVisitorTest
import Collatz.Community.Ledger.MixedTieMenuSoundness
import Collatz.Community.Ledger.MixedTieGroupCertificate

/-!
# Bridge (ii) of n-25e7723694 for the actual chain

For the minimum-price row `r`, the actual unit chain `X` (`hXu : ∀ k, At a b n (i₀+k) (X k) 0`)
and a letter assignment `ks` matching the 12-letter table (`Letters`, the content of
`HasLetters` (E), here an explicit hypothesis) with the mixed-tie cap, the visitors launched
at the chain points form an honest `MixedTieMenuSoundness.Trace`. Hence the first positive
block starting at an adverse letter 7, 9 or 11 is one of the 25 words of
`MixedTieMenuCertificate.menu_words` (`actual_block_mem_menu`), and the checker's sum `B_m`
gives hypothesis `hb` of `high_interval_le_92_unit_chain` with `c = 3 B_m / 3^m`
(`block_hb`).
-/

namespace CollatzConjecture.MixedTieMenuActual

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget
  CollatzConjecture.MixedTieVisitorBridge CollatzConjecture.MixedTieVisitorTest
  MixedTieMenuSoundness

local notation "Lt" => MixedTieMenuCertificate.L

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-- The letter assignment `ks` reads the 12-letter table on the chain `X` (content of
`HasLetters` (E) of n-25e7723694). -/
structure Letters (X d : Seq) (i₀ : ℕ) (ks : ℕ → ℕ) : Prop where
  lt12 : ∀ k, ks k < 12
  x : ∀ k, (Lt (ks k)).x = X k % 3
  y : ∀ k, (Lt (ks k)).y = X (k+1) % 3
  dd : ∀ k, (Lt (ks k)).d = d (i₀+k)
  q : ∀ k, (Lt (ks k)).q = 3 * (X k : ℤ) + 1 - 2^(d (i₀+k)) * (X (k+1) : ℤ)
  flag : ∀ k, 0 < k → (Lt (ks k)).t = true → d (i₀+k-1) = 1

/-- The pair `(h, N)` at date `k` of the visitor launched at the chain point `X t`. -/
noncomputable def pair (d : Seq) (i₀ : ℕ) (X : Seq) (t k : ℕ) : ℕ × ℤ :=
  (height d (i₀+t) (X t) 0 (k-t), iN d (i₀+t) (X t) 0 (fun u => ((X (t+u) : ℕ) : ℤ)) (k-t))

theorem v2_pow_mul : ∀ (e f : ℕ) (N : ℤ), Odd N → e < f →
    MixedTieMenuCertificate.v2 f (2^e * N) = e
  | 0, f+1, N, hN, _ => by
    have h := Int.odd_iff.mp hN
    simp [MixedTieMenuCertificate.v2, h]
  | e+1, f+1, N, hN, h => by
    have h2 : (2:ℤ)^(e+1) * N = 2 * (2^e * N) := by ring
    rw [h2]
    simp only [MixedTieMenuCertificate.v2]
    rw [if_pos (by simp), Int.mul_ediv_cancel_left _ two_ne_zero,
      v2_pow_mul e f N hN (by omega)]

theorem step_of_gap {k h h' e : ℕ} {N N' : ℤ}
    (hB : 3 * N - 1 + 2^h * MixedTieMenuCertificate.bOf (Lt k) = 2^e * N')
    (hodd : Odd N') (he1 : 1 ≤ e) (he2 : e ≤ h + (Lt k).d) (hh' : h' = h + (Lt k).d - e) :
    MixedTieMenuCertificate.step k h N = some (h', N') := by
  have hN0 : N' ≠ 0 := by
    rintro rfl
    exact absurd (Int.odd_iff.mp hodd) (by decide)
  have hB0 : ¬ ((2:ℤ)^e * N' = 0) := mul_ne_zero (pow_ne_zero _ two_ne_zero) hN0
  unfold MixedTieMenuCertificate.step
  dsimp only
  rw [hB, if_neg hB0, v2_pow_mul e ((Lt k).d + h + 1) N' hodd (by omega), if_pos ⟨he1, by omega⟩,
    Int.mul_ediv_cancel_left _ (pow_ne_zero _ two_ne_zero)]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  omega

theorem iN_odd (r : Row a b n d) {i₁ z s : ℕ} (hz : At a b n i₁ z s) (Y : ℕ → ℤ)
    (hY : ∀ u, Odd (Y u)) (u : ℕ) : Odd (iN d i₁ z s Y u) := by
  unfold iN
  exact (((hY u).add_one).mul_left _).sub_odd (Int.odd_natCast _ |>.mpr (visitor_at r hz u).1.odd)

theorem vF_eq {i₁ k₁ i₂ k₂ : ℕ} (h : i₁ + k₁ = i₂ + k₂) : vF n i₁ k₁ = vF n i₂ k₂ := by
  unfold vF vW vw vU
  simp only [h, show ∀ j, i₁ + (j + k₁) = i₂ + (j + k₂) from fun j => by omega]

theorem summable_shift {i₀ : ℕ} (hs : Summable (vw n i₀)) (t : ℕ) : Summable (vw n (i₀+t)) := by
  have : vw n (i₀+t) = fun j => vw n i₀ (j+t) := by
    funext j; unfold vw vU; rw [show i₀ + t + j = i₀ + (j + t) by omega]
  rw [this]
  exact (summable_nat_add_iff t).mpr hs

theorem f1_cast (p : ℕ × ℤ) :
    ((MixedTieMenuCertificate.f1 p : ℚ) : ℝ) = (1 - (p.2 : ℝ)) / (2:ℝ)^p.1 := by
  unfold MixedTieMenuCertificate.f1; push_cast; ring

theorem f2_cast (p : ℕ × ℤ) :
    ((MixedTieMenuCertificate.f2 p : ℚ) : ℝ) + 1 =
      (3 * (p.2 : ℝ) + (2:ℝ)^p.1 - 1) / (3 * (2:ℝ)^p.1) := by
  unfold MixedTieMenuCertificate.f2
  push_cast
  have : (0:ℝ) < 2^p.1 := by positivity
  field_simp
  ring

/-- The visitors launched at the chain points form an honest trace. -/
theorem actual_trace (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7) (j : ℕ) :
    Trace j ks (pair d i₀ X) (vF n i₀) (fun k => vU n i₀ k - (X k : ℝ) - 1) where
  hlt12 := hL.lt12
  hlink k := by rw [hL.y, hL.x]
  hflag k hk ht := by
    rw [hL.dd]
    have := hL.flag k (by omega) ht
    rwa [show i₀ + (k-1) = i₀ + k - 1 by omega]
  hcap k _ h6 := hcap k h6
  hFsucc k := by rw [vF_succ r hs k, hL.dd]
  hlaunch t := by simp [pair, height, iN]
  hstep t k _ htk := by
    obtain ⟨hg, he1, he2⟩ := gap_identity r (hXu t) (fun u => ((X (t+u) : ℕ) : ℤ)) (k-t)
    have hidx : i₀ + t + (k - t) = i₀ + k := by omega
    have hb : ib d (i₀+t) (fun u => ((X (t+u) : ℕ) : ℤ)) (k-t) =
        MixedTieMenuCertificate.bOf (Lt (ks k)) := by
      unfold ib MixedTieMenuCertificate.bOf
      beta_reduce
      rw [hL.dd, hL.q, hidx, show t + (k - t) = k by omega, show t + (k - t + 1) = k + 1 by omega]
    have hodd : Odd (iN d (i₀+t) (X t) 0 (fun u => ((X (t+u) : ℕ) : ℤ)) (k-t+1)) :=
      iN_odd r (hXu t) _ (fun u => Int.odd_natCast _ |>.mpr (hXu (t+u)).1.odd) _
    show MixedTieMenuCertificate.step (ks k) (height d (i₀+t) (X t) 0 (k-t))
        (iN d (i₀+t) (X t) 0 (fun u => ((X (t+u) : ℕ) : ℤ)) (k-t)) =
      some (height d (i₀+t) (X t) 0 (k+1-t),
        iN d (i₀+t) (X t) 0 (fun u => ((X (t+u) : ℕ) : ℤ)) (k+1-t))
    rw [show k + 1 - t = k - t + 1 by omega]
    rw [hidx] at he2
    refine step_of_gap (e := syracuseExponent (syracuse^[k-t] (X t))) ?_ hodd he1
      (by rw [hL.dd]; exact he2) ?_
    · rw [← hb]; exact hg.symm
    · rw [hL.dd]; simp only [height]; rw [hidx]
  htest t k _ htk := by
    have hv := visitor_test r (hXu t) (summable_shift hs t) (fun u => X (t+u)) (k-t)
    beta_reduce at hv
    have e1 : vU n (i₀+t) (k-t) = vU n i₀ k := by
      unfold vU; rw [show i₀ + t + (k - t) = i₀ + k by omega]
    have e3 : vF n (i₀+t) (k-t) = vF n i₀ k := vF_eq (by omega)
    rw [e1, e3, show t + (k - t) = k by omega] at hv
    have hN : (((pair d i₀ X t k).2 : ℤ) : ℝ) =
        vN d (i₀+t) (X t) 0 (fun u => ((X (t+u) : ℕ) : ℤ)) (k-t) := by
      simp only [pair]; exact iN_cast _ _ _ _ _ _
    have h1 : ((pair d i₀ X t k).1) = height d (i₀+t) (X t) 0 (k-t) := rfl
    have c2 := f2_cast (pair d i₀ X t k)
    rw [hN, h1] at c2
    refine ⟨?_, ?_⟩
    · rw [f1_cast, hN, h1]; exact hv.1
    · linarith [hv.2]

/-- **Bridge (ii) for the actual chain.** Given the letter table on the chain (`Letters`, the
content of (E)) and the mixed-tie cap, the first positive block that starts at an adverse
letter is one of the 25 menu words. -/
theorem actual_block_mem_menu (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7) {j m : ℕ} (hadv : ks j ∈ [7, 9, 11]) (hm : 1 ≤ m)
    (hpos : 0 < (BD ks j m).1) (hneg : ∀ t, 1 ≤ t → t < m → (BD ks j t).1 ≤ 0) :
    word ks j m ∈ MixedTieMenuCertificate.menu.map Prod.fst :=
  block_mem_menu (actual_trace r hs hXu hL hcap j) hadv hm hpos hneg

/-- The checker's `B_m` is `3^{m-1}` times the block constant `c = Σ_t r_t b_{j+t}`. -/
theorem BD_sum (r : Row a b n d) {i₀ : ℕ} {X : Seq} {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (j : ℕ) : ∀ m : ℕ,
    (3:ℝ)^m * ∑ t ∈ range m, vb d i₀ (fun k => (X k : ℤ)) (j+t) * vw n i₀ (j+t) =
        3 * ((BD ks j m).1 : ℝ) * vw n i₀ j ∧
      (3:ℝ)^m * vw n i₀ (j+m) = (2:ℝ)^((BD ks j m).2) * vw n i₀ j
  | 0 => by simp [BD]
  | m+1 => by
    obtain ⟨h1, h2⟩ := BD_sum r hL j m
    have hb : vb d i₀ (fun k => (X k : ℤ)) (j+m) =
        ((MixedTieMenuCertificate.bOf (Lt (ks (j+m))) : ℤ) : ℝ) := by
      rw [← ib_cast]
      congr 1
      unfold ib MixedTieMenuCertificate.bOf
      rw [hL.dd, hL.q]
    have hw : vw n i₀ (j+(m+1)) = (2:ℝ)^(d (i₀+(j+m))) / 3 * vw n i₀ (j+m) :=
      vw_succ r i₀ (j+m)
    have hd := hL.dd (j+m)
    simp only [BD]
    push_cast
    rw [hd]
    constructor
    · rw [Finset.sum_range_succ, hb]
      linear_combination 3 * h1 +
        3 * ((MixedTieMenuCertificate.bOf (Lt (ks (j+m))) : ℤ) : ℝ) * h2
    · rw [hw]
      linear_combination (2:ℝ)^(d (i₀+(j+m))) * h2

/-- Hypothesis `hb` of `high_interval_le_92_unit_chain` for the block `[j, j+m)`:
the constant is `c = 3 B_m / 3^m`, positive exactly when `B_m > 0`. -/
theorem block_hb (r : Row a b n d) {i₀ : ℕ} {X : Seq} {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (j m : ℕ) :
    ∑ k ∈ Ico j (j+m), vb d i₀ (fun k => (X k : ℤ)) k * vw n i₀ k =
      (3 * ((BD ks j m).1 : ℝ) / 3^m) * vw n i₀ j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h := (BD_sum r hL j m).1
  have h3 : (0:ℝ) < 3^m := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff h3.ne', ← h]
  ring

/-- The letter tables of the menu checker and of the group certificate agree. -/
theorem letter_tables : ∀ k < 12, (Lt k).d = MixedTieGroupCertificate.dOf k ∧
    MixedTieMenuCertificate.bOf (Lt k) = MixedTieGroupCertificate.bOf k := by decide +kernel

/-- Zero letters: `b = 0` exactly for letters 0, 1, 4; a zero letter can only be followed by
the zero letter 1. -/
theorem zero_letters : ∀ k₁ ∈ [0, 1, 4], ∀ k₂ ∈ [0, 1, 4],
    (Lt k₁).y = (Lt k₂).x → k₂ = 1 := by decide +kernel

theorem zero_letter_d_b : ∀ k ∈ [0, 1, 4], (Lt k).d ≤ 2 ∧ MixedTieMenuCertificate.bOf (Lt k) = 0 := by
  decide +kernel

/-- The first 25 words of `paid` are the menu. -/
theorem menu_sub_paid : ∀ w ∈ MixedTieMenuCertificate.menu.map Prod.fst,
    w ∈ MixedTieGroupCertificate.paid := by
  rw [MixedTieMenuCertificate.menu_words]; decide +kernel

theorem vb_letter {i₀ : ℕ} {X : Seq} {ks : ℕ → ℕ} (hL : Letters X d i₀ ks) (k : ℕ) :
    vb d i₀ (fun k => (X k : ℤ)) k = ((MixedTieMenuCertificate.bOf (Lt (ks k)) : ℤ) : ℝ) := by
  rw [← ib_cast]
  congr 1
  unfold ib MixedTieMenuCertificate.bOf
  rw [hL.dd, hL.q]

theorem word_getD {ks : ℕ → ℕ} {j m i : ℕ} (hi : i < m) : (word ks j m).getD i 0 = ks (j+i) := by
  simp [word, List.getD_eq_getElem?_getD, hi]

theorem word_length (ks : ℕ → ℕ) (j m : ℕ) : (word ks j m).length = m := by simp [word]

/-- **Bridge (ii) with the certificate, for the actual chain.** Under the letter table and the
mixed-tie cap, a group made of the first positive block `[j, j+m)` from an adverse letter
followed by `t` zero letters satisfies the per-group hypotheses `hc`, `hb`, `hmass`, `hexc` of
`high_interval_le_92_unit_chain`, with `c = cOf (word ks j m) ≥ 4/9`, and every sub-interval
has phase excess at most 7. -/
theorem actual_group (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7) {j m t : ℕ} (hadv : ks j ∈ [7, 9, 11]) (hm : 1 ≤ m)
    (hpos : 0 < (BD ks j m).1) (hneg : ∀ u, 1 ≤ u → u < m → (BD ks j u).1 ≤ 0)
    (hzero : ∀ u < t, ks (j+m+u) ∈ [0, 1, 4]) :
    let c : ℝ := (MixedTieGroupCertificate.cOf (word ks j m) : ℝ)
    (4/9 : ℝ) ≤ c ∧
    ∑ k ∈ Ico j (j + m + t), vb d i₀ (fun k => (X k : ℤ)) k * vw n i₀ k = c * vw n i₀ j ∧
    ∑ k ∈ Ico j (j + m + t), vw n i₀ k ≤ 32 * c * vw n i₀ j ∧
    ∑ k ∈ Ico j (j + m + t), vx d i₀ k * vw n i₀ k ≤ 13 * c * vw n i₀ j ∧
    ∀ p q, j ≤ p → q ≤ j + m + t → ∑ k ∈ Ico p q, vx d i₀ k ≤ 7 := by
  intro c
  have hwd := menu_sub_paid _ (actual_block_mem_menu r hs hXu hL hcap hadv hm hpos hneg)
  have hlen := word_length ks j m
  have key := MixedTieGroupCertificate.group_certificate r i₀ (fun k => (X k : ℤ)) hwd
    (g := j) (t := t)
    (fun i hi => by
      rw [hlen] at hi
      rw [MixedTieGroupCertificate.dl, word_getD hi, ← (letter_tables _ (hL.lt12 _)).1, hL.dd])
    (fun i hi => by
      rw [hlen] at hi
      rw [vb_letter hL, word_getD hi, (letter_tables _ (hL.lt12 _)).2])
    (fun ht => by
      rw [hlen, ← hL.dd]
      exact (zero_letter_d_b _ (by simpa using hzero 0 ht)).1)
    (fun u hu hut => by
      rw [hlen]
      have h1 := hzero u hut
      have h0 := hzero (u-1) (by omega)
      have hk := zero_letters _ h0 _ h1
        (by rw [hL.y, hL.x, show j + m + (u-1) + 1 = j + m + u by omega])
      rw [← hL.dd, hk]; decide)
    (fun u hu => by
      rw [hlen, vb_letter hL, (zero_letter_d_b _ (by simpa using hzero u hu)).2]
      simp)
  rw [hlen] at key
  exact key

end CollatzConjecture.MixedTieMenuActual
