import Mathlib
import Collatz.Community.Ledger.MixedTieVisitorBridge

/-!
# Mixed-tie certificate (4) for the 31 positive blocks, and the group bounds it gives

For the 12-letter table of n-1c99f3c9e2 (letter `k ↦ (X mod 3, Y mod 3, d, q)`,
`b = 2^d − 2 − q`) and each of the 31 positive words `w` (the 25 adverse menu words of the
checker plus the singletons 2, 3, 5, 6, 8, 10), with `D_j = Σ_{i<j} d_i`, `r_j = 2^{D_j}/3^j`,
`c = Σ_{j<m} r_j b_j`, we prove over `ℚ` by `decide`:
`c ≥ 4/9`, `Σ r_j + 5 r_m ≤ 32 c`, `Σ r_j (d_j − 1) + r_m ≤ 13 c`, `Σ (d_j − 1) + 1 ≤ 7`
(`certificate`).

Then for any positive sequence with `w_{k+1} = 2^{d_k}/3 · w_k` (as `MixedTieVisitorBridge.vw_succ`
gives) and any group `[g, g+m+t)` whose letters are such a word followed by `t` zero letters
(`b = 0`, the first of `d ≤ 2`, the others of `d = 1`: letters 4 then 0/1, or 0/1 only),
`group_bounds` gives `Σ b w = c w_g`, `Σ w ≤ (Σ r_j + 5 r_m) w_g`,
`Σ (d−1) w ≤ (Σ r_j(d_j−1) + r_m) w_g` and `Σ (d − 1) ≤ Σ(d_j − 1) + 1`.
`group_certificate` specializes this to `vw`, `vb`, `vx` of `MixedTieVisitorBridge`, giving
`hb`, `hmass`, `hexc` of `high_interval_le_92_visitor` for that group, and the partial-excess
bound `≤ 7` on every sub-interval of the group (`hpre`/`hpost` for partial groups).
-/

namespace CollatzConjecture.MixedTieGroupCertificate


open Finset CollatzConjecture.HLPhaseBudget CollatzConjecture.MixedTieVisitorBridge

/-! ## The letter table and the certificate -/

/-- `(d, q)` of the 12 letters of n-1c99f3c9e2, in the checker's order. -/
def dq : List (ℕ × ℤ) :=
  [(1,0), (1,0), (2,0), (2,0), (2,2), (3,2), (2,-6), (2,6), (2,-6), (2,14), (3,-4), (3,14)]

def dOf (k : ℕ) : ℕ := (dq.getD k (0, 0)).1

/-- `b = 2^d − 2 − q`. -/
def bOf (k : ℕ) : ℤ := 2 ^ dOf k - 2 - (dq.getD k (0, 0)).2

/-- `d_j` of the word. -/
def dl (w : List ℕ) (j : ℕ) : ℕ := dOf (w.getD j 0)

/-- `D_j = Σ_{i<j} d_i`. -/
def Dw (w : List ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, dl w i

/-- `r_j = 2^{D_j} / 3^j`. -/
def rr (w : List ℕ) (j : ℕ) : ℚ := ((2 ^ Dw w j : ℕ) : ℚ) / ((3 ^ j : ℕ) : ℚ)

/-- `c = Σ_{j<m} r_j b_j`. -/
def cOf (w : List ℕ) : ℚ := ∑ j ∈ range w.length, rr w j * (bOf (w.getD j 0) : ℚ)

/-- Normalized mass with the trailing-zero allowance: `Σ r_j + 5 r_m`. -/
def massOf (w : List ℕ) : ℚ := ∑ j ∈ range w.length, rr w j + 5 * rr w w.length

/-- Normalized excess mass with the trailing-zero allowance: `Σ r_j (d_j − 1) + r_m`. -/
def excOf (w : List ℕ) : ℚ :=
  ∑ j ∈ range w.length, rr w j * ((dl w j : ℚ) - 1) + rr w w.length

/-- Excess count with the trailing-zero allowance: `Σ (d_j − 1) + 1`. -/
def lenExc (w : List ℕ) : ℤ := ∑ j ∈ range w.length, ((dl w j : ℤ) - 1) + 1

/-- The 31 positive blocks: the 25 adverse menu words and the six singletons with `b > 0`. -/
def paid : List (List ℕ) :=
  [[7,0,3,0,3,0,3], [7,0,3,0,3,0,8], [7,0,3,0,3,0,10], [7,0,3,0,3,4,1,3],
   [7,0,3,0,3,4,1,8], [7,0,3,0,3,5], [7,0,3,0,3,6], [7,0,3,0,8], [7,0,3,0,10],
   [7,0,3,4,1,3,0,3], [7,0,3,4,1,3,0,8], [7,0,3,4,1,3,5], [7,0,3,4,1,8], [7,0,3,5],
   [7,0,3,6], [7,0,8], [7,0,10], [7,4,1,3,0,3], [7,4,1,3,0,8], [7,4,1,3,5], [7,4,1,8],
   [7,5], [7,6], [9,3,2,2,0,3], [11,2,0,3],
   [2], [3], [5], [6], [8], [10]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem paid_length : paid.length = 31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **Certificate (4)** of n-1c99f3c9e2 for the 31 positive blocks. -/
theorem certificate : ∀ w ∈ paid, 4/9 ≤ cOf w ∧ massOf w ≤ 32 * cOf w ∧
    excOf w ≤ 13 * cOf w ∧ lenExc w ≤ 7 := by decide +kernel

/-! ## Group sums along `w_{k+1} = 2^{d_k}/3 · w_k` -/

theorem w_shift {w : ℕ → ℝ} {dd : ℕ → ℕ} (hw : ∀ k, w (k+1) = (2:ℝ)^(dd k) / 3 * w k)
    (g j : ℕ) : w (g+j) = w g * ((2:ℝ)^(∑ i ∈ range j, dd (g+i)) / 3^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, hw, ih, sum_range_succ, pow_add, pow_succ (3:ℝ)]
    field_simp

theorem sum_Ico_add_range (f : ℕ → ℝ) (g n : ℕ) :
    ∑ k ∈ Ico g (g+n), f k = ∑ j ∈ range n, f (g+j) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp

/-- Trailing zero letters (first `d ≤ 2`, then `d = 1`) carry mass at most `5 u_0`. -/
theorem tail_mass {u : ℕ → ℝ} {e : ℕ → ℕ} (hu : ∀ j, u (j+1) = (2:ℝ)^(e j) / 3 * u j)
    (hpos : ∀ j, 0 < u j) {t : ℕ} (h0 : 0 < t → e 0 ≤ 2)
    (h1 : ∀ j, 0 < j → j < t → e j = 1) :
    ∑ j ∈ range t, u j ≤ 5 * u 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Finset.sum_range_zero]
    linarith [hpos 0]
  have key : ∀ s, 1 ≤ s → s ≤ t → ∑ j ∈ range s, u j + 3 * u s ≤ 5 * u 0 := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro _
      have he := h0 ht
      have h2 : (2:ℝ)^(e 0) ≤ 4 := by
        calc (2:ℝ)^(e 0) ≤ 2^2 := pow_le_pow_right₀ (by norm_num) he
          _ = 4 := by norm_num
      have hu1 : u 1 = (2:ℝ)^(e 0) / 3 * u 0 := hu 0
      have hm := mul_le_mul_of_nonneg_right h2 (hpos 0).le
      have e3 : 3 * ((2:ℝ)^(e 0) / 3 * u 0) = (2:ℝ)^(e 0) * u 0 := by ring
      rw [sum_range_one, hu1, e3]
      linarith
    | succ s hs ih =>
      intro hst
      have ih' := ih (by omega)
      have he : e s = 1 := h1 s (by omega) (by omega)
      have e3 : 3 * ((2:ℝ)^1 / 3 * u s) = 2 * u s := by ring
      rw [sum_range_succ, hu s, he, e3]
      linarith
  have := key t ht le_rfl
  linarith [hpos t]

/-- Trailing zero letters carry excess mass at most `u_0` and excess count at most one. -/
theorem tail_exc {u : ℕ → ℝ} {e : ℕ → ℕ} (hpos : ∀ j, 0 < u j) {t : ℕ}
    (h0 : 0 < t → e 0 ≤ 2) (h1 : ∀ j, 0 < j → j < t → e j = 1) :
    ∑ j ∈ range t, ((e j : ℝ) - 1) * u j ≤ u 0 ∧ ∑ j ∈ range t, ((e j : ℝ) - 1) ≤ 1 := by
  rcases t with _ | t
  · simp only [Finset.sum_range_zero]
    exact ⟨(hpos 0).le, by norm_num⟩
  · have he0 : (e 0 : ℝ) ≤ 2 := by exact_mod_cast h0 (by omega)
    have hz1 : ∑ j ∈ range t, ((e (j+1) : ℝ) - 1) * u (j+1) = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        have := h1 (j+1) (by omega) (by simp at hj; omega)
        rw [this]; simp)
    have hz2 : ∑ j ∈ range t, ((e (j+1) : ℝ) - 1) = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        have := h1 (j+1) (by omega) (by simp at hj; omega)
        rw [this]; simp)
    rw [Finset.sum_range_succ', Finset.sum_range_succ', hz1, hz2]
    constructor
    · nlinarith [hpos 0]
    · linarith

/-- The group identities and bounds for a word followed by `t` zero letters. -/
theorem group_bounds {w bb : ℕ → ℝ} {dd : ℕ → ℕ}
    (hw : ∀ k, w (k+1) = (2:ℝ)^(dd k) / 3 * w k) (hpos : ∀ k, 0 < w k)
    {wd : List ℕ} {g t : ℕ}
    (hd : ∀ j < wd.length, dd (g+j) = dl wd j)
    (hbw : ∀ j < wd.length, bb (g+j) = (bOf (wd.getD j 0) : ℝ))
    (hd0 : 0 < t → dd (g + wd.length) ≤ 2)
    (hd1 : ∀ j, 0 < j → j < t → dd (g + wd.length + j) = 1)
    (hbz : ∀ j < t, bb (g + wd.length + j) = 0) :
    ∑ k ∈ Ico g (g + wd.length + t), bb k * w k = (cOf wd : ℝ) * w g ∧
    ∑ k ∈ Ico g (g + wd.length + t), w k ≤ (massOf wd : ℝ) * w g ∧
    ∑ k ∈ Ico g (g + wd.length + t), ((dd k : ℝ) - 1) * w k ≤ (excOf wd : ℝ) * w g ∧
    ∑ k ∈ Ico g (g + wd.length + t), ((dd k : ℝ) - 1) ≤ (lenExc wd : ℝ) := by
  have hDj : ∀ j ≤ wd.length, ∑ i ∈ range j, dd (g+i) = Dw wd j := fun j hj =>
    Finset.sum_congr rfl (fun i hi => hd i (by simp at hi; omega))
  have hR : ∀ j ≤ wd.length, w (g+j) = w g * (rr wd j : ℝ) := by
    intro j hj
    rw [w_shift hw g j, hDj j hj, rr]
    push_cast
    ring
  have split : ∀ f : ℕ → ℝ, ∑ k ∈ Ico g (g + wd.length + t), f k =
      ∑ j ∈ range wd.length, f (g+j) + ∑ j ∈ range t, f (g + wd.length + j) := by
    intro f
    rw [← Finset.sum_Ico_consecutive f (Nat.le_add_right g wd.length)
      (Nat.le_add_right (g + wd.length) t), sum_Ico_add_range, sum_Ico_add_range]
  have hu : ∀ j, w (g + wd.length + (j+1)) =
      (2:ℝ)^(dd (g + wd.length + j)) / 3 * w (g + wd.length + j) := fun j => by
    rw [← add_assoc]; exact hw _
  have h0' : 0 < t → dd (g + wd.length + 0) ≤ 2 := fun h => by simpa using hd0 h
  have hwm : w (g + wd.length + 0) = w g * (rr wd wd.length : ℝ) := by
    rw [add_zero]; exact hR _ le_rfl
  have hTm := tail_mass (u := fun j => w (g + wd.length + j))
    (e := fun j => dd (g + wd.length + j)) hu (fun j => hpos _) h0' hd1
  have hTe := tail_exc (u := fun j => w (g + wd.length + j))
    (e := fun j => dd (g + wd.length + j)) (fun j => hpos _) h0' hd1
  rw [hwm] at hTm hTe
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [split]
    have h2 : ∑ j ∈ range t, bb (g + wd.length + j) * w (g + wd.length + j) = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hbz j (by simpa using hj)]; ring)
    rw [h2, add_zero, cOf]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j < wd.length := by simpa using hj
    rw [hbw j hj', hR j hj'.le]
    ring
  · rw [split, massOf]
    have hword : ∑ j ∈ range wd.length, w (g+j) =
        (∑ j ∈ range wd.length, (rr wd j : ℝ)) * w g := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj => by rw [hR j (by simp at hj; omega)]; ring)
    rw [hword]
    push_cast
    nlinarith [hTm]
  · rw [split, excOf]
    have hword : ∑ j ∈ range wd.length, ((dd (g+j) : ℝ) - 1) * w (g+j) =
        (∑ j ∈ range wd.length, (rr wd j : ℝ) * ((dl wd j : ℝ) - 1)) * w g := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j < wd.length := by simpa using hj
      rw [hR j hj'.le, hd j hj']
      ring
    rw [hword]
    push_cast
    nlinarith [hTe.1]
  · rw [split, lenExc]
    have hword : ∑ j ∈ range wd.length, ((dd (g+j) : ℝ) - 1) =
        ∑ j ∈ range wd.length, ((dl wd j : ℝ) - 1) :=
      Finset.sum_congr rfl (fun j hj => by rw [hd j (by simpa using hj)])
    rw [hword]
    push_cast
    linarith [hTe.2]

/-! ## The actual row: `hb`, `hmass`, `hexc` and the partial-excess bound -/

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-- **Certificate (4) for an actual group.** For the minimum-price row and any integer chain `X`,
if the letters of `[g, g+m+t)` are a positive word `wd ∈ paid` (via `d` and `vb`) followed by `t`
zero letters, then with `c = cOf wd ≥ 4/9`: `Σ vb·vw = c·vw g` (`hb`), `Σ vw ≤ 32 c vw g`
(`hmass`), `Σ vx·vw ≤ 13 c vw g` (`hexc`), and every sub-interval has `Σ vx ≤ 7`. -/
theorem group_certificate (r : Row a b n d) (i₀ : ℕ) (X : ℕ → ℤ) {wd : List ℕ} (hwd : wd ∈ paid)
    {g t : ℕ}
    (hd : ∀ j < wd.length, d (i₀ + (g+j)) = dl wd j)
    (hbw : ∀ j < wd.length, vb d i₀ X (g+j) = (bOf (wd.getD j 0) : ℝ))
    (hd0 : 0 < t → d (i₀ + (g + wd.length)) ≤ 2)
    (hd1 : ∀ j, 0 < j → j < t → d (i₀ + (g + wd.length + j)) = 1)
    (hbz : ∀ j < t, vb d i₀ X (g + wd.length + j) = 0) :
    (4/9 : ℝ) ≤ (cOf wd : ℝ) ∧
    ∑ k ∈ Ico g (g + wd.length + t), vb d i₀ X k * vw n i₀ k = (cOf wd : ℝ) * vw n i₀ g ∧
    ∑ k ∈ Ico g (g + wd.length + t), vw n i₀ k ≤ 32 * (cOf wd : ℝ) * vw n i₀ g ∧
    ∑ k ∈ Ico g (g + wd.length + t), vx d i₀ k * vw n i₀ k ≤ 13 * (cOf wd : ℝ) * vw n i₀ g ∧
    ∀ p q, g ≤ p → q ≤ g + wd.length + t → ∑ k ∈ Ico p q, vx d i₀ k ≤ 7 := by
  obtain ⟨c1, c2, c3, c4⟩ := certificate wd hwd
  have c1' : (4/9 : ℝ) ≤ (cOf wd : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr c1
    push_cast at h
    exact h
  have c2' : (massOf wd : ℝ) ≤ 32 * (cOf wd : ℝ) := by exact_mod_cast c2
  have c3' : (excOf wd : ℝ) ≤ 13 * (cOf wd : ℝ) := by exact_mod_cast c3
  have c4' : (lenExc wd : ℝ) ≤ 7 := by exact_mod_cast c4
  have hw0 := vw_pos r i₀ g
  obtain ⟨B1, B2, B3, B4⟩ := group_bounds (w := vw n i₀) (bb := vb d i₀ X)
    (dd := fun k => d (i₀+k)) (vw_succ r i₀) (vw_pos r i₀) hd hbw hd0 hd1 hbz
  refine ⟨c1', B1, ?_, ?_, ?_⟩
  · calc _ ≤ (massOf wd : ℝ) * vw n i₀ g := B2
      _ ≤ 32 * (cOf wd : ℝ) * vw n i₀ g := mul_le_mul_of_nonneg_right c2' hw0.le
  · calc ∑ k ∈ Ico g (g + wd.length + t), vx d i₀ k * vw n i₀ k
          = ∑ k ∈ Ico g (g + wd.length + t), (((fun k => d (i₀+k)) k : ℝ) - 1) * vw n i₀ k := rfl
      _ ≤ (excOf wd : ℝ) * vw n i₀ g := B3
      _ ≤ 13 * (cOf wd : ℝ) * vw n i₀ g := mul_le_mul_of_nonneg_right c3' hw0.le
  · intro p q hp hq
    have hsub : Ico p q ⊆ Ico g (g + wd.length + t) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    calc ∑ k ∈ Ico p q, vx d i₀ k
        ≤ ∑ k ∈ Ico g (g + wd.length + t), vx d i₀ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => vx_nonneg r k)
      _ = ∑ k ∈ Ico g (g + wd.length + t), (((fun k => d (i₀+k)) k : ℝ) - 1) := rfl
      _ ≤ (lenExc wd : ℝ) := B4
      _ ≤ 7 := c4'

end CollatzConjecture.MixedTieGroupCertificate
