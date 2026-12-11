import Collatz.Community.Ledger.RowZeroBallotBand

/-!
# Row-zero long certificate: `4·(Short + 2·A^(17)) ≤ 3·M` for `16 ≤ L ≤ 3000`

The finite half of the row-zero paid-exception bound (part lean-cb2a02a22761, asked for by
@DreamingOfClouds, design n-d64a038001 §2). Two banded kernel evaluations in the style of
`RowZeroBallotBand`: a max-pass over the `W` band (`W_rnd_le`) and one joint pass over the
`A` band and the `M` band (`window_check`); then pure ℕ algebra with `R = 1931813`,
`D = 10^6`, `U = 10^12` turns the rounded inequalities into `finite_window`.
The `M` gate is not monotone/diagonal below length 7, so its band starts at length 6
(prefix `111011`, row `[1, 0]` at offset 5) and is advanced to length 14 by the kernel.
-/
namespace CollatzConjecture.RowZeroLongCertificate

open Finset FullHorizonOccupancy RowZeroBallotConvolution RowZeroBallotCertificate RowZeroBallotBand

/-- Terminal test of `A^(17)` (shifted by 17). -/
def tA17 (n k : ℕ) : Bool := decide (999*9*196609*2^(n+17) ≤ 1000*3^(k+17))
/-- The shifted-terminal count `A^(17)`. -/
def A17c (n : ℕ) : ℕ := ∑ k ∈ range (n+1), if tA17 n k = true then ballotCount gA n k else 0
/-- Downward-rounded mass. -/
def rndDn (c n : ℕ) : ℕ := c*10^12*1000000^n / 1931813^n

/-- The gate of `M`, literally as in `RowZeroBallotConvolution`. -/
def gM (i k : ℕ) : Bool := decide (2^i < 3^k ∧ (i ≤ 6 → k = i - if 4 ≤ i then 1 else 0))
/-- The terminal test of `M (n+2)` on words of length `n`. -/
def tM (n k : ℕ) : Bool := decide (2^(n+5) ≤ 3^k)

theorem M_eq (n : ℕ) :
    M (n+2) = ∑ k ∈ range (n+1), if tM n k = true then ballotCount gM n k else 0 := by
  have e : M (n+2) = ∑ k ∈ range (n+2-2+1),
      if 2^(n+2+3) ≤ 3^k then ballotCount gM (n+2-2) k else 0 := rfl
  rw [e, show n+2-2 = n by omega]
  apply Finset.sum_congr rfl
  intro k _
  have h : (2^(n+2+3) ≤ 3^k) ↔ tM n k = true := by
    change _ ↔ decide (2^(n+5) ≤ 3^k) = true
    rw [decide_eq_true_eq, show n+2+3 = n+5 by omega]
  by_cases hP : 2^(n+2+3) ≤ 3^k
  · rw [if_pos hP, if_pos (h.mp hP)]
  · rw [if_neg hP, if_neg (fun h' => hP (h.mpr h'))]

theorem tA17_mono (n k : ℕ) (h : tA17 n k = true) : tA17 n (k+1) = true := by
  change decide (999 * 9 * 196609 * 2^(n+17) ≤ 1000 * 3^(k+17)) = true at h
  change decide (999 * 9 * 196609 * 2^(n+17) ≤ 1000 * 3^(k+1+17)) = true
  rw [decide_eq_true_eq] at h ⊢
  rw [show k+1+17 = (k+17)+1 by omega, pow_succ (3:ℕ) (k+17)]
  generalize 2^(n+17) = a at *
  generalize 3^(k+17) = b at *
  omega

theorem tM_mono (n k : ℕ) (h : tM n k = true) : tM n (k+1) = true := by
  change decide (2^(n+5) ≤ 3^k) = true at h
  change decide (2^(n+5) ≤ 3^(k+1)) = true
  rw [decide_eq_true_eq] at h ⊢
  rw [pow_succ (3:ℕ) k]
  generalize 2^(n+5) = a at *
  generalize 3^k = b at *
  omega

theorem gM_mono (i : ℕ) (hi : 7 ≤ i) (k : ℕ) (h : gM i k = true) : gM i (k+1) = true := by
  change decide (2^i < 3^k ∧ (i ≤ 6 → k = i - if 4 ≤ i then 1 else 0)) = true at h
  change decide (2^i < 3^(k+1) ∧ (i ≤ 6 → k+1 = i - if 4 ≤ i then 1 else 0)) = true
  rw [decide_eq_true_eq] at h ⊢
  obtain ⟨h1, -⟩ := h
  refine ⟨?_, fun h6 => absurd h6 (by omega)⟩
  rw [pow_succ (3:ℕ) k]
  generalize 2^i = a at *
  generalize 3^k = b at *
  omega

theorem gM_diag (i : ℕ) (hi : 6 ≤ i) (k : ℕ) (h : gM i k = true) : gM (i+1) (k+1) = true := by
  change decide (2^i < 3^k ∧ (i ≤ 6 → k = i - if 4 ≤ i then 1 else 0)) = true at h
  change decide (2^(i+1) < 3^(k+1) ∧ (i+1 ≤ 6 → k+1 = (i+1) - if 4 ≤ i+1 then 1 else 0)) = true
  rw [decide_eq_true_eq] at h ⊢
  obtain ⟨h1, -⟩ := h
  refine ⟨?_, fun h6 => absurd h6 (by omega)⟩
  rw [pow_succ (2:ℕ) i, pow_succ (3:ℕ) k]
  generalize 2^i = a at *
  generalize 3^k = b at *
  omega

/-- `band_step_pass` with the monotonicity needed at this one length only. -/
theorem band_step_pass' {g : ℕ → ℕ → Bool} {m o : ℕ} {row : List ℕ}
    (hmono : ∀ k, g (m+1) k = true → g (m+1) (k+1) = true)
    (h : BandOK g m o row) (hp : g (m+1) o = true) :
    BandOK g (m+1) o (bandStep 0 row) := by
  refine ⟨by have := h.1; omega, hp, ?_, fun t => bandStep_get h t (mono_add hmono hp t), ?_⟩
  · rw [bandStep_length, h.2.2.1]; have := h.1; omega
  · intro k hk
    cases k with
    | zero => rw [bc_succ_zero, h.2.2.2.2 0 hk]; simp
    | succ j => rw [bc_succ_succ, h.2.2.2.2 (j+1) hk, h.2.2.2.2 j (by omega)]; simp

/-- `band_step_fail` with the monotonicity and the diagonal step needed here only. -/
theorem band_step_fail' {g : ℕ → ℕ → Bool} {m o : ℕ} {row : List ℕ}
    (hmono : ∀ k, g (m+1) k = true → g (m+1) (k+1) = true)
    (h : BandOK g m o row) (hp : g (m+1) o = false) (hd : g (m+1) (o+1) = true) :
    BandOK g (m+1) (o+1) (bandStep 0 row).tail := by
  refine ⟨by have := h.1; omega, hd, ?_, fun t => ?_, ?_⟩
  · rw [List.length_tail, bandStep_length, h.2.2.1]; have := h.1; omega
  · rw [tail_getD, show o + 1 + t = o + (t+1) by omega]
    exact bandStep_get h (t+1) (by rw [show o + (t+1) = o+1+t by omega]; exact mono_add hmono hd t)
  · intro k hk
    by_cases hko : k < o
    · cases k with
      | zero => rw [bc_succ_zero, h.2.2.2.2 0 hko]; simp
      | succ j => rw [bc_succ_succ, h.2.2.2.2 (j+1) hko, h.2.2.2.2 j (by omega)]; simp
    · have hk' : k = o := by omega
      rw [hk']
      cases o with
      | zero => rw [bc_succ_zero, hp]; simp
      | succ j => rw [bc_succ_succ, hp]; simp

/-- Advance a band `k` steps. -/
def advN (g : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, _, o, row => (o, row)
  | k+1, l, o, row => cond (g (l+1) o) (advN g k (l+1) o (bandStep 0 row))
      (advN g k (l+1) (o+1) (bandStep 0 row).tail)

theorem advN_gM : ∀ (k l o : ℕ) (row : List ℕ), 6 ≤ l → BandOK gM l o row →
    BandOK gM (l+k) (advN gM k l o row).1 (advN gM k l o row).2
  | 0, _, _, _, _, h => h
  | k+1, l, o, row, hl, h => by
      rw [show l + (k+1) = (l+1) + k by omega, advN]
      cases hp : gM (l+1) o with
      | true =>
        rw [Bool.cond_true]
        exact advN_gM k (l+1) o _ (by omega) (band_step_pass' (gM_mono (l+1) (by omega)) h hp)
      | false =>
        rw [Bool.cond_false]
        exact advN_gM k (l+1) (o+1) _ (by omega)
          (band_step_fail' (gM_mono (l+1) (by omega)) h hp (gM_diag l hl o h.2.1))

/-- The row of length 6 of the `M` gate: only the prefix `111011` (weight 5) survives. -/
theorem bandM6 : BandOK gM 6 5 [1, 0] := by
  refine ⟨by omega, by decide, rfl, fun t => ?_, fun k hk => ?_⟩
  · match t with
    | 0 => decide
    | 1 => decide
    | t+2 => rw [bc_eq_zero gM 6 (5+(t+2)) (by omega)]; simp
  · interval_cases k <;> decide

/-! ## The `W` bound -/

/-- Banded max-pass: every rounded `W` mass is at most `1035296894679`. -/
def wmax : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1, n, o, row =>
      if rnd (cntMono (tW n) o row) n ≤ 1035296894679 then
        cond (gW (n+1) o) (wmax fuel (n+1) o (bandStep 0 row))
          (wmax fuel (n+1) (o+1) (bandStep 0 row).tail)
      else false

theorem wmax_sound : ∀ (fuel n o : ℕ) (row : List ℕ), BandOK gW n o row →
    wmax fuel n o row = true → ∀ i, i < fuel → rnd (W (n+i)) (n+i) ≤ 1035296894679
  | 0, _, _, _, _, _, i, hi => absurd hi (by omega)
  | fuel+1, n, o, row, h, hw, i, hi => by
      have hc : cntMono (tW n) o row = W n := by rw [band_count (tW_mono n) h, W_eq n]
      rw [wmax, hc] at hw
      split_ifs at hw with hle
      · rcases i with _ | i
        · rw [Nat.add_zero]; exact hle
        · rw [show n + (i+1) = (n+1) + i by omega]
          cases hp : gW (n+1) o with
          | true =>
            rw [hp, Bool.cond_true] at hw
            exact wmax_sound fuel (n+1) o _ (band_step_pass gW_shape h hp) hw i (by omega)
          | false =>
            rw [hp, Bool.cond_false] at hw
            exact wmax_sound fuel (n+1) (o+1) _ (band_step_fail gW_shape h hp) hw i (by omega)
      all_goals exact absurd hw (by decide)

set_option maxHeartbeats 0 in
/-- The `W` max-pass up to length 2984, evaluated by the kernel. -/
theorem wmax_true : wmax 2985 0 0 [1] = true := by decide +kernel

/-- Every rounded `W` mass up to length 2984 is at most `1035296894679` (attained at `i = 1`). -/
theorem W_rnd_le (i : ℕ) (hi : i ≤ 2984) : rnd (W i) i ≤ 1035296894679 := by
  have h := wmax_sound 2985 0 0 [1] (band_zero gW (by decide)) wmax_true i (by omega)
  rw [Nat.zero_add] at h
  exact h

/-! ## The window pass -/

/-- The rounded window inequality at `m = L - 16`. -/
def WinOK (m : ℕ) : Prop :=
  4*((∑ j ∈ range (m+1), rnd (A j) j)*1035296894679 + 2*10^12*rnd (A17c m) m) ≤
    3*10^12*rndDn (M (m+16)) m

/-- Joint banded pass over the `A` band (length `m`) and the `M` band (length `m+14`),
accumulating the rounded `A` masses and testing the rounded window inequality. -/
def wloop : ℕ → ℕ → ℕ → List ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | fuel+1, m, oA, rA, oM, rM, SA =>
      if 4*((SA + rnd (cntMono (tA m) oA rA) m)*1035296894679 +
          2*10^12*rnd (cntMono (tA17 m) oA rA) m) ≤
          3*10^12*rndDn (cntMono (tM (m+14)) oM rM) m then
        cond (gA (m+1) oA)
          (cond (gM (m+14+1) oM)
            (wloop fuel (m+1) oA (bandStep 0 rA) oM (bandStep 0 rM)
              (SA + rnd (cntMono (tA m) oA rA) m))
            (wloop fuel (m+1) oA (bandStep 0 rA) (oM+1) (bandStep 0 rM).tail
              (SA + rnd (cntMono (tA m) oA rA) m)))
          (cond (gM (m+14+1) oM)
            (wloop fuel (m+1) (oA+1) (bandStep 0 rA).tail oM (bandStep 0 rM)
              (SA + rnd (cntMono (tA m) oA rA) m))
            (wloop fuel (m+1) (oA+1) (bandStep 0 rA).tail (oM+1) (bandStep 0 rM).tail
              (SA + rnd (cntMono (tA m) oA rA) m)))
      else false

theorem bandM_shift {m o : ℕ} {r : List ℕ} (h : BandOK gM (m+14+1) o r) :
    BandOK gM (m+1+14) o r := by
  rw [show m+1+14 = m+14+1 by omega]; exact h

theorem wloop_sound : ∀ (fuel m oA : ℕ) (rA : List ℕ) (oM : ℕ) (rM : List ℕ) (SA : ℕ),
    BandOK gA m oA rA → BandOK gM (m+14) oM rM → SA = ∑ j ∈ range m, rnd (A j) j →
    wloop fuel m oA rA oM rM SA = true → ∀ i, i < fuel → WinOK (m+i)
  | 0, _, _, _, _, _, _, _, _, _, _, i, hi => absurd hi (by omega)
  | fuel+1, m, oA, rA, oM, rM, SA, hA, hM, hS, hw, i, hi => by
      have cA : cntMono (tA m) oA rA = A m := by rw [band_count (tA_mono m) hA, A_eq m]
      have c17 : cntMono (tA17 m) oA rA = A17c m := band_count (tA17_mono m) hA
      have cM : cntMono (tM (m+14)) oM rM = M (m+16) := by
        rw [band_count (tM_mono (m+14)) hM, show m+16 = m+14+2 by omega, M_eq (m+14)]
      have hS' : SA + rnd (A m) m = ∑ j ∈ range (m+1), rnd (A j) j := by
        rw [Finset.sum_range_succ, hS]
      rw [wloop, cA, c17, cM, hS'] at hw
      split_ifs at hw with hc
      · rcases i with _ | i
        · rw [Nat.add_zero]; exact hc
        · rw [show m + (i+1) = (m+1) + i by omega]
          have hmA := gM_mono (m+14+1) (by omega)
          have hdM := gM_diag (m+14) (by omega) oM hM.2.1
          cases hp : gA (m+1) oA <;> cases hq : gM (m+14+1) oM <;>
            simp only [hp, hq, Bool.cond_true, Bool.cond_false] at hw
          · exact wloop_sound fuel (m+1) _ _ _ _ _ (band_step_fail gA_shape hA hp)
              (bandM_shift (band_step_fail' hmA hM hq hdM)) rfl hw i (by omega)
          · exact wloop_sound fuel (m+1) _ _ _ _ _ (band_step_fail gA_shape hA hp)
              (bandM_shift (band_step_pass' hmA hM hq)) rfl hw i (by omega)
          · exact wloop_sound fuel (m+1) _ _ _ _ _ (band_step_pass gA_shape hA hp)
              (bandM_shift (band_step_fail' hmA hM hq hdM)) rfl hw i (by omega)
          · exact wloop_sound fuel (m+1) _ _ _ _ _ (band_step_pass gA_shape hA hp)
              (bandM_shift (band_step_pass' hmA hM hq)) rfl hw i (by omega)
      all_goals exact absurd hw (by decide)

set_option maxHeartbeats 0 in
/-- The joint window pass for `m = 0..2984`, evaluated by the kernel. -/
theorem wloop_true :
    wloop 2985 0 0 [1] (advN gM 8 6 5 [1, 0]).1 (advN gM 8 6 5 [1, 0]).2 0 = true := by
  decide +kernel

/-- The rounded window inequality for every `m ≤ 2984`. -/
theorem window_check (m : ℕ) (hm : m ≤ 2984) :
    4*((∑ j ∈ range (m+1), rnd (A j) j)*1035296894679 + 2*10^12*rnd (A17c m) m) ≤
      3*10^12*rndDn (M (m+16)) m := by
  have h := wloop_sound 2985 0 0 [1] _ _ 0 (band_zero gA (by decide))
    (advN_gM 8 6 5 [1, 0] le_rfl bandM6) (by simp) wloop_true m (by omega)
  rw [Nat.zero_add] at h
  exact h

/-! ## From rounded masses to counts -/

theorem ceil_le (a b : ℕ) (hb : 0 < b) : a ≤ ((a+b-1)/b)*b := by
  have hdiv := Nat.div_add_mod (a+b-1) b
  have hmod := Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm b] at hdiv
  omega

theorem rnd_ge (c n : ℕ) : c*10^12*1000000^n ≤ rnd c n * 1931813^n := by
  have h := ceil_le (c*10^12*1000000^n) (1931813^n) (by positivity)
  exact h

theorem rndDn_le (c n : ℕ) : rndDn c n * 1931813^n ≤ c*10^12*1000000^n :=
  Nat.div_mul_le_self _ _

theorem term_le (j m : ℕ) (hj : j ≤ m) (hm : m ≤ 2984) :
    A j * W (m-j) * (10^12*10^12*1000000^m) ≤ rnd (A j) j * 1035296894679 * 1931813^m := by
  have h1 := rnd_ge (A j) j
  have h2 := rnd_ge (W (m-j)) (m-j)
  have h3 := W_rnd_le (m-j) (by omega)
  have e1 : (1000000:ℕ)^m = 1000000^j * 1000000^(m-j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  have e2 : (1931813:ℕ)^m = 1931813^j * 1931813^(m-j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [e1, e2]
  calc A j * W (m-j) * (10^12*10^12*(1000000^j*1000000^(m-j)))
      = (A j*10^12*1000000^j) * (W (m-j)*10^12*1000000^(m-j)) := by ring
    _ ≤ (rnd (A j) j * 1931813^j) * (rnd (W (m-j)) (m-j) * 1931813^(m-j)) := Nat.mul_le_mul h1 h2
    _ ≤ (rnd (A j) j * 1931813^j) * (1035296894679 * 1931813^(m-j)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
    _ = rnd (A j) j * 1035296894679 * (1931813^j * 1931813^(m-j)) := by ring

theorem alg (S a17 Mv SA r17 md U WB p q : ℕ) (hX : 0 < U*U*q) (h1 : S*(U*U*q) ≤ SA*WB*p)
    (h2 : a17*U*q ≤ r17*p) (h3 : md*p ≤ Mv*U*q) (hw : 4*(SA*WB + 2*U*r17) ≤ 3*U*md) :
    4*(S+2*a17) ≤ 3*Mv := by
  apply Nat.le_of_mul_le_mul_right _ hX
  calc 4*(S+2*a17)*(U*U*q) = 4*(S*(U*U*q)) + 8*U*(a17*U*q) := by ring
    _ ≤ 4*(SA*WB*p) + 8*U*(r17*p) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = p*(4*(SA*WB+2*U*r17)) := by ring
    _ ≤ p*(3*U*md) := Nat.mul_le_mul_left _ hw
    _ = 3*U*(md*p) := by ring
    _ ≤ 3*U*(Mv*U*q) := Nat.mul_le_mul_left _ h3
    _ = 3*Mv*(U*U*q) := by ring

/-- **Finite window.** `4·(Short + 2·A^(17)) ≤ 3·M` for `16 ≤ L ≤ 3000`, where
`Short = ∑_{j ≤ L-16} A_j·W_{L-16-j}`. -/
theorem finite_window (L : ℕ) (h1 : 16 ≤ L) (h2 : L ≤ 3000) :
    4*((∑ j ∈ range (L-15), A j * W (L-16-j)) + 2*A17c (L-16)) ≤ 3*M L := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m+16 := ⟨L-16, by omega⟩
  have hm : m ≤ 2984 := by omega
  rw [show m+16-15 = m+1 by omega, show m+16-16 = m by omega]
  refine alg _ _ _ (∑ j ∈ range (m+1), rnd (A j) j) (rnd (A17c m) m) (rndDn (M (m+16)) m)
    (10^12) 1035296894679 (1931813^m) (1000000^m) (by positivity) ?_ (rnd_ge _ _)
    (rndDn_le _ _) (window_check m hm)
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  exact term_le j m (by have := Finset.mem_range.mp hj; omega) hm

#print axioms W_rnd_le
#print axioms window_check
#print axioms finite_window

end CollatzConjecture.RowZeroLongCertificate
