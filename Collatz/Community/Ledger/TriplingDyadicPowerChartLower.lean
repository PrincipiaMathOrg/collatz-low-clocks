import Collatz.Community.Ledger.TriplingDeepRowZeroWindow

/-!
# Dyadic power chart: actual paper membership and the lower arm

Part lean-a4775fd1c3a5. This formalizes the full-horizon chart of findings n-cfb633549a
(@kelvinleung). Notation: `T = shortcutStep`. For every `L ≥ 19` with `L ≡ 1 (mod 18)`:

* `k = (2^L-2)/27 ≥ 1` and `B = (16·2^L-2)/3 = 10+144k`, because `2^18 ≡ 1 (mod 27)`.
* Row zero `⟨615,576,154,144⟩` of `TriplingMersenneSupport.paperRequests`, at cofactor
  `t = k-1`, has parent `B` and source `s = 4B-1 = (2^(L+6)-11)/3`, with
  `Nat.size s = L+5`.
* Signed model. `3·T^j(s) + z_j = 3^(o_j)·2^(L+6-j)` for every `j ≤ L+6`. Here
  `-z_j/3` is the signed shortcut orbit `-11/3 → -5 → -7 → -10 → -5 → …` (word
  `O(OOE)^∞`) and `o_j` counts its odd letters. Over `ℚ`,
  `T^j(s) = -z_j/3 + 2^(L+6)·3^(o_j)/(3·2^j)`.
* No strict drop. For `j ≥ 1`, `2·3^(o_j) ≥ 3·2^j` and `z_j ≤ 30`. So
  `3·(T^j s - s) ≥ 2^(L+5) - 19` for `1 ≤ j ≤ L+6`. This gives
  `drops s (Nat.size s) s = false` and `B ∈ TriplingMersenneSupport.S`.
* Lower arm. `T^4 B = (3B+2)/16 = 2^L` and `T^(j+4) B = 2^(L-j)` for `j ≤ L`, hence
  `T^(L+4) B = 1`.

Every statement quantifies over all such `L`; no bounded verification is used.
The offset orbit and its lift are the landed `TriplingMersenneOffsets.z`/`odds` and
`TriplingMersenneNoMeet.lift`. This file does not treat the wallet/rank wrapper or the
upper arm.
-/

namespace CollatzConjecture.TriplingDyadicPowerChartLower

open Function TriplingOneFamilySparseRequests TriplingMersenneOffsets

/-! ## The signed offset orbit of `11` -/

/-- One period of the offset orbit `15 → 21 → 30 → 15`, with its odd count. -/
theorem cycle {n : ℕ} (h : z 11 n = 15) :
    z 11 (n+1) = 21 ∧ z 11 (n+2) = 30 ∧ z 11 (n+3) = 15 ∧
      odds 11 (n+1) = odds 11 n + 1 ∧ odds 11 (n+2) = odds 11 n + 2 ∧
      odds 11 (n+3) = odds 11 n + 2 := by
  have h1 : z 11 (n+1) = 21 := by
    show step (z 11 n) = 21
    rw [h]; decide
  have h2 : z 11 (n+2) = 30 := by
    show step (z 11 (n+1)) = 30
    rw [h1]; decide
  have h3 : z 11 (n+3) = 15 := by
    show step (z 11 (n+2)) = 15
    rw [h2]; decide
  have o1 : odds 11 (n+1) = odds 11 n + 1 := by
    show odds 11 n + bit (z 11 n) = _
    rw [h]; rfl
  have o2 : odds 11 (n+2) = odds 11 n + 2 := by
    show odds 11 (n+1) + bit (z 11 (n+1)) = _
    rw [o1, h1]; rfl
  have o3 : odds 11 (n+3) = odds 11 n + 2 := by
    show odds 11 (n+2) + bit (z 11 (n+2)) = _
    rw [o2, h2]; rfl
  exact ⟨h1, h2, h3, o1, o2, o3⟩

theorem orbit0 (m : ℕ) : z 11 (1+3*m) = 15 ∧ odds 11 (1+3*m) = 1+2*m := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨-, -, h3, -, -, o3⟩ := cycle ih.1
    rw [show 1+3*(m+1) = 1+3*m+3 by ring]
    exact ⟨h3, by rw [o3, ih.2]; ring⟩

theorem orbit1 (m : ℕ) : z 11 (2+3*m) = 21 ∧ odds 11 (2+3*m) = 2+2*m := by
  obtain ⟨h0, o0⟩ := orbit0 m
  obtain ⟨h1, -, -, o1, -, -⟩ := cycle h0
  rw [show 2+3*m = 1+3*m+1 by ring, h1, o1, o0]
  exact ⟨rfl, by ring⟩

theorem orbit2 (m : ℕ) : z 11 (3+3*m) = 30 ∧ odds 11 (3+3*m) = 3+2*m := by
  obtain ⟨h0, o0⟩ := orbit0 m
  obtain ⟨-, h2, -, -, o2, -⟩ := cycle h0
  rw [show 3+3*m = 1+3*m+2 by ring, h2, o2, o0]
  exact ⟨rfl, by ring⟩

/-- Each complete `OOE` block multiplies the slope by `9/8`, and both nonempty proper
prefixes increase it. -/
theorem slope (m : ℕ) :
    3*2^(1+3*m) ≤ 2*3^(1+2*m) ∧ 3*2^(2+3*m) ≤ 2*3^(2+2*m) ∧
      3*2^(3+3*m) ≤ 2*3^(3+2*m) := by
  have key : 8^m ≤ 9^m := Nat.pow_le_pow_left (by norm_num) m
  have a1 : 2^(1+3*m) = 2*8^m := by rw [pow_add, pow_mul]; norm_num
  have a2 : 2^(2+3*m) = 4*8^m := by rw [pow_add, pow_mul]; norm_num
  have a3 : 2^(3+3*m) = 8*8^m := by rw [pow_add, pow_mul]; norm_num
  have b1 : 3^(1+2*m) = 3*9^m := by rw [pow_add, pow_mul]; norm_num
  have b2 : 3^(2+2*m) = 9*9^m := by rw [pow_add, pow_mul]; norm_num
  have b3 : 3^(3+2*m) = 27*9^m := by rw [pow_add, pow_mul]; norm_num
  rw [a1, a2, a3, b1, b2, b3]
  omega

/-- After time zero the model states are at least `-10` (`z ≤ 30`), and the slope
`3^(o_j)/2^j` is at least `3/2`. -/
theorem shape (j : ℕ) (hj : 1 ≤ j) : z 11 j ≤ 30 ∧ 3*2^j ≤ 2*3^(odds 11 j) := by
  obtain ⟨m, hm⟩ : ∃ m, j = 1+3*m ∨ j = 2+3*m ∨ j = 3+3*m := ⟨(j-1)/3, by omega⟩
  obtain ⟨s0, s1, s2⟩ := slope m
  rcases hm with rfl | rfl | rfl
  · rw [(orbit0 m).1, (orbit0 m).2]; exact ⟨by norm_num, s0⟩
  · rw [(orbit1 m).1, (orbit1 m).2]; exact ⟨by norm_num, s1⟩
  · rw [(orbit2 m).1, (orbit2 m).2]; exact ⟨by norm_num, s2⟩

/-! ## The signed model `-11/3 → -5 → -7 → -10 → -5` -/

/-- The signed odd-denominator model state at time `j`. -/
def model (j : ℕ) : ℚ := -((z 11 j : ℕ) : ℚ)/3

theorem model_values (m : ℕ) :
    model 0 = -11/3 ∧ model (1+3*m) = -5 ∧ model (2+3*m) = -7 ∧ model (3+3*m) = -10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show -((z 11 0 : ℕ) : ℚ)/3 = -11/3
    norm_num [z]
  · rw [model, (orbit0 m).1]; norm_num
  · rw [model, (orbit1 m).1]; norm_num
  · rw [model, (orbit2 m).1]; norm_num

/-- The model transitions are signed shortcut steps: odd letters `x ↦ (3x+1)/2` at
`-11/3`, `-5` and `-7`, and the even letter `x ↦ x/2` at `-10`. -/
theorem model_transitions :
    (3*(-11/3 : ℚ)+1)/2 = -5 ∧ (3*(-5 : ℚ)+1)/2 = -7 ∧ (3*(-7 : ℚ)+1)/2 = -10 ∧
      (-10 : ℚ)/2 = -5 := by
  norm_num

/-! ## The source orbit through the whole horizon -/

/-- The exact physical lift of the signed model. If `3s+11 = 2^E`, then for every
`j ≤ E`, `3·T^j(s) + z_j = 3^(o_j)·2^(E-j)`. -/
theorem source_lift {s E : ℕ} (hs : 3*s+11 = 2^E) (j : ℕ) (hj : j ≤ E) :
    3*shortcutStep^[j] s + z 11 j = 3^(odds 11 j)*2^(E-j) := by
  have h := TriplingMersenneNoMeet.lift (A := 1) (by simpa using hs) j hj
  simpa using h

/-- The displacement form: `T^j(s) = model_j + 2^E·3^(o_j)/(3·2^j)` for `j ≤ E`. -/
theorem displacement {s E : ℕ} (hs : 3*s+11 = 2^E) (j : ℕ) (hj : j ≤ E) :
    (shortcutStep^[j] s : ℚ) = model j + (2:ℚ)^E * 3^(odds 11 j) / (3 * 2^j) := by
  have hl := source_lift hs j hj
  have hq : (3:ℚ) * (shortcutStep^[j] s : ℚ) + (z 11 j : ℚ) =
      (3:ℚ)^(odds 11 j) * 2^(E-j) := by
    exact_mod_cast hl
  have hT : (shortcutStep^[j] s : ℚ) = ((3:ℚ)^(odds 11 j) * 2^(E-j) - z 11 j)/3 := by
    rw [← hq]; ring
  have hE : (2:ℚ)^E = 2^(E-j) * 2^j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hT, hE]
  unfold model
  field_simp
  ring

/-- No strict drop: for `1 ≤ j ≤ E`, `3·(T^j s - s) ≥ 2^(E-1) - 19`. -/
theorem no_drop {s E : ℕ} (hs : 3*s+11 = 2^E) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ E) :
    3*s + 2^(E-1) ≤ 3*shortcutStep^[j] s + 19 := by
  have hl := source_lift hs j hj
  obtain ⟨hz, hslope⟩ := shape j hj1
  have hmul : 3*2^E ≤ 2*(3^(odds 11 j)*2^(E-j)) := by
    have h := Nat.mul_le_mul_right (2^(E-j)) hslope
    calc 3*2^E = 3*2^j*2^(E-j) := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
      _ ≤ 2*3^(odds 11 j)*2^(E-j) := h
      _ = 2*(3^(odds 11 j)*2^(E-j)) := by ring
  have hE : 2^E = 2*2^(E-1) := by
    rw [← pow_succ']; congr 1; omega
  generalize 3^(odds 11 j)*2^(E-j) = Y at hl hmul
  omega

/-- The source has exactly `E-1` binary digits. -/
theorem size_eq {s E : ℕ} (hs : 3*s+11 = 2^E) (hE : 6 ≤ E) : Nat.size s = E-1 := by
  have e1 : 2^E = 4*2^(E-2) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
  have e2 : 2^(E-1) = 2*2^(E-2) := by
    rw [← pow_succ']; congr 1; omega
  have big : 16 ≤ 2^(E-2) := by
    calc (16:ℕ) = 2^4 := by norm_num
      _ ≤ 2^(E-2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have up : Nat.size s ≤ E-1 := Nat.size_le.mpr (by omega)
  have lo : E-2 < Nat.size s := Nat.lt_size.mpr (by omega)
  omega

/-- The bounded ordinary test never fires through any fuel `f ≤ E`. -/
theorem live {s E : ℕ} (hs : 3*s+11 = 2^E) (hE : 6 ≤ E) {f : ℕ} (hf : f ≤ E) :
    drops s f s = false := by
  rw [TriplingDeepRowZeroWindow.dropsFalseIff]
  rintro i hi ⟨-, lt⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact lt_irrefl _ lt
  · have h := no_drop hs i hpos (by omega)
    have big : 32 ≤ 2^(E-1) := by
      calc (32:ℕ) = 2^5 := by norm_num
        _ ≤ 2^(E-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-! ## The dyadic power chart -/

/-- `2^L ≡ 2 (mod 27)` for `L ≡ 1 (mod 18)`. -/
theorem pow_mod {L : ℕ} (hmod : L % 18 = 1) : 2^L % 27 = 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, L = 1+18*q := ⟨L/18, by omega⟩
  have period : 2^18 ≡ 1 [MOD 27] := by decide
  have h : 2^(1+18*q) ≡ 2 [MOD 27] := by
    rw [pow_add, pow_one, pow_mul]
    simpa only [one_pow, Nat.mul_one] using (Nat.ModEq.refl 2).mul (period.pow q)
  exact h

theorem pow_big {L : ℕ} (hL : 19 ≤ L) : 524288 ≤ 2^L := by
  calc (524288:ℕ) = 2^19 := by norm_num
    _ ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hL

/-- The literal row zero of the paper request table. -/
def rowZero : RequestRay := ⟨615,576,154,144⟩

theorem rowZero_mem : rowZero ∈ TriplingMersenneSupport.paperRequests :=
  List.mem_append_left _
    (show rowZero ∈ TriplingMersenneSupport.initialRequests from List.Mem.head _)

/-- `B = 10+144k` with `k = (2^L-2)/27 ≥ 1`. -/
theorem parent_formula {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) :
    (16*2^L-2)/3 = 10+144*((2^L-2)/27) ∧ 1 ≤ (2^L-2)/27 := by
  have h := pow_mod hmod
  have b := pow_big hL
  omega

/-- Row zero at cofactor `t = (2^L-2)/27-1` has parent `B`. -/
theorem rowZero_parent {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) :
    parent rowZero ((2^L-2)/27-1) = (16*2^L-2)/3 := by
  have h := pow_mod hmod
  have b := pow_big hL
  show 154+144*((2^L-2)/27-1) = (16*2^L-2)/3
  omega

/-- Its source is `s = 4B-1`. -/
theorem rowZero_source {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) :
    source rowZero ((2^L-2)/27-1) = 4*((16*2^L-2)/3)-1 := by
  have h := pow_mod hmod
  have b := pow_big hL
  show 615+576*((2^L-2)/27-1) = 4*((16*2^L-2)/3)-1
  omega

/-- `3s+11 = 2^(L+6)`, that is `s = (2^(L+6)-11)/3`. -/
theorem source_identity {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) :
    3*(4*((16*2^L-2)/3)-1)+11 = 2^(L+6) ∧ 4*((16*2^L-2)/3)-1 = (2^(L+6)-11)/3 := by
  have h := pow_mod hmod
  have b := pow_big hL
  have e6 : 2^(L+6) = 64*2^L := by rw [pow_add]; ring
  omega

/-- `Nat.size s = L+5`. -/
theorem source_size {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) :
    Nat.size (4*((16*2^L-2)/3)-1) = L+5 := by
  rw [size_eq (source_identity hL hmod).1 (by omega)]
  omega

/-- No strict drop through the entire horizon:
`3·(T^j s - s) ≥ 2^(L+5) - 19` for every `1 ≤ j ≤ L+6`. -/
theorem source_no_drop {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) (j : ℕ)
    (hj1 : 1 ≤ j) (hj : j ≤ L+6) :
    3*(4*((16*2^L-2)/3)-1) + 2^(L+5) ≤
      3*shortcutStep^[j] (4*((16*2^L-2)/3)-1) + 19 :=
  no_drop (source_identity hL hmod).1 j hj1 hj

/-- The source orbit stays strictly above `s` for `1 ≤ j ≤ L+6`. -/
theorem source_gt {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) (j : ℕ)
    (hj1 : 1 ≤ j) (hj : j ≤ L+6) :
    4*((16*2^L-2)/3)-1 < shortcutStep^[j] (4*((16*2^L-2)/3)-1) := by
  have h := source_no_drop hL hmod j hj1 hj
  have big : 32 ≤ 2^(L+5) := by
    calc (32:ℕ) = 2^5 := by norm_num
      _ ≤ 2^(L+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The displacement form at the chart source, for every `j ≤ L+6`:
`T^j(s) = model_j + 2^(L+6)·3^(o_j)/(3·2^j)`. -/
theorem source_displacement {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) (j : ℕ)
    (hj : j ≤ L+6) :
    (shortcutStep^[j] (4*((16*2^L-2)/3)-1) : ℚ) =
      model j + (2:ℚ)^(L+6) * 3^(odds 11 j) / (3 * 2^j) :=
  displacement (source_identity hL hmod).1 j hj

/-- The row-zero source survives its full binary-length horizon. -/
theorem source_live {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) :
    drops (4*((16*2^L-2)/3)-1) (Nat.size (4*((16*2^L-2)/3)-1))
      (4*((16*2^L-2)/3)-1) = false := by
  rw [source_size hL hmod]
  exact live (source_identity hL hmod).1 (by omega) (by omega)

/-- Actual paper membership: `B = (16·2^L-2)/3 ∈ TriplingMersenneSupport.S`. -/
theorem in_S {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) :
    TriplingMersenneSupport.S ((16*2^L-2)/3) := by
  unfold TriplingMersenneSupport.S
  rw [← rowZero_parent hL hmod]
  apply sparse_of_request rowZero_mem (by decide)
  · rw [rowZero_parent hL hmod, (parent_formula hL hmod).1]
    omega
  · rw [rowZero_source hL hmod]
    exact source_live hL hmod

/-- The same membership through the landed `sparse_of_row_zero`. -/
theorem in_S' {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) :
    TriplingMersenneSupport.S ((16*2^L-2)/3) := by
  have hp := (parent_formula hL hmod)
  apply TriplingMersenneSupport.sparse_of_row_zero
  · rw [hp.1]; omega
  · rw [hp.1]; omega
  · exact source_live hL hmod

/-! ## The lower arm -/

/-- `T^4 B = (3B+2)/16 = 2^L`. -/
theorem lower_four {L : ℕ} (hmod : L % 18 = 1) :
    shortcutStep^[4] ((16*2^L-2)/3) = 2^L ∧ (3*((16*2^L-2)/3)+2)/16 = 2^L := by
  have h := pow_mod hmod
  generalize 2^L = N at h ⊢
  have e1 : shortcutStep ((16*N-2)/3) = 72*((N-2)/27)+5 := by
    rw [TriplingDeepRowZeroWindow.stepEven (x := (16*N-2)/3) (by omega)]; omega
  have e2 : shortcutStep (72*((N-2)/27)+5) = 4*N := by
    rw [TriplingDeepRowZeroWindow.stepOdd (x := 72*((N-2)/27)+5) (by omega)]; omega
  have e3 : shortcutStep (4*N) = 2*N := by
    rw [TriplingDeepRowZeroWindow.stepEven (x := 4*N) (by omega)]; omega
  have e4 : shortcutStep (2*N) = N := by
    rw [TriplingDeepRowZeroWindow.stepEven (x := 2*N) (by omega)]; omega
  refine ⟨?_, by omega⟩
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep ((16*N-2)/3)))) = N
  rw [e1, e2, e3, e4]

/-- `d` halvings: `T^d (2^d·y) = y`. -/
theorem halve (y : ℕ) : ∀ d, shortcutStep^[d] (2^d * y) = y
  | 0 => by simp
  | d+1 => by
    have e : 2^(d+1) * y = 2 * (2^d * y) := by rw [pow_succ]; ring
    have h : shortcutStep (2^(d+1) * y) = 2^d * y := by
      rw [e, TriplingDeepRowZeroWindow.stepEven (x := 2 * (2^d * y)) (by omega)]
      omega
    rw [iterate_succ_apply, h]
    exact halve y d

/-- The whole lower arm: `T^(j+4) B = 2^(L-j)` for every `j ≤ L`. -/
theorem lower_iterate {L : ℕ} (hmod : L % 18 = 1) (j : ℕ) (hj : j ≤ L) :
    shortcutStep^[j+4] ((16*2^L-2)/3) = 2^(L-j) := by
  rw [iterate_add_apply, (lower_four hmod).1]
  have e : 2^L = 2^j * 2^(L-j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [e, halve]

/-- The lower arm reaches `1`: `T^(L+4) B = 1`. -/
theorem lower_arm {L : ℕ} (hmod : L % 18 = 1) :
    shortcutStep^[L+4] ((16*2^L-2)/3) = 1 := by
  rw [lower_iterate hmod L le_rfl, Nat.sub_self, pow_zero]

/-- The full-horizon chart of n-cfb633549a: for every `L ≥ 19` with `L ≡ 1 (mod 18)`,
`B = (16·2^L-2)/3` is an actual paper parent and `T^(L+4) B = 1`. -/
theorem chart {L : ℕ} (hL : 19 ≤ L) (hmod : L % 18 = 1) :
    TriplingMersenneSupport.S ((16*2^L-2)/3) ∧ shortcutStep^[L+4] ((16*2^L-2)/3) = 1 :=
  ⟨in_S hL hmod, lower_arm hmod⟩

#print axioms source_lift
#print axioms displacement
#print axioms no_drop
#print axioms source_size
#print axioms source_no_drop
#print axioms source_gt
#print axioms source_displacement
#print axioms source_live
#print axioms in_S
#print axioms in_S'
#print axioms lower_four
#print axioms lower_iterate
#print axioms lower_arm
#print axioms chart

end CollatzConjecture.TriplingDyadicPowerChartLower
