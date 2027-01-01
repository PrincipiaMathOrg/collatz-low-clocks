set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3906.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3906, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3906 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3906.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3906

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 3906: u = 0 + 3906*2 = 7812, B = 4499794, arrivals 165/165. -/
theorem cell0_arrivals :
    iter 165 4499794 = 1 ∧ iter 165 40498145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4499794 ↔ P 40498145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 47. -/
theorem cell0_meet : iter 99 4499794 = iter 99 40498145 := by
  decide +kernel
/-- Cell 1 at j = 3906: u = 1 + 3906*4 = 15625, B = 9000082, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 9000082 = 1 ∧ iter 77 81000737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9000082 ↔ P 81000737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 1013654. -/
theorem cell1_meet : iter 19 9000082 = iter 19 81000737 := by
  decide +kernel
/-- Cell 2 at j = 3906: u = 7 + 3906*8 = 31255, B = 18002962, arrivals 94/167. -/
theorem cell2_arrivals :
    iter 94 18002962 = 1 ∧ iter 167 162026657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18002962 ↔ P 162026657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18002962 ≠ iter k 162026657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3906: u = 11 + 3906*16 = 62507, B = 36004114, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 36004114 = 1 ∧ iter 168 324037025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36004114 ↔ P 324037025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 3863. -/
theorem cell3_meet : iter 75 36004114 = iter 75 324037025 := by
  decide +kernel
/-- Cell 4 at j = 3906: u = 19 + 3906*32 = 125011, B = 72006418, arrivals 80/169. -/
theorem cell4_arrivals :
    iter 80 72006418 = 1 ∧ iter 169 648057761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72006418 ↔ P 648057761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72006418 ≠ iter k 648057761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3906: u = 3 + 3906*64 = 249987, B = 143992594, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 143992594 = 1 ∧ iter 170 1295933345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143992594 ↔ P 1295933345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 5772719. -/
theorem cell5_meet : iter 30 143992594 = iter 30 1295933345 := by
  decide +kernel
/-- Cell 6 at j = 3906: u = 99 + 3906*128 = 500067, B = 288038674, arrivals 236/171. -/
theorem cell6_arrivals :
    iter 236 288038674 = 1 ∧ iter 171 2592348065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288038674 ↔ P 2592348065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 288038674 ≠ iter k 2592348065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3906: u = 35 + 3906*256 = 999971, B = 575983378, arrivals 172/99. -/
theorem cell7_arrivals :
    iter 172 575983378 = 1 ∧ iter 99 5183850401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575983378 ↔ P 5183850401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 575983378 ≠ iter k 5183850401 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3906: u = 419 + 3906*512 = 2000291, B = 1152167698, arrivals 119/173. -/
theorem cell8_arrivals :
    iter 119 1152167698 = 1 ∧ iter 173 10369509281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152167698 ↔ P 10369509281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 1152167698 = iter 172 10369509281 := by
  decide +kernel
/-- Cell 9 at j = 3906: u = 675 + 3906*1024 = 4000419, B = 2304241426, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2304241426 = 1 ∧ iter 120 20738172833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2304241426 ↔ P 20738172833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 69283442. -/
theorem cell9_meet : iter 32 2304241426 = iter 32 20738172833 := by
  decide +kernel
/-- Cell 10 at j = 3906: u = 163 + 3906*2048 = 7999651, B = 4607799058, arrivals 102/267. -/
theorem cell10_arrivals :
    iter 102 4607799058 = 1 ∧ iter 267 41470191521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4607799058 ↔ P 41470191521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4607799058 ≠ iter k 41470191521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3906: u = 1187 + 3906*4096 = 16000163, B = 9216093970, arrivals 103/138. -/
theorem cell11_arrivals :
    iter 103 9216093970 = 1 ∧ iter 138 82944845729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9216093970 ↔ P 82944845729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9216093970 ≠ iter k 82944845729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3906: u = 7331 + 3906*8192 = 32005283, B = 18435043090, arrivals 242/93. -/
theorem cell12_arrivals :
    iter 242 18435043090 = 1 ∧ iter 93 165915387809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18435043090 ↔ P 165915387809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18435043090 ≠ iter k 165915387809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3906: u = 3235 + 3906*16384 = 63999139, B = 36863504146, arrivals 121/173. -/
theorem cell13_arrivals :
    iter 121 36863504146 = 1 ∧ iter 173 331771537313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36863504146 ↔ P 331771537313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 36863504146 = iter 172 331771537313 := by
  decide +kernel
/-- Cell 14 at j = 3906: u = 11427 + 3906*32768 = 128003235, B = 73729863442, arrivals 179/160. -/
theorem cell14_arrivals :
    iter 179 73729863442 = 1 ∧ iter 160 663568770977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73729863442 ↔ P 663568770977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73729863442 ≠ iter k 663568770977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3906: u = 27811 + 3906*131072 = 511995043, B = 294909144850, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 294909144850 = 1 ∧ iter 192 2654182303649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294909144850 ↔ P 2654182303649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 911. -/
theorem cell16_meet : iter 163 294909144850 = iter 163 2654182303649 := by
  decide +kernel
/-- Cell 17 at j = 3906: u = 224419 + 3906*262144 = 1024158883, B = 589915516690, arrivals 128/247. -/
theorem cell17_arrivals :
    iter 128 589915516690 = 1 ∧ iter 247 5309239650209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589915516690 ↔ P 5309239650209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 589915516690 ≠ iter k 5309239650209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3906: u = 93347 + 3906*524288 = 2047962275, B = 1179626270482, arrivals 183/183. -/
theorem cell18_arrivals :
    iter 183 1179626270482 = 1 ∧ iter 183 10616636434337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179626270482 ↔ P 10616636434337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 52665032. -/
theorem cell18_meet : iter 62 1179626270482 = iter 62 10616636434337 := by
  decide +kernel
/-- Cell 28 at j = 3906: u = 409824419 + 3906*452984832 = 1769768578211, B = 1019386701049618, arrivals 356/356. -/
theorem cell28_arrivals :
    iter 356 1019386701049618 = 1 ∧ iter 356 9174480309446561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019386701049618 ↔ P 9174480309446561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 767132793218. -/
theorem cell28_meet : iter 50 1019386701049618 = iter 50 9174480309446561 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3906: [2, 4, 6, 7, 10, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18002962 ≠ iter k 162026657 ∧
    iter k 72006418 ≠ iter k 648057761 ∧
    iter k 288038674 ≠ iter k 2592348065 ∧
    iter k 575983378 ≠ iter k 5183850401 ∧
    iter k 4607799058 ≠ iter k 41470191521 ∧
    iter k 9216093970 ≠ iter k 82944845729 ∧
    iter k 18435043090 ≠ iter k 165915387809 ∧
    iter k 73729863442 ≠ iter k 663568770977 ∧
    iter k 589915516690 ≠ iter k 5309239650209 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3906
