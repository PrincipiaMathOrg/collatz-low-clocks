set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2509.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2509, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2509 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2509.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2509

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










/-- Cell 0 at j = 2509: u = 0 + 2509*2 = 5018, B = 2890450, arrivals 139/139. -/
theorem cell0_arrivals :
    iter 139 2890450 = 1 ∧ iter 139 26014049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2890450 ↔ P 26014049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 73, value 47. -/
theorem cell0_meet : iter 73 2890450 = iter 73 26014049 := by
  decide +kernel
/-- Cell 1 at j = 2509: u = 1 + 2509*4 = 10037, B = 5781394, arrivals 83/140. -/
theorem cell1_arrivals :
    iter 83 5781394 = 1 ∧ iter 140 52032545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5781394 ↔ P 52032545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5781394 ≠ iter k 52032545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2509: u = 7 + 2509*8 = 20079, B = 11565586, arrivals 114/141. -/
theorem cell2_arrivals :
    iter 114 11565586 = 1 ∧ iter 141 104090273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11565586 ↔ P 104090273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11565586 ≠ iter k 104090273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2509: u = 11 + 2509*16 = 40155, B = 23129362, arrivals 188/142. -/
theorem cell3_arrivals :
    iter 188 23129362 = 1 ∧ iter 142 208164257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23129362 ↔ P 208164257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 187, value 2. -/
theorem cell3_meet : iter 187 23129362 = iter 187 208164257 := by
  decide +kernel
/-- Cell 4 at j = 2509: u = 19 + 2509*32 = 80307, B = 46256914, arrivals 124/170. -/
theorem cell4_arrivals :
    iter 124 46256914 = 1 ∧ iter 170 416312225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46256914 ↔ P 416312225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 46256914 = iter 169 416312225 := by
  decide +kernel
/-- Cell 5 at j = 2509: u = 3 + 2509*64 = 160579, B = 92493586, arrivals 144/125. -/
theorem cell5_arrivals :
    iter 144 92493586 = 1 ∧ iter 125 832442273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92493586 ↔ P 832442273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 92493586 ≠ iter k 832442273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2509: u = 99 + 2509*128 = 321251, B = 185040658, arrivals 153/126. -/
theorem cell6_arrivals :
    iter 153 185040658 = 1 ∧ iter 126 1665365921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185040658 ↔ P 1665365921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 185040658 ≠ iter k 1665365921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2509: u = 35 + 2509*256 = 642339, B = 369987346, arrivals 92/81. -/
theorem cell7_arrivals :
    iter 92 369987346 = 1 ∧ iter 81 3329886113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369987346 ↔ P 3329886113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 369987346 ≠ iter k 3329886113 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2509: u = 419 + 2509*512 = 1285027, B = 740175634, arrivals 109/147. -/
theorem cell8_arrivals :
    iter 109 740175634 = 1 ∧ iter 147 6661580705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740175634 ↔ P 6661580705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 146, value 2. -/
theorem cell8_meet : iter 146 740175634 = iter 146 6661580705 := by
  decide +kernel
/-- Cell 9 at j = 2509: u = 675 + 2509*1024 = 2569891, B = 1480257298, arrivals 148/129. -/
theorem cell9_arrivals :
    iter 148 1480257298 = 1 ∧ iter 129 13322315681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1480257298 ↔ P 13322315681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1480257298 ≠ iter k 13322315681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2509: u = 163 + 2509*2048 = 5138595, B = 2959830802, arrivals 149/130. -/
theorem cell10_arrivals :
    iter 149 2959830802 = 1 ∧ iter 130 26638477217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2959830802 ↔ P 26638477217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2959830802 ≠ iter k 26638477217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2509: u = 1187 + 2509*4096 = 10278051, B = 5920157458, arrivals 226/215. -/
theorem cell11_arrivals :
    iter 226 5920157458 = 1 ∧ iter 215 53281417121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5920157458 ↔ P 53281417121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5920157458 ≠ iter k 53281417121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2509: u = 7331 + 2509*8192 = 20561059, B = 11843170066, arrivals 113/113. -/
theorem cell12_arrivals :
    iter 113 11843170066 = 1 ∧ iter 113 106588530593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11843170066 ↔ P 106588530593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 501896. -/
theorem cell12_meet : iter 70 11843170066 = iter 70 106588530593 := by
  decide +kernel
/-- Cell 13 at j = 2509: u = 3235 + 2509*16384 = 41110691, B = 23679758098, arrivals 236/179. -/
theorem cell13_arrivals :
    iter 236 23679758098 = 1 ∧ iter 179 213117822881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23679758098 ↔ P 213117822881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23679758098 ≠ iter k 213117822881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2509: u = 11427 + 2509*32768 = 82226339, B = 47362371346, arrivals 210/172. -/
theorem cell14_arrivals :
    iter 210 47362371346 = 1 ∧ iter 172 426261342113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47362371346 ↔ P 426261342113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 47362371346 = iter 209 426261342113 := by
  decide +kernel
/-- Cell 16 at j = 2509: u = 27811 + 2509*131072 = 328887459, B = 189439176466, arrivals 117/182. -/
theorem cell16_arrivals :
    iter 117 189439176466 = 1 ∧ iter 182 1704952588193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189439176466 ↔ P 1704952588193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 189439176466 ≠ iter k 1704952588193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2509: u = 224419 + 2509*262144 = 657943715, B = 378975579922, arrivals 121/240. -/
theorem cell17_arrivals :
    iter 121 378975579922 = 1 ∧ iter 240 3410780219297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378975579922 ↔ P 3410780219297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 378975579922 ≠ iter k 3410780219297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2509: u = 93347 + 2509*524288 = 1315531939, B = 757746396946, arrivals 176/222. -/
theorem cell18_arrivals :
    iter 176 757746396946 = 1 ∧ iter 222 6819717572513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757746396946 ↔ P 6819717572513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 757746396946 = iter 221 6819717572513 := by
  decide +kernel
/-- Cell 28 at j = 2509: u = 409824419 + 2509*452984832 = 1136948767907, B = 654882490314514, arrivals 124/162. -/
theorem cell28_arrivals :
    iter 124 654882490314514 = 1 ∧ iter 162 5893942412830625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654882490314514 ↔ P 5893942412830625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 161, value 2. -/
theorem cell28_meet : iter 161 654882490314514 = iter 161 5893942412830625 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2509: [1, 2, 5, 6, 7, 9, 10, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5781394 ≠ iter k 52032545 ∧
    iter k 11565586 ≠ iter k 104090273 ∧
    iter k 92493586 ≠ iter k 832442273 ∧
    iter k 185040658 ≠ iter k 1665365921 ∧
    iter k 369987346 ≠ iter k 3329886113 ∧
    iter k 1480257298 ≠ iter k 13322315681 ∧
    iter k 2959830802 ≠ iter k 26638477217 ∧
    iter k 5920157458 ≠ iter k 53281417121 ∧
    iter k 23679758098 ≠ iter k 213117822881 ∧
    iter k 189439176466 ≠ iter k 1704952588193 ∧
    iter k 378975579922 ≠ iter k 3410780219297 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2509
