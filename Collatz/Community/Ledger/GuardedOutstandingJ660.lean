set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 660.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 660, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 660 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 660.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ660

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










/-- Cell 0 at j = 660: u = 0 + 660*2 = 1320, B = 760402, arrivals 61/137. -/
theorem cell0_arrivals :
    iter 61 760402 = 1 ∧ iter 137 6843617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760402 ↔ P 6843617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 760402 = iter 136 6843617 := by
  decide +kernel
/-- Cell 1 at j = 660: u = 1 + 660*4 = 2641, B = 1521298, arrivals 73/57. -/
theorem cell1_arrivals :
    iter 73 1521298 = 1 ∧ iter 57 13691681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1521298 ↔ P 13691681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 72, value 2. -/
theorem cell1_meet : iter 72 1521298 = iter 72 13691681 := by
  decide +kernel
/-- Cell 2 at j = 660: u = 7 + 660*8 = 5287, B = 3045394, arrivals 109/185. -/
theorem cell2_arrivals :
    iter 109 3045394 = 1 ∧ iter 185 27408545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3045394 ↔ P 27408545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 184, value 2. -/
theorem cell2_meet : iter 184 3045394 = iter 184 27408545 := by
  decide +kernel
/-- Cell 3 at j = 660: u = 11 + 660*16 = 10571, B = 6088978, arrivals 186/91. -/
theorem cell3_arrivals :
    iter 186 6088978 = 1 ∧ iter 91 54800801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6088978 ↔ P 54800801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6088978 ≠ iter k 54800801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 660: u = 19 + 660*32 = 21139, B = 12176146, arrivals 149/92. -/
theorem cell4_arrivals :
    iter 149 12176146 = 1 ∧ iter 92 109585313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12176146 ↔ P 109585313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12176146 ≠ iter k 109585313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 660: u = 3 + 660*64 = 42243, B = 24332050, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 24332050 = 1 ∧ iter 112 218988449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24332050 ↔ P 218988449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 5202569. -/
theorem cell5_meet : iter 26 24332050 = iter 26 218988449 := by
  decide +kernel
/-- Cell 6 at j = 660: u = 99 + 660*128 = 84579, B = 48717586, arrivals 189/189. -/
theorem cell6_arrivals :
    iter 189 48717586 = 1 ∧ iter 189 438458273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48717586 ↔ P 438458273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 976556. -/
theorem cell6_meet : iter 31 48717586 = iter 31 438458273 := by
  decide +kernel
/-- Cell 7 at j = 660: u = 35 + 660*256 = 168995, B = 97341202, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 97341202 = 1 ∧ iter 125 876070817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97341202 ↔ P 876070817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9745112. -/
theorem cell7_meet : iter 16 97341202 = iter 16 876070817 := by
  decide +kernel
/-- Cell 8 at j = 660: u = 419 + 660*512 = 338339, B = 194883346, arrivals 134/115. -/
theorem cell8_arrivals :
    iter 134 194883346 = 1 ∧ iter 115 1753950113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194883346 ↔ P 1753950113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 194883346 ≠ iter k 1753950113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 660: u = 675 + 660*1024 = 676515, B = 389672722, arrivals 165/165. -/
theorem cell9_arrivals :
    iter 165 389672722 = 1 ∧ iter 165 3507054497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389672722 ↔ P 3507054497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 6943169. -/
theorem cell9_meet : iter 28 389672722 = iter 28 3507054497 := by
  decide +kernel
/-- Cell 10 at j = 660: u = 163 + 660*2048 = 1351843, B = 778661650, arrivals 147/220. -/
theorem cell10_arrivals :
    iter 147 778661650 = 1 ∧ iter 220 7007954849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778661650 ↔ P 7007954849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 778661650 ≠ iter k 7007954849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 660: u = 1187 + 660*4096 = 2704547, B = 1557819154, arrivals 121/183. -/
theorem cell11_arrivals :
    iter 121 1557819154 = 1 ∧ iter 183 14020372385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1557819154 ↔ P 14020372385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 1557819154 = iter 182 14020372385 := by
  decide +kernel
/-- Cell 12 at j = 660: u = 7331 + 660*8192 = 5414051, B = 3118493458, arrivals 100/119. -/
theorem cell12_arrivals :
    iter 100 3118493458 = 1 ∧ iter 119 28066441121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3118493458 ↔ P 28066441121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3118493458 ≠ iter k 28066441121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 660: u = 3235 + 660*16384 = 10816675, B = 6230404882, arrivals 215/215. -/
theorem cell13_arrivals :
    iter 215 6230404882 = 1 ∧ iter 215 56073643937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6230404882 ↔ P 56073643937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 4688651. -/
theorem cell13_meet : iter 50 6230404882 = iter 50 56073643937 := by
  decide +kernel
/-- Cell 14 at j = 660: u = 11427 + 660*32768 = 21638307, B = 12463664914, arrivals 94/197. -/
theorem cell14_arrivals :
    iter 94 12463664914 = 1 ∧ iter 197 112172984225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12463664914 ↔ P 112172984225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12463664914 ≠ iter k 112172984225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 660: u = 27811 + 660*131072 = 86535331, B = 49844350738, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 49844350738 = 1 ∧ iter 126 448599156641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49844350738 ↔ P 448599156641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 95, value 11153. -/
theorem cell16_meet : iter 95 49844350738 = iter 95 448599156641 := by
  decide +kernel
/-- Cell 17 at j = 660: u = 224419 + 660*262144 = 173239459, B = 99785928466, arrivals 170/265. -/
theorem cell17_arrivals :
    iter 170 99785928466 = 1 ∧ iter 265 898073356193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99785928466 ↔ P 898073356193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 99785928466 ≠ iter k 898073356193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 660: u = 93347 + 660*524288 = 346123427, B = 199367094034, arrivals 201/128. -/
theorem cell18_arrivals :
    iter 201 199367094034 = 1 ∧ iter 128 1794303846305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199367094034 ↔ P 1794303846305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 199367094034 ≠ iter k 1794303846305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 660: u = 409824419 + 660*452984832 = 299379813539, B = 172442772598546, arrivals 163/176. -/
theorem cell28_arrivals :
    iter 163 172442772598546 = 1 ∧ iter 176 1551984953386913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172442772598546 ↔ P 1551984953386913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 172442772598546 ≠ iter k 1551984953386913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 660: [3, 4, 8, 10, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6088978 ≠ iter k 54800801 ∧
    iter k 12176146 ≠ iter k 109585313 ∧
    iter k 194883346 ≠ iter k 1753950113 ∧
    iter k 778661650 ≠ iter k 7007954849 ∧
    iter k 3118493458 ≠ iter k 28066441121 ∧
    iter k 12463664914 ≠ iter k 112172984225 ∧
    iter k 99785928466 ≠ iter k 898073356193 ∧
    iter k 199367094034 ≠ iter k 1794303846305 ∧
    iter k 172442772598546 ≠ iter k 1551984953386913 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ660
