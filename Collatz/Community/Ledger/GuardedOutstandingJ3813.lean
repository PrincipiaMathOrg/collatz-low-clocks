set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3813.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3813, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3813 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3813.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3813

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










/-- Cell 0 at j = 3813: u = 0 + 3813*2 = 7626, B = 4392658, arrivals 146/146. -/
theorem cell0_arrivals :
    iter 146 4392658 = 1 ∧ iter 146 39533921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4392658 ↔ P 39533921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 1343. -/
theorem cell0_meet : iter 83 4392658 = iter 83 39533921 := by
  decide +kernel
/-- Cell 1 at j = 3813: u = 1 + 3813*4 = 15253, B = 8785810, arrivals 158/115. -/
theorem cell1_arrivals :
    iter 158 8785810 = 1 ∧ iter 115 79072289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8785810 ↔ P 79072289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8785810 ≠ iter k 79072289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3813: u = 7 + 3813*8 = 30511, B = 17574418, arrivals 86/213. -/
theorem cell2_arrivals :
    iter 86 17574418 = 1 ∧ iter 213 158169761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17574418 ↔ P 158169761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17574418 ≠ iter k 158169761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3813: u = 11 + 3813*16 = 61019, B = 35147026, arrivals 87/117. -/
theorem cell3_arrivals :
    iter 87 35147026 = 1 ∧ iter 117 316323233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35147026 ↔ P 316323233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 35147026 = iter 116 316323233 := by
  decide +kernel
/-- Cell 4 at j = 3813: u = 19 + 3813*32 = 122035, B = 70292242, arrivals 150/118. -/
theorem cell4_arrivals :
    iter 150 70292242 = 1 ∧ iter 118 632630177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70292242 ↔ P 632630177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 70292242 = iter 149 632630177 := by
  decide +kernel
/-- Cell 5 at j = 3813: u = 3 + 3813*64 = 244035, B = 140564242, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 140564242 = 1 ∧ iter 105 1265078177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140564242 ↔ P 1265078177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 50, value 2856080. -/
theorem cell5_meet : iter 50 140564242 = iter 50 1265078177 := by
  decide +kernel
/-- Cell 6 at j = 3813: u = 99 + 3813*128 = 488163, B = 281181970, arrivals 136/144. -/
theorem cell6_arrivals :
    iter 136 281181970 = 1 ∧ iter 144 2530637729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281181970 ↔ P 2530637729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 281181970 = iter 143 2530637729 := by
  decide +kernel
/-- Cell 7 at j = 3813: u = 35 + 3813*256 = 976163, B = 562269970, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 562269970 = 1 ∧ iter 153 5060429729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562269970 ↔ P 5060429729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 51, value 634700. -/
theorem cell7_meet : iter 51 562269970 = iter 51 5060429729 := by
  decide +kernel
/-- Cell 8 at j = 3813: u = 419 + 3813*512 = 1952675, B = 1124740882, arrivals 154/192. -/
theorem cell8_arrivals :
    iter 154 1124740882 = 1 ∧ iter 192 10122667937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124740882 ↔ P 10122667937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 1124740882 = iter 191 10122667937 := by
  decide +kernel
/-- Cell 9 at j = 3813: u = 675 + 3813*1024 = 3905187, B = 2249387794, arrivals 93/155. -/
theorem cell9_arrivals :
    iter 93 2249387794 = 1 ∧ iter 155 20244490145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2249387794 ↔ P 20244490145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2249387794 = iter 154 20244490145 := by
  decide +kernel
/-- Cell 10 at j = 3813: u = 163 + 3813*2048 = 7809187, B = 4498091794, arrivals 156/148. -/
theorem cell10_arrivals :
    iter 156 4498091794 = 1 ∧ iter 148 40482826145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4498091794 ↔ P 40482826145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4498091794 = iter 155 40482826145 := by
  decide +kernel
/-- Cell 11 at j = 3813: u = 1187 + 3813*4096 = 15619235, B = 8996679442, arrivals 149/157. -/
theorem cell11_arrivals :
    iter 149 8996679442 = 1 ∧ iter 157 80970114977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8996679442 ↔ P 80970114977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 8996679442 = iter 156 80970114977 := by
  decide +kernel
/-- Cell 12 at j = 3813: u = 7331 + 3813*8192 = 31243427, B = 17996214034, arrivals 96/215. -/
theorem cell12_arrivals :
    iter 96 17996214034 = 1 ∧ iter 215 161965926305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17996214034 ↔ P 161965926305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17996214034 ≠ iter k 161965926305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3813: u = 3235 + 3813*16384 = 62475427, B = 35985846034, arrivals 132/216. -/
theorem cell13_arrivals :
    iter 132 35985846034 = 1 ∧ iter 216 323872614305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35985846034 ↔ P 323872614305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 35985846034 = iter 215 323872614305 := by
  decide +kernel
/-- Cell 14 at j = 3813: u = 11427 + 3813*32768 = 124955811, B = 71974547218, arrivals 171/95. -/
theorem cell14_arrivals :
    iter 171 71974547218 = 1 ∧ iter 95 647770924961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71974547218 ↔ P 647770924961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 71974547218 = iter 170 647770924961 := by
  decide +kernel
/-- Cell 16 at j = 3813: u = 27811 + 3813*131072 = 499805347, B = 287887879954, arrivals 219/230. -/
theorem cell16_arrivals :
    iter 219 287887879954 = 1 ∧ iter 230 2590990919585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287887879954 ↔ P 2590990919585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 287887879954 ≠ iter k 2590990919585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3813: u = 224419 + 3813*262144 = 999779491, B = 575872986898, arrivals 239/147. -/
theorem cell17_arrivals :
    iter 239 575872986898 = 1 ∧ iter 147 5182856882081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575872986898 ↔ P 5182856882081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 575872986898 = iter 238 5182856882081 := by
  decide +kernel
/-- Cell 18 at j = 3813: u = 93347 + 3813*524288 = 1999203491, B = 1151541210898, arrivals 164/156. -/
theorem cell18_arrivals :
    iter 164 1151541210898 = 1 ∧ iter 156 10363870898081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151541210898 ↔ P 10363870898081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1151541210898 = iter 163 10363870898081 := by
  decide +kernel
/-- Cell 28 at j = 3813: u = 409824419 + 3813*452984832 = 1727640988835, B = 995121209569042, arrivals 207/153. -/
theorem cell28_arrivals :
    iter 207 995121209569042 = 1 ∧ iter 153 8956090886121377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995121209569042 ↔ P 8956090886121377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 995121209569042 = iter 206 8956090886121377 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3813: [1, 2, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8785810 ≠ iter k 79072289 ∧
    iter k 17574418 ≠ iter k 158169761 ∧
    iter k 17996214034 ≠ iter k 161965926305 ∧
    iter k 287887879954 ≠ iter k 2590990919585 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3813
