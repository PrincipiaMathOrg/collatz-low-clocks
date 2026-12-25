set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2694.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2694, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2694 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2694.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2694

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










/-- Cell 0 at j = 2694: u = 0 + 2694*2 = 5388, B = 3103570, arrivals 63/109. -/
theorem cell0_arrivals :
    iter 63 3103570 = 1 ∧ iter 109 27932129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3103570 ↔ P 27932129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3103570 = iter 108 27932129 := by
  decide +kernel
/-- Cell 1 at j = 2694: u = 1 + 2694*4 = 10777, B = 6207634, arrivals 110/91. -/
theorem cell1_arrivals :
    iter 110 6207634 = 1 ∧ iter 91 55868705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6207634 ↔ P 55868705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6207634 ≠ iter k 55868705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2694: u = 7 + 2694*8 = 21559, B = 12418066, arrivals 214/168. -/
theorem cell2_arrivals :
    iter 214 12418066 = 1 ∧ iter 168 111762593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12418066 ↔ P 111762593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 213, value 2. -/
theorem cell2_meet : iter 213 12418066 = iter 213 111762593 := by
  decide +kernel
/-- Cell 3 at j = 2694: u = 11 + 2694*16 = 43115, B = 24834322, arrivals 169/215. -/
theorem cell3_arrivals :
    iter 169 24834322 = 1 ∧ iter 215 223508897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24834322 ↔ P 223508897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 214, value 2. -/
theorem cell3_meet : iter 214 24834322 = iter 214 223508897 := by
  decide +kernel
/-- Cell 4 at j = 2694: u = 19 + 2694*32 = 86227, B = 49666834, arrivals 151/151. -/
theorem cell4_arrivals :
    iter 151 49666834 = 1 ∧ iter 151 447001505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49666834 ↔ P 447001505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 58, value 106436. -/
theorem cell4_meet : iter 58 49666834 = iter 58 447001505 := by
  decide +kernel
/-- Cell 5 at j = 2694: u = 3 + 2694*64 = 172419, B = 99313426, arrivals 95/198. -/
theorem cell5_arrivals :
    iter 95 99313426 = 1 ∧ iter 198 893820833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99313426 ↔ P 893820833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 99313426 ≠ iter k 893820833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2694: u = 99 + 2694*128 = 344931, B = 198680338, arrivals 172/218. -/
theorem cell6_arrivals :
    iter 172 198680338 = 1 ∧ iter 218 1788123041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198680338 ↔ P 1788123041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 217, value 2. -/
theorem cell6_meet : iter 217 198680338 = iter 217 1788123041 := by
  decide +kernel
/-- Cell 7 at j = 2694: u = 35 + 2694*256 = 689699, B = 397266706, arrivals 154/97. -/
theorem cell7_arrivals :
    iter 154 397266706 = 1 ∧ iter 97 3575400353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397266706 ↔ P 3575400353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 397266706 ≠ iter k 3575400353 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2694: u = 419 + 2694*512 = 1379747, B = 794734354, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 794734354 = 1 ∧ iter 174 7152609185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794734354 ↔ P 7152609185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 18880715. -/
theorem cell8_meet : iter 26 794734354 = iter 26 7152609185 := by
  decide +kernel
/-- Cell 9 at j = 2694: u = 675 + 2694*1024 = 2759331, B = 1589374738, arrivals 267/221. -/
theorem cell9_arrivals :
    iter 267 1589374738 = 1 ∧ iter 221 14304372641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1589374738 ↔ P 14304372641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 266, value 2. -/
theorem cell9_meet : iter 266 1589374738 = iter 266 14304372641 := by
  decide +kernel
/-- Cell 10 at j = 2694: u = 163 + 2694*2048 = 5517475, B = 3178065682, arrivals 119/146. -/
theorem cell10_arrivals :
    iter 119 3178065682 = 1 ∧ iter 146 28602591137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3178065682 ↔ P 28602591137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3178065682 ≠ iter k 28602591137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2694: u = 1187 + 2694*4096 = 11035811, B = 6356627218, arrivals 120/177. -/
theorem cell11_arrivals :
    iter 120 6356627218 = 1 ∧ iter 177 57209644961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6356627218 ↔ P 57209644961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6356627218 ≠ iter k 57209644961 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2694: u = 7331 + 2694*8192 = 22076579, B = 12716109586, arrivals 224/270. -/
theorem cell12_arrivals :
    iter 224 12716109586 = 1 ∧ iter 270 114444986273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12716109586 ↔ P 114444986273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 269, value 2. -/
theorem cell12_meet : iter 269 12716109586 = iter 269 114444986273 := by
  decide +kernel
/-- Cell 13 at j = 2694: u = 3235 + 2694*16384 = 44141731, B = 25425637138, arrivals 187/206. -/
theorem cell13_arrivals :
    iter 187 25425637138 = 1 ∧ iter 206 228830734241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25425637138 ↔ P 228830734241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25425637138 ≠ iter k 228830734241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2694: u = 11427 + 2694*32768 = 88288419, B = 50854129426, arrivals 180/207. -/
theorem cell14_arrivals :
    iter 180 50854129426 = 1 ∧ iter 207 457687164833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50854129426 ↔ P 457687164833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50854129426 ≠ iter k 457687164833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2694: u = 27811 + 2694*131072 = 353135779, B = 203406208786, arrivals 152/190. -/
theorem cell16_arrivals :
    iter 152 203406208786 = 1 ∧ iter 190 1830655879073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203406208786 ↔ P 1830655879073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 203406208786 = iter 189 1830655879073 := by
  decide +kernel
/-- Cell 17 at j = 2694: u = 224419 + 2694*262144 = 706440355, B = 406909644562, arrivals 145/183. -/
theorem cell17_arrivals :
    iter 145 406909644562 = 1 ∧ iter 183 3662186801057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406909644562 ↔ P 3662186801057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 406909644562 = iter 182 3662186801057 := by
  decide +kernel
/-- Cell 18 at j = 2694: u = 93347 + 2694*524288 = 1412525219, B = 813614526226, arrivals 146/192. -/
theorem cell18_arrivals :
    iter 146 813614526226 = 1 ∧ iter 192 7322530736033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813614526226 ↔ P 7322530736033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 813614526226 = iter 191 7322530736033 := by
  decide +kernel
/-- Cell 28 at j = 2694: u = 409824419 + 2694*452984832 = 1220750961827, B = 703152554012434, arrivals 159/211. -/
theorem cell28_arrivals :
    iter 159 703152554012434 = 1 ∧ iter 211 6328372986111905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703152554012434 ↔ P 6328372986111905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 210, value 2. -/
theorem cell28_meet : iter 210 703152554012434 = iter 210 6328372986111905 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2694: [1, 5, 7, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6207634 ≠ iter k 55868705 ∧
    iter k 99313426 ≠ iter k 893820833 ∧
    iter k 397266706 ≠ iter k 3575400353 ∧
    iter k 3178065682 ≠ iter k 28602591137 ∧
    iter k 6356627218 ≠ iter k 57209644961 ∧
    iter k 25425637138 ≠ iter k 228830734241 ∧
    iter k 50854129426 ≠ iter k 457687164833 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2694
