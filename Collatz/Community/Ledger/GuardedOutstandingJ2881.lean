set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2881.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2881, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2881 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2881.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2881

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










/-- Cell 0 at j = 2881: u = 0 + 2881*2 = 5762, B = 3318994, arrivals 163/155. -/
theorem cell0_arrivals :
    iter 163 3318994 = 1 ∧ iter 155 29870945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3318994 ↔ P 29870945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3318994 = iter 162 29870945 := by
  decide +kernel
/-- Cell 1 at j = 2881: u = 1 + 2881*4 = 11525, B = 6638482, arrivals 164/164. -/
theorem cell1_arrivals :
    iter 164 6638482 = 1 ∧ iter 164 59746337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6638482 ↔ P 59746337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 6662. -/
theorem cell1_meet : iter 48 6638482 = iter 48 59746337 := by
  decide +kernel
/-- Cell 2 at j = 2881: u = 7 + 2881*8 = 23055, B = 13279762, arrivals 222/203. -/
theorem cell2_arrivals :
    iter 222 13279762 = 1 ∧ iter 203 119517857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13279762 ↔ P 119517857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13279762 ≠ iter k 119517857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2881: u = 11 + 2881*16 = 46107, B = 26557714, arrivals 158/101. -/
theorem cell3_arrivals :
    iter 158 26557714 = 1 ∧ iter 101 239019425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26557714 ↔ P 239019425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26557714 ≠ iter k 239019425 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2881: u = 19 + 2881*32 = 92211, B = 53113618, arrivals 181/121. -/
theorem cell4_arrivals :
    iter 181 53113618 = 1 ∧ iter 121 478022561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53113618 ↔ P 478022561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 180, value 2. -/
theorem cell4_meet : iter 180 53113618 = iter 180 478022561 := by
  decide +kernel
/-- Cell 5 at j = 2881: u = 3 + 2881*64 = 184387, B = 106206994, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 106206994 = 1 ∧ iter 133 955862945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106206994 ↔ P 955862945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 12773639. -/
theorem cell5_meet : iter 30 106206994 = iter 30 955862945 := by
  decide +kernel
/-- Cell 6 at j = 2881: u = 99 + 2881*128 = 368867, B = 212467474, arrivals 188/188. -/
theorem cell6_arrivals :
    iter 188 212467474 = 1 ∧ iter 188 1912207265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212467474 ↔ P 1912207265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 3785735. -/
theorem cell6_meet : iter 28 212467474 = iter 28 1912207265 := by
  decide +kernel
/-- Cell 7 at j = 2881: u = 35 + 2881*256 = 737571, B = 424840978, arrivals 208/208. -/
theorem cell7_arrivals :
    iter 208 424840978 = 1 ∧ iter 208 3823568801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424840978 ↔ P 3823568801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 63798104. -/
theorem cell7_meet : iter 17 424840978 = iter 17 3823568801 := by
  decide +kernel
/-- Cell 8 at j = 2881: u = 419 + 2881*512 = 1475491, B = 849882898, arrivals 190/190. -/
theorem cell8_arrivals :
    iter 190 849882898 = 1 ∧ iter 190 7648946081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849882898 ↔ P 7648946081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 161527142. -/
theorem cell8_meet : iter 23 849882898 = iter 23 7648946081 := by
  decide +kernel
/-- Cell 9 at j = 2881: u = 675 + 2881*1024 = 2950819, B = 1699671826, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 1699671826 = 1 ∧ iter 191 15297046433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1699671826 ↔ P 15297046433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 817685948. -/
theorem cell9_meet : iter 28 1699671826 = iter 28 15297046433 := by
  decide +kernel
/-- Cell 10 at j = 2881: u = 163 + 2881*2048 = 5900451, B = 3398659858, arrivals 103/103. -/
theorem cell10_arrivals :
    iter 103 3398659858 = 1 ∧ iter 103 30587938721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3398659858 ↔ P 30587938721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 45, value 336809. -/
theorem cell10_meet : iter 45 3398659858 = iter 45 30587938721 := by
  decide +kernel
/-- Cell 11 at j = 2881: u = 1187 + 2881*4096 = 11801763, B = 6797815570, arrivals 174/188. -/
theorem cell11_arrivals :
    iter 174 6797815570 = 1 ∧ iter 188 61180340129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6797815570 ↔ P 61180340129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 6797815570 = iter 187 61180340129 := by
  decide +kernel
/-- Cell 12 at j = 2881: u = 7331 + 2881*8192 = 23608483, B = 13598486290, arrivals 232/213. -/
theorem cell12_arrivals :
    iter 232 13598486290 = 1 ∧ iter 213 122386376609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13598486290 ↔ P 122386376609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13598486290 ≠ iter k 122386376609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2881: u = 3235 + 2881*16384 = 47205539, B = 27190390546, arrivals 141/206. -/
theorem cell13_arrivals :
    iter 141 27190390546 = 1 ∧ iter 206 244713514913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27190390546 ↔ P 244713514913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27190390546 ≠ iter k 244713514913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2881: u = 11427 + 2881*32768 = 94416035, B = 54383636242, arrivals 107/215. -/
theorem cell14_arrivals :
    iter 107 54383636242 = 1 ∧ iter 215 489452726177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54383636242 ↔ P 489452726177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 54383636242 = iter 214 489452726177 := by
  decide +kernel
/-- Cell 16 at j = 2881: u = 27811 + 2881*131072 = 377646243, B = 217524236050, arrivals 193/144. -/
theorem cell16_arrivals :
    iter 193 217524236050 = 1 ∧ iter 144 1957718124449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217524236050 ↔ P 1957718124449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 217524236050 ≠ iter k 1957718124449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2881: u = 224419 + 2881*262144 = 755461283, B = 435145699090, arrivals 199/218. -/
theorem cell17_arrivals :
    iter 199 435145699090 = 1 ∧ iter 218 3916311291809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435145699090 ↔ P 3916311291809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 435145699090 ≠ iter k 3916311291809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2881: u = 93347 + 2881*524288 = 1510567075, B = 870086635282, arrivals 111/135. -/
theorem cell18_arrivals :
    iter 111 870086635282 = 1 ∧ iter 135 7830779717537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870086635282 ↔ P 7830779717537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 134, value 2. -/
theorem cell18_meet : iter 134 870086635282 = iter 134 7830779717537 := by
  decide +kernel
/-- Cell 28 at j = 2881: u = 409824419 + 2881*452984832 = 1305459125411, B = 751944456236818, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 751944456236818 = 1 ∧ iter 205 6767500106131361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751944456236818 ↔ P 6767500106131361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 33119100515. -/
theorem cell28_meet : iter 43 751944456236818 = iter 43 6767500106131361 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2881: [2, 3, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13279762 ≠ iter k 119517857 ∧
    iter k 26557714 ≠ iter k 239019425 ∧
    iter k 13598486290 ≠ iter k 122386376609 ∧
    iter k 27190390546 ≠ iter k 244713514913 ∧
    iter k 217524236050 ≠ iter k 1957718124449 ∧
    iter k 435145699090 ≠ iter k 3916311291809 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2881
