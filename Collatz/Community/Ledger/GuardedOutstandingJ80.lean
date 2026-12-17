set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 80.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 80, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 80 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 80.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ80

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










/-- Cell 0 at j = 80: u = 0 + 80*2 = 160, B = 92242, arrivals 88/69. -/
theorem cell0_arrivals :
    iter 88 92242 = 1 ∧ iter 69 830177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92242 ↔ P 830177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 92242 ≠ iter k 830177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 80: u = 1 + 80*4 = 321, B = 184978, arrivals 116/89. -/
theorem cell1_arrivals :
    iter 116 184978 = 1 ∧ iter 89 1664801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184978 ↔ P 1664801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 184978 ≠ iter k 1664801 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 80: u = 7 + 80*8 = 647, B = 372754, arrivals 79/79. -/
theorem cell2_arrivals :
    iter 79 372754 = 1 ∧ iter 79 3354785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372754 ↔ P 3354785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 64, value 38. -/
theorem cell2_meet : iter 64 372754 = iter 64 3354785 := by
  decide +kernel
/-- Cell 3 at j = 80: u = 11 + 80*16 = 1291, B = 743698, arrivals 91/80. -/
theorem cell3_arrivals :
    iter 91 743698 = 1 ∧ iter 80 6693281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743698 ↔ P 6693281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 743698 ≠ iter k 6693281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 80: u = 19 + 80*32 = 2579, B = 1485586, arrivals 203/62. -/
theorem cell4_arrivals :
    iter 203 1485586 = 1 ∧ iter 62 13370273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1485586 ↔ P 13370273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1485586 ≠ iter k 13370273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 80: u = 3 + 80*64 = 5123, B = 2950930, arrivals 63/101. -/
theorem cell5_arrivals :
    iter 63 2950930 = 1 ∧ iter 101 26558369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2950930 ↔ P 26558369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 100, value 2. -/
theorem cell5_meet : iter 100 2950930 = iter 100 26558369 := by
  decide +kernel
/-- Cell 6 at j = 80: u = 99 + 80*128 = 10339, B = 5955346, arrivals 186/186. -/
theorem cell6_arrivals :
    iter 186 5955346 = 1 ∧ iter 186 53598113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5955346 ↔ P 53598113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 805790. -/
theorem cell6_meet : iter 33 5955346 = iter 33 53598113 := by
  decide +kernel
/-- Cell 7 at j = 80: u = 35 + 80*256 = 20515, B = 11816722, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 11816722 = 1 ∧ iter 84 106350497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11816722 ↔ P 106350497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1183007. -/
theorem cell7_meet : iter 16 11816722 = iter 16 106350497 := by
  decide +kernel
/-- Cell 8 at j = 80: u = 419 + 80*512 = 41379, B = 23834386, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 23834386 = 1 ∧ iter 88 214509473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23834386 ↔ P 214509473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 1789598. -/
theorem cell8_meet : iter 18 23834386 = iter 18 214509473 := by
  decide +kernel
/-- Cell 9 at j = 80: u = 675 + 80*1024 = 82595, B = 47574802, arrivals 143/116. -/
theorem cell9_arrivals :
    iter 143 47574802 = 1 ∧ iter 116 428173217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47574802 ↔ P 428173217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 47574802 ≠ iter k 428173217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 80: u = 163 + 80*2048 = 164003, B = 94465810, arrivals 87/101. -/
theorem cell10_arrivals :
    iter 87 94465810 = 1 ∧ iter 101 850192289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94465810 ↔ P 850192289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 100, value 2. -/
theorem cell10_meet : iter 100 94465810 = iter 100 850192289 := by
  decide +kernel
/-- Cell 11 at j = 80: u = 1187 + 80*4096 = 328867, B = 189427474, arrivals 126/102. -/
theorem cell11_arrivals :
    iter 126 189427474 = 1 ∧ iter 102 1704847265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189427474 ↔ P 1704847265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 125, value 2. -/
theorem cell11_meet : iter 125 189427474 = iter 125 1704847265 := by
  decide +kernel
/-- Cell 12 at j = 80: u = 7331 + 80*8192 = 662691, B = 381710098, arrivals 116/268. -/
theorem cell12_arrivals :
    iter 116 381710098 = 1 ∧ iter 268 3435390881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381710098 ↔ P 3435390881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 267, value 2. -/
theorem cell12_meet : iter 267 381710098 = iter 267 3435390881 := by
  decide +kernel
/-- Cell 13 at j = 80: u = 3235 + 80*16384 = 1313955, B = 756838162, arrivals 166/277. -/
theorem cell13_arrivals :
    iter 166 756838162 = 1 ∧ iter 277 6811543457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756838162 ↔ P 6811543457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 756838162 ≠ iter k 6811543457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 80: u = 11427 + 80*32768 = 2632867, B = 1516531474, arrivals 94/194. -/
theorem cell14_arrivals :
    iter 94 1516531474 = 1 ∧ iter 194 13648783265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1516531474 ↔ P 13648783265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 1516531474 = iter 193 13648783265 := by
  decide +kernel
/-- Cell 16 at j = 80: u = 27811 + 80*131072 = 10513571, B = 6055816978, arrivals 107/169. -/
theorem cell16_arrivals :
    iter 107 6055816978 = 1 ∧ iter 169 54502352801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6055816978 ↔ P 54502352801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 6055816978 = iter 168 54502352801 := by
  decide +kernel
/-- Cell 17 at j = 80: u = 224419 + 80*262144 = 21195939, B = 12208860946, arrivals 94/170. -/
theorem cell17_arrivals :
    iter 94 12208860946 = 1 ∧ iter 170 109879748513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12208860946 ↔ P 109879748513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 12208860946 = iter 169 109879748513 := by
  decide +kernel
/-- Cell 18 at j = 80: u = 93347 + 80*524288 = 42036387, B = 24212958994, arrivals 171/182. -/
theorem cell18_arrivals :
    iter 171 24212958994 = 1 ∧ iter 182 217916630945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24212958994 ↔ P 217916630945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 24212958994 ≠ iter k 217916630945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 80: u = 409824419 + 80*452984832 = 36648610979, B = 21109599923986, arrivals 176/268. -/
theorem cell28_arrivals :
    iter 176 21109599923986 = 1 ∧ iter 268 189986399315873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21109599923986 ↔ P 189986399315873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 267, value 2. -/
theorem cell28_meet : iter 267 21109599923986 = iter 267 189986399315873 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 80: [0, 1, 3, 4, 9, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 92242 ≠ iter k 830177 ∧
    iter k 184978 ≠ iter k 1664801 ∧
    iter k 743698 ≠ iter k 6693281 ∧
    iter k 1485586 ≠ iter k 13370273 ∧
    iter k 47574802 ≠ iter k 428173217 ∧
    iter k 756838162 ≠ iter k 6811543457 ∧
    iter k 24212958994 ≠ iter k 217916630945 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ80
