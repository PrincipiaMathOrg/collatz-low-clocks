set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2884.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2884, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2884 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2884.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2884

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










/-- Cell 0 at j = 2884: u = 0 + 2884*2 = 5768, B = 3322450, arrivals 79/98. -/
theorem cell0_arrivals :
    iter 79 3322450 = 1 ∧ iter 98 29902049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3322450 ↔ P 29902049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3322450 ≠ iter k 29902049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2884: u = 1 + 2884*4 = 11537, B = 6645394, arrivals 80/126. -/
theorem cell1_arrivals :
    iter 80 6645394 = 1 ∧ iter 126 59808545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6645394 ↔ P 59808545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 6645394 = iter 125 59808545 := by
  decide +kernel
/-- Cell 2 at j = 2884: u = 7 + 2884*8 = 23079, B = 13293586, arrivals 165/127. -/
theorem cell2_arrivals :
    iter 165 13293586 = 1 ∧ iter 127 119642273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13293586 ↔ P 119642273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13293586 = iter 164 119642273 := by
  decide +kernel
/-- Cell 3 at j = 2884: u = 11 + 2884*16 = 46155, B = 26585362, arrivals 82/185. -/
theorem cell3_arrivals :
    iter 82 26585362 = 1 ∧ iter 185 239268257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26585362 ↔ P 239268257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26585362 ≠ iter k 239268257 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2884: u = 19 + 2884*32 = 92307, B = 53168914, arrivals 102/102. -/
theorem cell4_arrivals :
    iter 102 53168914 = 1 ∧ iter 102 478520225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53168914 ↔ P 478520225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 58, value 113942. -/
theorem cell4_meet : iter 58 53168914 = iter 58 478520225 := by
  decide +kernel
/-- Cell 5 at j = 2884: u = 3 + 2884*64 = 184579, B = 106317586, arrivals 141/98. -/
theorem cell5_arrivals :
    iter 141 106317586 = 1 ∧ iter 98 956858273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106317586 ↔ P 956858273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 106317586 ≠ iter k 956858273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2884: u = 99 + 2884*128 = 369251, B = 212688658, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 212688658 = 1 ∧ iter 115 1914197921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212688658 ↔ P 1914197921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 337241. -/
theorem cell6_meet : iter 41 212688658 = iter 41 1914197921 := by
  decide +kernel
/-- Cell 7 at j = 2884: u = 35 + 2884*256 = 738339, B = 425283346, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 425283346 = 1 ∧ iter 105 3827550113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425283346 ↔ P 3827550113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42576356. -/
theorem cell7_meet : iter 16 425283346 = iter 16 3827550113 := by
  decide +kernel
/-- Cell 8 at j = 2884: u = 419 + 2884*512 = 1477027, B = 850767634, arrivals 101/171. -/
theorem cell8_arrivals :
    iter 101 850767634 = 1 ∧ iter 171 7656908705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850767634 ↔ P 7656908705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 850767634 = iter 170 7656908705 := by
  decide +kernel
/-- Cell 9 at j = 2884: u = 675 + 2884*1024 = 2953891, B = 1701441298, arrivals 126/118. -/
theorem cell9_arrivals :
    iter 126 1701441298 = 1 ∧ iter 118 15312971681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1701441298 ↔ P 15312971681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 1701441298 = iter 125 15312971681 := by
  decide +kernel
/-- Cell 10 at j = 2884: u = 163 + 2884*2048 = 5906595, B = 3402198802, arrivals 108/146. -/
theorem cell10_arrivals :
    iter 108 3402198802 = 1 ∧ iter 146 30619789217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3402198802 ↔ P 30619789217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3402198802 = iter 145 30619789217 := by
  decide +kernel
/-- Cell 11 at j = 2884: u = 1187 + 2884*4096 = 11814051, B = 6804893458, arrivals 120/120. -/
theorem cell11_arrivals :
    iter 120 6804893458 = 1 ∧ iter 120 61244041121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6804893458 ↔ P 61244041121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 161665652. -/
theorem cell11_meet : iter 26 6804893458 = iter 26 61244041121 := by
  decide +kernel
/-- Cell 12 at j = 2884: u = 7331 + 2884*8192 = 23633059, B = 13612642066, arrivals 175/121. -/
theorem cell12_arrivals :
    iter 175 13612642066 = 1 ∧ iter 121 122513778593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13612642066 ↔ P 122513778593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 13612642066 = iter 174 122513778593 := by
  decide +kernel
/-- Cell 13 at j = 2884: u = 3235 + 2884*16384 = 47254691, B = 27218702098, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 27218702098 = 1 ∧ iter 138 244968318881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27218702098 ↔ P 244968318881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 690530186. -/
theorem cell13_meet : iter 37 27218702098 = iter 37 244968318881 := by
  decide +kernel
/-- Cell 14 at j = 2884: u = 11427 + 2884*32768 = 94514339, B = 54440259346, arrivals 207/291. -/
theorem cell14_arrivals :
    iter 207 54440259346 = 1 ∧ iter 291 489962334113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54440259346 ↔ P 489962334113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 290, value 2. -/
theorem cell14_meet : iter 290 54440259346 = iter 290 489962334113 := by
  decide +kernel
/-- Cell 16 at j = 2884: u = 27811 + 2884*131072 = 378039459, B = 217750728466, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 217750728466 = 1 ∧ iter 125 1959756556193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217750728466 ↔ P 1959756556193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 86, value 307946. -/
theorem cell16_meet : iter 86 217750728466 = iter 86 1959756556193 := by
  decide +kernel
/-- Cell 17 at j = 2884: u = 224419 + 2884*262144 = 756247715, B = 435598683922, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 435598683922 = 1 ∧ iter 134 3920388155297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435598683922 ↔ P 3920388155297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 82, value 40562. -/
theorem cell17_meet : iter 82 435598683922 = iter 82 3920388155297 := by
  decide +kernel
/-- Cell 18 at j = 2884: u = 93347 + 2884*524288 = 1512139939, B = 870992604946, arrivals 195/154. -/
theorem cell18_arrivals :
    iter 195 870992604946 = 1 ∧ iter 154 7838933444513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870992604946 ↔ P 7838933444513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 870992604946 ≠ iter k 7838933444513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2884: u = 409824419 + 2884*452984832 = 1306818079907, B = 752727214026514, arrivals 300/300. -/
theorem cell28_arrivals :
    iter 300 752727214026514 = 1 ∧ iter 300 6774544926238625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752727214026514 ↔ P 6774544926238625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 267590. -/
theorem cell28_meet : iter 220 752727214026514 = iter 220 6774544926238625 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2884: [0, 3, 5, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3322450 ≠ iter k 29902049 ∧
    iter k 26585362 ≠ iter k 239268257 ∧
    iter k 106317586 ≠ iter k 956858273 ∧
    iter k 870992604946 ≠ iter k 7838933444513 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2884
