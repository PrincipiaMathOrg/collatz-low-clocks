set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1532.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1532, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1532 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1532.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1532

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










/-- Cell 0 at j = 1532: u = 0 + 1532*2 = 3064, B = 1764946, arrivals 86/189. -/
theorem cell0_arrivals :
    iter 86 1764946 = 1 ∧ iter 189 15884513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1764946 ↔ P 15884513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1764946 ≠ iter k 15884513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1532: u = 1 + 1532*4 = 6129, B = 3530386, arrivals 98/163. -/
theorem cell1_arrivals :
    iter 98 3530386 = 1 ∧ iter 163 31773473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3530386 ↔ P 31773473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3530386 ≠ iter k 31773473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1532: u = 7 + 1532*8 = 12263, B = 7063570, arrivals 88/91. -/
theorem cell2_arrivals :
    iter 88 7063570 = 1 ∧ iter 91 63572129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7063570 ↔ P 63572129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7063570 ≠ iter k 63572129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1532: u = 11 + 1532*16 = 24523, B = 14125330, arrivals 89/103. -/
theorem cell3_arrivals :
    iter 89 14125330 = 1 ∧ iter 103 127127969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14125330 ↔ P 127127969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 14125330 = iter 102 127127969 := by
  decide +kernel
/-- Cell 4 at j = 1532: u = 19 + 1532*32 = 49043, B = 28248850, arrivals 128/147. -/
theorem cell4_arrivals :
    iter 128 28248850 = 1 ∧ iter 147 254239649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28248850 ↔ P 254239649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28248850 ≠ iter k 254239649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1532: u = 3 + 1532*64 = 98051, B = 56477458, arrivals 194/91. -/
theorem cell5_arrivals :
    iter 194 56477458 = 1 ∧ iter 91 508297121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56477458 ↔ P 508297121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56477458 ≠ iter k 508297121 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1532: u = 99 + 1532*128 = 196195, B = 113008402, arrivals 95/92. -/
theorem cell6_arrivals :
    iter 95 113008402 = 1 ∧ iter 92 1017075617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113008402 ↔ P 1017075617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 113008402 ≠ iter k 1017075617 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1532: u = 35 + 1532*256 = 392227, B = 225922834, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 225922834 = 1 ∧ iter 142 2033305505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225922834 ↔ P 2033305505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22617794. -/
theorem cell7_meet : iter 16 225922834 = iter 16 2033305505 := by
  decide +kernel
/-- Cell 8 at j = 1532: u = 419 + 1532*512 = 784803, B = 452046610, arrivals 273/97. -/
theorem cell8_arrivals :
    iter 273 452046610 = 1 ∧ iter 97 4068419489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452046610 ↔ P 4068419489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 272, value 2. -/
theorem cell8_meet : iter 272 452046610 = iter 272 4068419489 := by
  decide +kernel
/-- Cell 9 at j = 1532: u = 675 + 1532*1024 = 1569443, B = 903999250, arrivals 95/209. -/
theorem cell9_arrivals :
    iter 95 903999250 = 1 ∧ iter 209 8135993249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903999250 ↔ P 8135993249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 208, value 2. -/
theorem cell9_meet : iter 208 903999250 = iter 208 8135993249 := by
  decide +kernel
/-- Cell 10 at j = 1532: u = 163 + 1532*2048 = 3137699, B = 1807314706, arrivals 96/96. -/
theorem cell10_arrivals :
    iter 96 1807314706 = 1 ∧ iter 96 16265832353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1807314706 ↔ P 16265832353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 77, value 200. -/
theorem cell10_meet : iter 77 1807314706 = iter 77 16265832353 := by
  decide +kernel
/-- Cell 11 at j = 1532: u = 1187 + 1532*4096 = 6276259, B = 3615125266, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 3615125266 = 1 ∧ iter 146 32536127393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3615125266 ↔ P 32536127393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 326096462. -/
theorem cell11_meet : iter 32 3615125266 = iter 32 32536127393 := by
  decide +kernel
/-- Cell 12 at j = 1532: u = 7331 + 1532*8192 = 12557475, B = 7233105682, arrivals 98/258. -/
theorem cell12_arrivals :
    iter 98 7233105682 = 1 ∧ iter 258 65097951137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7233105682 ↔ P 65097951137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 257, value 2. -/
theorem cell12_meet : iter 257 7233105682 = iter 257 65097951137 := by
  decide +kernel
/-- Cell 13 at j = 1532: u = 3235 + 1532*16384 = 25103523, B = 14459629330, arrivals 210/129. -/
theorem cell13_arrivals :
    iter 210 14459629330 = 1 ∧ iter 129 130136663969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14459629330 ↔ P 130136663969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14459629330 ≠ iter k 130136663969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1532: u = 11427 + 1532*32768 = 50212003, B = 28922113810, arrivals 130/100. -/
theorem cell14_arrivals :
    iter 130 28922113810 = 1 ∧ iter 100 260299024289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28922113810 ↔ P 260299024289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 129, value 2. -/
theorem cell14_meet : iter 129 28922113810 = iter 129 260299024289 := by
  decide +kernel
/-- Cell 16 at j = 1532: u = 27811 + 1532*131072 = 200830115, B = 115678146322, arrivals 132/102. -/
theorem cell16_arrivals :
    iter 132 115678146322 = 1 ∧ iter 102 1041103316897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115678146322 ↔ P 1041103316897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 131, value 2. -/
theorem cell16_meet : iter 131 115678146322 = iter 131 1041103316897 := by
  decide +kernel
/-- Cell 17 at j = 1532: u = 224419 + 1532*262144 = 401829027, B = 231453519634, arrivals 106/168. -/
theorem cell17_arrivals :
    iter 106 231453519634 = 1 ∧ iter 168 2083081676705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231453519634 ↔ P 2083081676705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 231453519634 = iter 167 2083081676705 := by
  decide +kernel
/-- Cell 18 at j = 1532: u = 93347 + 1532*524288 = 803302563, B = 462702276370, arrivals 104/150. -/
theorem cell18_arrivals :
    iter 104 462702276370 = 1 ∧ iter 150 4164320487329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462702276370 ↔ P 4164320487329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 462702276370 = iter 149 4164320487329 := by
  decide +kernel
/-- Cell 28 at j = 1532: u = 409824419 + 1532*452984832 = 694382587043, B = 399964370136850, arrivals 288/250. -/
theorem cell28_arrivals :
    iter 288 399964370136850 = 1 ∧ iter 250 3599679331231649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399964370136850 ↔ P 3599679331231649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 287, value 2. -/
theorem cell28_meet : iter 287 399964370136850 = iter 287 3599679331231649 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1532: [0, 1, 2, 4, 5, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1764946 ≠ iter k 15884513 ∧
    iter k 3530386 ≠ iter k 31773473 ∧
    iter k 7063570 ≠ iter k 63572129 ∧
    iter k 28248850 ≠ iter k 254239649 ∧
    iter k 56477458 ≠ iter k 508297121 ∧
    iter k 113008402 ≠ iter k 1017075617 ∧
    iter k 14459629330 ≠ iter k 130136663969 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1532
