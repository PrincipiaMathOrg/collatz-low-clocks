set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 223.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 223, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 223 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 223.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ223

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










/-- Cell 0 at j = 223: u = 0 + 223*2 = 446, B = 256978, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 256978 = 1 ∧ iter 91 2312801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256978 ↔ P 2312801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 497. -/
theorem cell0_meet : iter 74 256978 = iter 74 2312801 := by
  decide +kernel
/-- Cell 1 at j = 223: u = 1 + 223*4 = 893, B = 514450, arrivals 62/92. -/
theorem cell1_arrivals :
    iter 62 514450 = 1 ∧ iter 92 4630049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514450 ↔ P 4630049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 2. -/
theorem cell1_meet : iter 91 514450 = iter 91 4630049 := by
  decide +kernel
/-- Cell 2 at j = 223: u = 7 + 223*8 = 1791, B = 1031698, arrivals 71/109. -/
theorem cell2_arrivals :
    iter 71 1031698 = 1 ∧ iter 109 9285281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031698 ↔ P 9285281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 1031698 = iter 108 9285281 := by
  decide +kernel
/-- Cell 3 at j = 223: u = 11 + 223*16 = 3579, B = 2061586, arrivals 64/110. -/
theorem cell3_arrivals :
    iter 64 2061586 = 1 ∧ iter 110 18554273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2061586 ↔ P 18554273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 2061586 = iter 109 18554273 := by
  decide +kernel
/-- Cell 4 at j = 223: u = 19 + 223*32 = 7155, B = 4121362, arrivals 95/111. -/
theorem cell4_arrivals :
    iter 95 4121362 = 1 ∧ iter 111 37092257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4121362 ↔ P 37092257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 4121362 = iter 110 37092257 := by
  decide +kernel
/-- Cell 5 at j = 223: u = 3 + 223*64 = 14275, B = 8222482, arrivals 126/142. -/
theorem cell5_arrivals :
    iter 126 8222482 = 1 ∧ iter 142 74002337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8222482 ↔ P 74002337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 8222482 = iter 141 74002337 := by
  decide +kernel
/-- Cell 6 at j = 223: u = 99 + 223*128 = 28643, B = 16498450, arrivals 235/235. -/
theorem cell6_arrivals :
    iter 235 16498450 = 1 ∧ iter 235 148486049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16498450 ↔ P 148486049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 2645723. -/
theorem cell6_meet : iter 28 16498450 = iter 28 148486049 := by
  decide +kernel
/-- Cell 7 at j = 223: u = 35 + 223*256 = 57123, B = 32902930, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 32902930 = 1 ∧ iter 133 296126369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32902930 ↔ P 296126369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 7411520. -/
theorem cell7_meet : iter 18 32902930 = iter 18 296126369 := by
  decide +kernel
/-- Cell 8 at j = 223: u = 419 + 223*512 = 114595, B = 66006802, arrivals 134/115. -/
theorem cell8_arrivals :
    iter 134 66006802 = 1 ∧ iter 115 594061217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66006802 ↔ P 594061217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 66006802 ≠ iter k 594061217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 223: u = 675 + 223*1024 = 229027, B = 131919634, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 131919634 = 1 ∧ iter 135 1187276705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131919634 ↔ P 1187276705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 14708. -/
theorem cell9_meet : iter 48 131919634 = iter 48 1187276705 := by
  decide +kernel
/-- Cell 10 at j = 223: u = 163 + 223*2048 = 456867, B = 263155474, arrivals 136/101. -/
theorem cell10_arrivals :
    iter 136 263155474 = 1 ∧ iter 101 2368399265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263155474 ↔ P 2368399265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 263155474 ≠ iter k 2368399265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 223: u = 1187 + 223*4096 = 914595, B = 526806802, arrivals 145/156. -/
theorem cell11_arrivals :
    iter 145 526806802 = 1 ∧ iter 156 4741261217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526806802 ↔ P 4741261217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 526806802 ≠ iter k 4741261217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 223: u = 7331 + 223*8192 = 1834147, B = 1056468754, arrivals 81/203. -/
theorem cell12_arrivals :
    iter 81 1056468754 = 1 ∧ iter 203 9508218785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056468754 ↔ P 9508218785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 1056468754 = iter 202 9508218785 := by
  decide +kernel
/-- Cell 13 at j = 223: u = 3235 + 223*16384 = 3656867, B = 2106355474, arrivals 261/261. -/
theorem cell13_arrivals :
    iter 261 2106355474 = 1 ∧ iter 261 18957199265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2106355474 ↔ P 18957199265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 1269533. -/
theorem cell13_meet : iter 63 2106355474 = iter 63 18957199265 := by
  decide +kernel
/-- Cell 14 at j = 223: u = 11427 + 223*32768 = 7318691, B = 4215566098, arrivals 178/102. -/
theorem cell14_arrivals :
    iter 178 4215566098 = 1 ∧ iter 102 37940094881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4215566098 ↔ P 37940094881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 4215566098 = iter 177 37940094881 := by
  decide +kernel
/-- Cell 16 at j = 223: u = 27811 + 223*131072 = 29256867, B = 16851955474, arrivals 123/107. -/
theorem cell16_arrivals :
    iter 123 16851955474 = 1 ∧ iter 107 151667599265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16851955474 ↔ P 151667599265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 122, value 2. -/
theorem cell16_meet : iter 122 16851955474 = iter 122 151667599265 := by
  decide +kernel
/-- Cell 17 at j = 223: u = 224419 + 223*262144 = 58682531, B = 33801137938, arrivals 124/170. -/
theorem cell17_arrivals :
    iter 124 33801137938 = 1 ∧ iter 170 304210241441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33801137938 ↔ P 304210241441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 33801137938 = iter 169 304210241441 := by
  decide +kernel
/-- Cell 18 at j = 223: u = 93347 + 223*524288 = 117009571, B = 67397512978, arrivals 144/312. -/
theorem cell18_arrivals :
    iter 144 67397512978 = 1 ∧ iter 312 606577616801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67397512978 ↔ P 606577616801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 311, value 2. -/
theorem cell18_meet : iter 311 67397512978 = iter 311 606577616801 := by
  decide +kernel
/-- Cell 28 at j = 223: u = 409824419 + 223*452984832 = 101425441955, B = 58421054566162, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 58421054566162 = 1 ∧ iter 214 525789491095457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58421054566162 ↔ P 525789491095457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 68, value 1100350622. -/
theorem cell28_meet : iter 68 58421054566162 = iter 68 525789491095457 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 223: [8, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 66006802 ≠ iter k 594061217 ∧
    iter k 263155474 ≠ iter k 2368399265 ∧
    iter k 526806802 ≠ iter k 4741261217 :=
  ⟨cell8_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ223
