set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 203.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 203, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 203 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 203.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ203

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










/-- Cell 0 at j = 203: u = 0 + 203*2 = 406, B = 233938, arrivals 129/129. -/
theorem cell0_arrivals :
    iter 129 233938 = 1 ∧ iter 129 2105441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233938 ↔ P 2105441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 3341. -/
theorem cell0_meet : iter 41 233938 = iter 41 2105441 := by
  decide +kernel
/-- Cell 1 at j = 203: u = 1 + 203*4 = 813, B = 468370, arrivals 103/73. -/
theorem cell1_arrivals :
    iter 103 468370 = 1 ∧ iter 73 4215329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468370 ↔ P 4215329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 102, value 2. -/
theorem cell1_meet : iter 102 468370 = iter 102 4215329 := by
  decide +kernel
/-- Cell 2 at j = 203: u = 7 + 203*8 = 1631, B = 939538, arrivals 58/101. -/
theorem cell2_arrivals :
    iter 58 939538 = 1 ∧ iter 101 8455841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939538 ↔ P 8455841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 939538 ≠ iter k 8455841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 203: u = 11 + 203*16 = 3259, B = 1877266, arrivals 75/178. -/
theorem cell3_arrivals :
    iter 75 1877266 = 1 ∧ iter 178 16895393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1877266 ↔ P 16895393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1877266 ≠ iter k 16895393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 203: u = 19 + 203*32 = 6515, B = 3752722, arrivals 76/122. -/
theorem cell4_arrivals :
    iter 76 3752722 = 1 ∧ iter 122 33774497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3752722 ↔ P 33774497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 121, value 2. -/
theorem cell4_meet : iter 121 3752722 = iter 121 33774497 := by
  decide +kernel
/-- Cell 5 at j = 203: u = 3 + 203*64 = 12995, B = 7485202, arrivals 107/199. -/
theorem cell5_arrivals :
    iter 107 7485202 = 1 ∧ iter 199 67366817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7485202 ↔ P 67366817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 198, value 2. -/
theorem cell5_meet : iter 198 7485202 = iter 198 67366817 := by
  decide +kernel
/-- Cell 6 at j = 203: u = 99 + 203*128 = 26083, B = 15023890, arrivals 135/108. -/
theorem cell6_arrivals :
    iter 135 15023890 = 1 ∧ iter 108 135215009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15023890 ↔ P 135215009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 15023890 ≠ iter k 135215009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 203: u = 35 + 203*256 = 52003, B = 29953810, arrivals 109/125. -/
theorem cell7_arrivals :
    iter 109 29953810 = 1 ∧ iter 125 269584289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29953810 ↔ P 269584289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 124, value 2. -/
theorem cell7_meet : iter 124 29953810 = iter 124 269584289 := by
  decide +kernel
/-- Cell 8 at j = 203: u = 419 + 203*512 = 104355, B = 60108562, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 60108562 = 1 ∧ iter 126 540977057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60108562 ↔ P 540977057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 54, value 25445. -/
theorem cell8_meet : iter 54 60108562 = iter 54 540977057 := by
  decide +kernel
/-- Cell 9 at j = 203: u = 675 + 203*1024 = 208547, B = 120123154, arrivals 111/81. -/
theorem cell9_arrivals :
    iter 111 120123154 = 1 ∧ iter 81 1081108385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120123154 ↔ P 1081108385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 110, value 2. -/
theorem cell9_meet : iter 110 120123154 = iter 110 1081108385 := by
  decide +kernel
/-- Cell 10 at j = 203: u = 163 + 203*2048 = 415907, B = 239562514, arrivals 96/158. -/
theorem cell10_arrivals :
    iter 96 239562514 = 1 ∧ iter 158 2156062625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239562514 ↔ P 2156062625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 157, value 2. -/
theorem cell10_meet : iter 157 239562514 = iter 157 2156062625 := by
  decide +kernel
/-- Cell 11 at j = 203: u = 1187 + 203*4096 = 832675, B = 479620882, arrivals 224/159. -/
theorem cell11_arrivals :
    iter 224 479620882 = 1 ∧ iter 159 4316587937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479620882 ↔ P 4316587937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 479620882 ≠ iter k 4316587937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 203: u = 7331 + 203*8192 = 1670307, B = 962096914, arrivals 130/84. -/
theorem cell12_arrivals :
    iter 130 962096914 = 1 ∧ iter 84 8658872225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962096914 ↔ P 8658872225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 129, value 2. -/
theorem cell12_meet : iter 129 962096914 = iter 129 8658872225 := by
  decide +kernel
/-- Cell 13 at j = 203: u = 3235 + 203*16384 = 3329187, B = 1917611794, arrivals 134/215. -/
theorem cell13_arrivals :
    iter 134 1917611794 = 1 ∧ iter 215 17258506145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1917611794 ↔ P 17258506145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1917611794 ≠ iter k 17258506145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 203: u = 11427 + 203*32768 = 6663331, B = 3838078738, arrivals 189/124. -/
theorem cell14_arrivals :
    iter 189 3838078738 = 1 ∧ iter 124 34542708641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3838078738 ↔ P 34542708641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3838078738 ≠ iter k 34542708641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 203: u = 27811 + 203*131072 = 26635427, B = 15342006034, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 15342006034 = 1 ∧ iter 118 138078054305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15342006034 ↔ P 138078054305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 47513. -/
theorem cell16_meet : iter 50 15342006034 = iter 50 138078054305 := by
  decide +kernel
/-- Cell 17 at j = 203: u = 224419 + 203*262144 = 53439651, B = 30781239058, arrivals 119/203. -/
theorem cell17_arrivals :
    iter 119 30781239058 = 1 ∧ iter 203 277031151521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30781239058 ↔ P 277031151521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 202, value 2. -/
theorem cell17_meet : iter 202 30781239058 = iter 202 277031151521 := by
  decide +kernel
/-- Cell 18 at j = 203: u = 93347 + 203*524288 = 106523811, B = 61357715218, arrivals 139/104. -/
theorem cell18_arrivals :
    iter 139 61357715218 = 1 ∧ iter 104 552219436961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61357715218 ↔ P 552219436961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 61357715218 ≠ iter k 552219436961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 203: u = 409824419 + 203*452984832 = 92365745315, B = 53202669301522, arrivals 217/179. -/
theorem cell28_arrivals :
    iter 217 53202669301522 = 1 ∧ iter 179 478824023713697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53202669301522 ↔ P 478824023713697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 216, value 2. -/
theorem cell28_meet : iter 216 53202669301522 = iter 216 478824023713697 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 203: [2, 3, 6, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 939538 ≠ iter k 8455841 ∧
    iter k 1877266 ≠ iter k 16895393 ∧
    iter k 15023890 ≠ iter k 135215009 ∧
    iter k 479620882 ≠ iter k 4316587937 ∧
    iter k 1917611794 ≠ iter k 17258506145 ∧
    iter k 3838078738 ≠ iter k 34542708641 ∧
    iter k 61357715218 ≠ iter k 552219436961 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ203
