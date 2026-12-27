set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1090.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1090, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1090 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1090.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1090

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










/-- Cell 0 at j = 1090: u = 0 + 1090*2 = 2180, B = 1255762, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 1255762 = 1 ∧ iter 106 11301857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1255762 ↔ P 11301857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 25517. -/
theorem cell0_meet : iter 50 1255762 = iter 50 11301857 := by
  decide +kernel
/-- Cell 1 at j = 1090: u = 1 + 1090*4 = 4361, B = 2512018, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 2512018 = 1 ∧ iter 104 22608161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2512018 ↔ P 22608161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 188615. -/
theorem cell1_meet : iter 18 2512018 = iter 18 22608161 := by
  decide +kernel
/-- Cell 2 at j = 1090: u = 7 + 1090*8 = 8727, B = 5026834, arrivals 78/124. -/
theorem cell2_arrivals :
    iter 78 5026834 = 1 ∧ iter 124 45241505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5026834 ↔ P 45241505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 5026834 = iter 123 45241505 := by
  decide +kernel
/-- Cell 3 at j = 1090: u = 11 + 1090*16 = 17451, B = 10051858, arrivals 163/182. -/
theorem cell3_arrivals :
    iter 163 10051858 = 1 ∧ iter 182 90466721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10051858 ↔ P 90466721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10051858 ≠ iter k 90466721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1090: u = 19 + 1090*32 = 34899, B = 20101906, arrivals 80/183. -/
theorem cell4_arrivals :
    iter 80 20101906 = 1 ∧ iter 183 180917153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20101906 ↔ P 180917153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20101906 ≠ iter k 180917153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1090: u = 3 + 1090*64 = 69763, B = 40183570, arrivals 65/127. -/
theorem cell5_arrivals :
    iter 65 40183570 = 1 ∧ iter 127 361652129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40183570 ↔ P 361652129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 40183570 = iter 126 361652129 := by
  decide +kernel
/-- Cell 6 at j = 1090: u = 99 + 1090*128 = 139619, B = 80420626, arrivals 82/82. -/
theorem cell6_arrivals :
    iter 82 80420626 = 1 ∧ iter 82 723785633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80420626 ↔ P 723785633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 17195168. -/
theorem cell6_meet : iter 26 80420626 = iter 26 723785633 := by
  decide +kernel
/-- Cell 7 at j = 1090: u = 35 + 1090*256 = 279075, B = 160747282, arrivals 129/83. -/
theorem cell7_arrivals :
    iter 129 160747282 = 1 ∧ iter 83 1446725537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160747282 ↔ P 1446725537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 128, value 2. -/
theorem cell7_meet : iter 128 160747282 = iter 128 1446725537 := by
  decide +kernel
/-- Cell 8 at j = 1090: u = 419 + 1090*512 = 558499, B = 321695506, arrivals 252/84. -/
theorem cell8_arrivals :
    iter 252 321695506 = 1 ∧ iter 84 2895259553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321695506 ↔ P 2895259553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 251, value 2. -/
theorem cell8_meet : iter 251 321695506 = iter 251 2895259553 := by
  decide +kernel
/-- Cell 9 at j = 1090: u = 675 + 1090*1024 = 1116835, B = 643297042, arrivals 188/169. -/
theorem cell9_arrivals :
    iter 188 643297042 = 1 ∧ iter 169 5789673377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643297042 ↔ P 5789673377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 643297042 ≠ iter k 5789673377 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1090: u = 163 + 1090*2048 = 2232483, B = 1285910290, arrivals 113/135. -/
theorem cell10_arrivals :
    iter 113 1285910290 = 1 ∧ iter 135 11573192609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1285910290 ↔ P 11573192609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 1285910290 = iter 134 11573192609 := by
  decide +kernel
/-- Cell 11 at j = 1090: u = 1187 + 1090*4096 = 4465827, B = 2572316434, arrivals 190/136. -/
theorem cell11_arrivals :
    iter 190 2572316434 = 1 ∧ iter 136 23150847905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2572316434 ↔ P 23150847905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 2572316434 = iter 189 23150847905 := by
  decide +kernel
/-- Cell 12 at j = 1090: u = 7331 + 1090*8192 = 8936611, B = 5147488018, arrivals 210/118. -/
theorem cell12_arrivals :
    iter 210 5147488018 = 1 ∧ iter 118 46327392161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5147488018 ↔ P 46327392161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 5147488018 = iter 209 46327392161 := by
  decide +kernel
/-- Cell 13 at j = 1090: u = 3235 + 1090*16384 = 17861795, B = 10288394002, arrivals 89/173. -/
theorem cell13_arrivals :
    iter 89 10288394002 = 1 ∧ iter 173 92595546017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10288394002 ↔ P 92595546017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 10288394002 = iter 172 92595546017 := by
  decide +kernel
/-- Cell 14 at j = 1090: u = 11427 + 1090*32768 = 35728547, B = 20579643154, arrivals 90/174. -/
theorem cell14_arrivals :
    iter 90 20579643154 = 1 ∧ iter 174 185216788385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20579643154 ↔ P 185216788385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 20579643154 = iter 173 185216788385 := by
  decide +kernel
/-- Cell 16 at j = 1090: u = 27811 + 1090*131072 = 142896291, B = 82308263698, arrivals 195/141. -/
theorem cell16_arrivals :
    iter 195 82308263698 = 1 ∧ iter 141 740774373281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82308263698 ↔ P 740774373281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 82308263698 = iter 194 740774373281 := by
  decide +kernel
/-- Cell 17 at j = 1090: u = 224419 + 1090*262144 = 285961379, B = 164713754386, arrivals 234/261. -/
theorem cell17_arrivals :
    iter 234 164713754386 = 1 ∧ iter 261 1482423789473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164713754386 ↔ P 1482423789473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 164713754386 ≠ iter k 1482423789473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1090: u = 93347 + 1090*524288 = 571567267, B = 329222745874, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 329222745874 = 1 ∧ iter 178 2963004712865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329222745874 ↔ P 2963004712865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 38. -/
theorem cell18_meet : iter 163 329222745874 = iter 163 2963004712865 := by
  decide +kernel
/-- Cell 28 at j = 1090: u = 409824419 + 1090*452984832 = 494163291299, B = 284638055788306, arrivals 148/210. -/
theorem cell28_arrivals :
    iter 148 284638055788306 = 1 ∧ iter 210 2561742502094753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284638055788306 ↔ P 2561742502094753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 284638055788306 = iter 209 2561742502094753 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1090: [3, 4, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10051858 ≠ iter k 90466721 ∧
    iter k 20101906 ≠ iter k 180917153 ∧
    iter k 643297042 ≠ iter k 5789673377 ∧
    iter k 164713754386 ≠ iter k 1482423789473 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1090
