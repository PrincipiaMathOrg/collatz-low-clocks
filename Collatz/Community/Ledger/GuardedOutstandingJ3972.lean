set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3972.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3972, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3972 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3972.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3972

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










/-- Cell 0 at j = 3972: u = 0 + 3972*2 = 7944, B = 4575826, arrivals 127/184. -/
theorem cell0_arrivals :
    iter 127 4575826 = 1 ∧ iter 184 41182433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4575826 ↔ P 41182433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4575826 ≠ iter k 41182433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3972: u = 1 + 3972*4 = 15889, B = 9152146, arrivals 58/82. -/
theorem cell1_arrivals :
    iter 58 9152146 = 1 ∧ iter 82 82369313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9152146 ↔ P 82369313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 2. -/
theorem cell1_meet : iter 81 9152146 = iter 81 82369313 := by
  decide +kernel
/-- Cell 2 at j = 3972: u = 7 + 3972*8 = 31783, B = 18307090, arrivals 148/148. -/
theorem cell2_arrivals :
    iter 148 18307090 = 1 ∧ iter 148 164763809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18307090 ↔ P 164763809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 434927. -/
theorem cell2_meet : iter 26 18307090 = iter 26 164763809 := by
  decide +kernel
/-- Cell 3 at j = 3972: u = 11 + 3972*16 = 63563, B = 36612370, arrivals 130/92. -/
theorem cell3_arrivals :
    iter 130 36612370 = 1 ∧ iter 92 329511329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36612370 ↔ P 329511329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 36612370 = iter 129 329511329 := by
  decide +kernel
/-- Cell 4 at j = 3972: u = 19 + 3972*32 = 127123, B = 73222930, arrivals 85/85. -/
theorem cell4_arrivals :
    iter 85 73222930 = 1 ∧ iter 85 659006369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73222930 ↔ P 659006369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 869789. -/
theorem cell4_meet : iter 27 73222930 = iter 27 659006369 := by
  decide +kernel
/-- Cell 5 at j = 3972: u = 3 + 3972*64 = 254211, B = 146425618, arrivals 132/189. -/
theorem cell5_arrivals :
    iter 132 146425618 = 1 ∧ iter 189 1317830561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146425618 ↔ P 1317830561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 146425618 ≠ iter k 1317830561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3972: u = 99 + 3972*128 = 508515, B = 292904722, arrivals 63/95. -/
theorem cell6_arrivals :
    iter 63 292904722 = 1 ∧ iter 95 2636142497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292904722 ↔ P 2636142497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 94, value 2. -/
theorem cell6_meet : iter 94 292904722 = iter 94 2636142497 := by
  decide +kernel
/-- Cell 7 at j = 3972: u = 35 + 3972*256 = 1016867, B = 585715474, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 585715474 = 1 ∧ iter 153 5271439265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585715474 ↔ P 5271439265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58637684. -/
theorem cell7_meet : iter 16 585715474 = iter 16 5271439265 := by
  decide +kernel
/-- Cell 8 at j = 3972: u = 419 + 3972*512 = 2034083, B = 1171631890, arrivals 219/97. -/
theorem cell8_arrivals :
    iter 219 1171631890 = 1 ∧ iter 97 10544687009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171631890 ↔ P 10544687009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 218, value 2. -/
theorem cell8_meet : iter 218 1171631890 = iter 218 10544687009 := by
  decide +kernel
/-- Cell 9 at j = 3972: u = 675 + 3972*1024 = 4068003, B = 2343169810, arrivals 166/220. -/
theorem cell9_arrivals :
    iter 166 2343169810 = 1 ∧ iter 220 21088528289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2343169810 ↔ P 21088528289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 219, value 2. -/
theorem cell9_meet : iter 219 2343169810 = iter 219 21088528289 := by
  decide +kernel
/-- Cell 10 at j = 3972: u = 163 + 3972*2048 = 8134819, B = 4685655826, arrivals 91/240. -/
theorem cell10_arrivals :
    iter 91 4685655826 = 1 ∧ iter 240 42170902433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4685655826 ↔ P 42170902433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4685655826 ≠ iter k 42170902433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3972: u = 1187 + 3972*4096 = 16270499, B = 9371807506, arrivals 195/138. -/
theorem cell11_arrivals :
    iter 195 9371807506 = 1 ∧ iter 138 84346267553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9371807506 ↔ P 84346267553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9371807506 ≠ iter k 84346267553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3972: u = 7331 + 3972*8192 = 32545955, B = 18746470162, arrivals 177/169. -/
theorem cell12_arrivals :
    iter 177 18746470162 = 1 ∧ iter 169 168718231457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18746470162 ↔ P 168718231457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 18746470162 = iter 176 168718231457 := by
  decide +kernel
/-- Cell 13 at j = 3972: u = 3235 + 3972*16384 = 65080483, B = 37486358290, arrivals 197/140. -/
theorem cell13_arrivals :
    iter 197 37486358290 = 1 ∧ iter 140 337377224609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37486358290 ↔ P 337377224609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37486358290 ≠ iter k 337377224609 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3972: u = 11427 + 3972*32768 = 130165923, B = 74975571730, arrivals 187/160. -/
theorem cell14_arrivals :
    iter 187 74975571730 = 1 ∧ iter 160 674780145569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74975571730 ↔ P 674780145569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74975571730 ≠ iter k 674780145569 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3972: u = 27811 + 3972*131072 = 520645795, B = 299891978002, arrivals 200/143. -/
theorem cell16_arrivals :
    iter 200 299891978002 = 1 ∧ iter 143 2699027802017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299891978002 ↔ P 2699027802017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 299891978002 ≠ iter k 2699027802017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3972: u = 224419 + 3972*262144 = 1041460387, B = 599881182994, arrivals 182/174. -/
theorem cell17_arrivals :
    iter 182 599881182994 = 1 ∧ iter 174 5398930646945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599881182994 ↔ P 5398930646945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 599881182994 = iter 181 5398930646945 := by
  decide +kernel
/-- Cell 18 at j = 3972: u = 93347 + 3972*524288 = 2082565283, B = 1199557603090, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 1199557603090 = 1 ∧ iter 156 10796018427809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199557603090 ↔ P 10796018427809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 2407251275. -/
theorem cell18_meet : iter 47 1199557603090 = iter 47 10796018427809 := by
  decide +kernel
/-- Cell 28 at j = 3972: u = 409824419 + 3972*452984832 = 1799665577123, B = 1036607372422930, arrivals 299/196. -/
theorem cell28_arrivals :
    iter 299 1036607372422930 = 1 ∧ iter 196 9329466351806369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036607372422930 ↔ P 9329466351806369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1036607372422930 ≠ iter k 9329466351806369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3972: [0, 5, 10, 11, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4575826 ≠ iter k 41182433 ∧
    iter k 146425618 ≠ iter k 1317830561 ∧
    iter k 4685655826 ≠ iter k 42170902433 ∧
    iter k 9371807506 ≠ iter k 84346267553 ∧
    iter k 37486358290 ≠ iter k 337377224609 ∧
    iter k 74975571730 ≠ iter k 674780145569 ∧
    iter k 299891978002 ≠ iter k 2699027802017 ∧
    iter k 1036607372422930 ≠ iter k 9329466351806369 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3972
