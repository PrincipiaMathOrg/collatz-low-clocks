set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1720.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1720, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1720 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1720.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1720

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










/-- Cell 0 at j = 1720: u = 0 + 1720*2 = 3440, B = 1981522, arrivals 83/186. -/
theorem cell0_arrivals :
    iter 83 1981522 = 1 ∧ iter 186 17833697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1981522 ↔ P 17833697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1981522 ≠ iter k 17833697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1720: u = 1 + 1720*4 = 6881, B = 3963538, arrivals 111/187. -/
theorem cell1_arrivals :
    iter 111 3963538 = 1 ∧ iter 187 35671841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3963538 ↔ P 35671841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 186, value 2. -/
theorem cell1_meet : iter 186 3963538 = iter 186 35671841 := by
  decide +kernel
/-- Cell 2 at j = 1720: u = 7 + 1720*8 = 13767, B = 7929874, arrivals 112/115. -/
theorem cell2_arrivals :
    iter 112 7929874 = 1 ∧ iter 115 71368865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7929874 ↔ P 71368865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7929874 ≠ iter k 71368865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1720: u = 11 + 1720*16 = 27531, B = 15857938, arrivals 124/208. -/
theorem cell3_arrivals :
    iter 124 15857938 = 1 ∧ iter 208 142721441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15857938 ↔ P 142721441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 207, value 2. -/
theorem cell3_meet : iter 207 15857938 = iter 207 142721441 := by
  decide +kernel
/-- Cell 4 at j = 1720: u = 19 + 1720*32 = 55059, B = 31714066, arrivals 117/87. -/
theorem cell4_arrivals :
    iter 117 31714066 = 1 ∧ iter 87 285426593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31714066 ↔ P 285426593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 2. -/
theorem cell4_meet : iter 116 31714066 = iter 116 285426593 := by
  decide +kernel
/-- Cell 5 at j = 1720: u = 3 + 1720*64 = 110083, B = 63407890, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 63407890 = 1 ∧ iter 134 570671009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63407890 ↔ P 570671009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 79, value 34445. -/
theorem cell5_meet : iter 79 63407890 = iter 79 570671009 := by
  decide +kernel
/-- Cell 6 at j = 1720: u = 99 + 1720*128 = 220259, B = 126869266, arrivals 119/146. -/
theorem cell6_arrivals :
    iter 119 126869266 = 1 ∧ iter 146 1141823393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126869266 ↔ P 1141823393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 126869266 ≠ iter k 1141823393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1720: u = 35 + 1720*256 = 440355, B = 253644562, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 253644562 = 1 ∧ iter 174 2282801057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253644562 ↔ P 2282801057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25393097. -/
theorem cell7_meet : iter 16 253644562 = iter 16 2282801057 := by
  decide +kernel
/-- Cell 8 at j = 1720: u = 419 + 1720*512 = 881059, B = 507490066, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 507490066 = 1 ∧ iter 148 4567410593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507490066 ↔ P 4567410593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 38104733. -/
theorem cell8_meet : iter 18 507490066 = iter 18 4567410593 := by
  decide +kernel
/-- Cell 9 at j = 1720: u = 675 + 1720*1024 = 1761955, B = 1014886162, arrivals 149/195. -/
theorem cell9_arrivals :
    iter 149 1014886162 = 1 ∧ iter 195 9133975457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014886162 ↔ P 9133975457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 194, value 2. -/
theorem cell9_meet : iter 194 1014886162 = iter 194 9133975457 := by
  decide +kernel
/-- Cell 10 at j = 1720: u = 163 + 1720*2048 = 3522723, B = 2029088530, arrivals 107/196. -/
theorem cell10_arrivals :
    iter 107 2029088530 = 1 ∧ iter 196 18261796769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2029088530 ↔ P 18261796769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2029088530 ≠ iter k 18261796769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1720: u = 1187 + 1720*4096 = 7046307, B = 4058672914, arrivals 178/140. -/
theorem cell11_arrivals :
    iter 178 4058672914 = 1 ∧ iter 140 36528056225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4058672914 ↔ P 36528056225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 4058672914 = iter 177 36528056225 := by
  decide +kernel
/-- Cell 12 at j = 1720: u = 7331 + 1720*8192 = 14097571, B = 8120200978, arrivals 160/141. -/
theorem cell12_arrivals :
    iter 160 8120200978 = 1 ∧ iter 141 73081808801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8120200978 ↔ P 73081808801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8120200978 ≠ iter k 73081808801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1720: u = 3235 + 1720*16384 = 28183715, B = 16233819922, arrivals 180/180. -/
theorem cell13_arrivals :
    iter 180 16233819922 = 1 ∧ iter 180 146104379297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16233819922 ↔ P 146104379297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 9784361. -/
theorem cell13_meet : iter 63 16233819922 = iter 63 146104379297 := by
  decide +kernel
/-- Cell 14 at j = 1720: u = 11427 + 1720*32768 = 56372387, B = 32470494994, arrivals 200/181. -/
theorem cell14_arrivals :
    iter 200 32470494994 = 1 ∧ iter 181 292234454945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32470494994 ↔ P 292234454945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32470494994 ≠ iter k 292234454945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1720: u = 27811 + 1720*131072 = 225471651, B = 129871671058, arrivals 156/145. -/
theorem cell16_arrivals :
    iter 156 129871671058 = 1 ∧ iter 145 1168845039521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129871671058 ↔ P 1168845039521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 129871671058 ≠ iter k 1168845039521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1720: u = 224419 + 1720*262144 = 451112099, B = 259840569106, arrivals 195/195. -/
theorem cell17_arrivals :
    iter 195 259840569106 = 1 ∧ iter 195 2338565121953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259840569106 ↔ P 2338565121953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 107, value 31043. -/
theorem cell17_meet : iter 107 259840569106 = iter 107 2338565121953 := by
  decide +kernel
/-- Cell 18 at j = 1720: u = 93347 + 1720*524288 = 901868707, B = 519476375314, arrivals 166/204. -/
theorem cell18_arrivals :
    iter 166 519476375314 = 1 ∧ iter 204 4675287377825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519476375314 ↔ P 4675287377825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 519476375314 = iter 203 4675287377825 := by
  decide +kernel
/-- Cell 28 at j = 1720: u = 409824419 + 1720*452984832 = 779543735459, B = 449017191624466, arrivals 228/171. -/
theorem cell28_arrivals :
    iter 228 449017191624466 = 1 ∧ iter 171 4041154724620193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449017191624466 ↔ P 4041154724620193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 449017191624466 ≠ iter k 4041154724620193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1720: [0, 2, 6, 10, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1981522 ≠ iter k 17833697 ∧
    iter k 7929874 ≠ iter k 71368865 ∧
    iter k 126869266 ≠ iter k 1141823393 ∧
    iter k 2029088530 ≠ iter k 18261796769 ∧
    iter k 8120200978 ≠ iter k 73081808801 ∧
    iter k 32470494994 ≠ iter k 292234454945 ∧
    iter k 129871671058 ≠ iter k 1168845039521 ∧
    iter k 449017191624466 ≠ iter k 4041154724620193 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1720
