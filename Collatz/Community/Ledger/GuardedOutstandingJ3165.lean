set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3165.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3165, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3165 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3165.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3165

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










/-- Cell 0 at j = 3165: u = 0 + 3165*2 = 6330, B = 3646162, arrivals 76/87. -/
theorem cell0_arrivals :
    iter 76 3646162 = 1 ∧ iter 87 32815457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3646162 ↔ P 32815457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3646162 ≠ iter k 32815457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3165: u = 1 + 3165*4 = 12661, B = 7292818, arrivals 126/134. -/
theorem cell1_arrivals :
    iter 126 7292818 = 1 ∧ iter 134 65635361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7292818 ↔ P 65635361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7292818 = iter 133 65635361 := by
  decide +kernel
/-- Cell 2 at j = 3165: u = 7 + 3165*8 = 25327, B = 14588434, arrivals 135/146. -/
theorem cell2_arrivals :
    iter 135 14588434 = 1 ∧ iter 146 131295905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14588434 ↔ P 131295905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14588434 ≠ iter k 131295905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3165: u = 11 + 3165*16 = 50651, B = 29175058, arrivals 71/147. -/
theorem cell3_arrivals :
    iter 71 29175058 = 1 ∧ iter 147 262575521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29175058 ↔ P 262575521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 29175058 = iter 146 262575521 := by
  decide +kernel
/-- Cell 4 at j = 3165: u = 19 + 3165*32 = 101299, B = 58348306, arrivals 80/148. -/
theorem cell4_arrivals :
    iter 80 58348306 = 1 ∧ iter 148 525134753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58348306 ↔ P 525134753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 58348306 = iter 147 525134753 := by
  decide +kernel
/-- Cell 5 at j = 3165: u = 3 + 3165*64 = 202563, B = 116676370, arrivals 138/92. -/
theorem cell5_arrivals :
    iter 138 116676370 = 1 ∧ iter 92 1050087329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116676370 ↔ P 1050087329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 116676370 = iter 137 1050087329 := by
  decide +kernel
/-- Cell 6 at j = 3165: u = 99 + 3165*128 = 405219, B = 233406226, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 233406226 = 1 ∧ iter 150 2100656033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233406226 ↔ P 2100656033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 911. -/
theorem cell6_meet : iter 121 233406226 = iter 121 2100656033 := by
  decide +kernel
/-- Cell 7 at j = 3165: u = 35 + 3165*256 = 810275, B = 466718482, arrivals 140/132. -/
theorem cell7_arrivals :
    iter 140 466718482 = 1 ∧ iter 132 4200466337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466718482 ↔ P 4200466337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 139, value 2. -/
theorem cell7_meet : iter 139 466718482 = iter 139 4200466337 := by
  decide +kernel
/-- Cell 8 at j = 3165: u = 419 + 3165*512 = 1620899, B = 933637906, arrivals 190/190. -/
theorem cell8_arrivals :
    iter 190 933637906 = 1 ∧ iter 190 8402741153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933637906 ↔ P 8402741153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 3119159. -/
theorem cell8_meet : iter 32 933637906 = iter 32 8402741153 := by
  decide +kernel
/-- Cell 9 at j = 3165: u = 675 + 3165*1024 = 3241635, B = 1867181842, arrivals 123/137. -/
theorem cell9_arrivals :
    iter 123 1867181842 = 1 ∧ iter 137 16804636577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1867181842 ↔ P 16804636577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1867181842 = iter 136 16804636577 := by
  decide +kernel
/-- Cell 10 at j = 3165: u = 163 + 3165*2048 = 6482083, B = 3733679890, arrivals 143/154. -/
theorem cell10_arrivals :
    iter 143 3733679890 = 1 ∧ iter 154 33603119009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3733679890 ↔ P 33603119009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3733679890 ≠ iter k 33603119009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3165: u = 1187 + 3165*4096 = 12965027, B = 7467855634, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 7467855634 = 1 ∧ iter 155 67210700705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7467855634 ↔ P 67210700705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 568371674. -/
theorem cell11_meet : iter 37 7467855634 = iter 37 67210700705 := by
  decide +kernel
/-- Cell 12 at j = 3165: u = 7331 + 3165*8192 = 25935011, B = 14938566418, arrivals 156/156. -/
theorem cell12_arrivals :
    iter 156 14938566418 = 1 ∧ iter 156 134447097761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14938566418 ↔ P 134447097761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 127, value 911. -/
theorem cell12_meet : iter 127 14938566418 = iter 127 134447097761 := by
  decide +kernel
/-- Cell 13 at j = 3165: u = 3235 + 3165*16384 = 51858595, B = 29870550802, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 29870550802 = 1 ∧ iter 157 268834957217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29870550802 ↔ P 268834957217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 4214792. -/
theorem cell13_meet : iter 54 29870550802 = iter 54 268834957217 := by
  decide +kernel
/-- Cell 14 at j = 3165: u = 11427 + 3165*32768 = 103722147, B = 59743956754, arrivals 231/158. -/
theorem cell14_arrivals :
    iter 231 59743956754 = 1 ∧ iter 158 537695610785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59743956754 ↔ P 537695610785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59743956754 ≠ iter k 537695610785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3165: u = 27811 + 3165*131072 = 414870691, B = 238965518098, arrivals 160/214. -/
theorem cell16_arrivals :
    iter 160 238965518098 = 1 ∧ iter 214 2150689662881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238965518098 ↔ P 2150689662881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 213, value 2. -/
theorem cell16_meet : iter 213 238965518098 = iter 213 2150689662881 := by
  decide +kernel
/-- Cell 17 at j = 3165: u = 224419 + 3165*262144 = 829910179, B = 478028263186, arrivals 169/272. -/
theorem cell17_arrivals :
    iter 169 478028263186 = 1 ∧ iter 272 4302254368673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478028263186 ↔ P 4302254368673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 478028263186 ≠ iter k 4302254368673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3165: u = 93347 + 3165*524288 = 1659464867, B = 955851763474, arrivals 132/151. -/
theorem cell18_arrivals :
    iter 132 955851763474 = 1 ∧ iter 151 8602665871265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955851763474 ↔ P 8602665871265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 955851763474 ≠ iter k 8602665871265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3165: u = 409824419 + 3165*452984832 = 1434106817699, B = 826045526994706, arrivals 297/389. -/
theorem cell28_arrivals :
    iter 297 826045526994706 = 1 ∧ iter 389 7434409742952353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826045526994706 ↔ P 7434409742952353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 388, value 2. -/
theorem cell28_meet : iter 388 826045526994706 = iter 388 7434409742952353 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3165: [0, 2, 10, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3646162 ≠ iter k 32815457 ∧
    iter k 14588434 ≠ iter k 131295905 ∧
    iter k 3733679890 ≠ iter k 33603119009 ∧
    iter k 59743956754 ≠ iter k 537695610785 ∧
    iter k 478028263186 ≠ iter k 4302254368673 ∧
    iter k 955851763474 ≠ iter k 8602665871265 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3165
