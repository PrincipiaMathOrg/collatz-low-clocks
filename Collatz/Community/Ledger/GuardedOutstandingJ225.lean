set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 225.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 225, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 225 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 225.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ225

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










/-- Cell 0 at j = 225: u = 0 + 225*2 = 450, B = 259282, arrivals 53/164. -/
theorem cell0_arrivals :
    iter 53 259282 = 1 ∧ iter 164 2333537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259282 ↔ P 2333537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 259282 ≠ iter k 2333537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 225: u = 1 + 225*4 = 901, B = 519058, arrivals 100/146. -/
theorem cell1_arrivals :
    iter 100 519058 = 1 ∧ iter 146 4671521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519058 ↔ P 4671521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 519058 = iter 145 4671521 := by
  decide +kernel
/-- Cell 2 at j = 225: u = 7 + 225*8 = 1807, B = 1040914, arrivals 90/128. -/
theorem cell2_arrivals :
    iter 90 1040914 = 1 ∧ iter 128 9368225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040914 ↔ P 9368225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 1040914 = iter 127 9368225 := by
  decide +kernel
/-- Cell 3 at j = 225: u = 11 + 225*16 = 3611, B = 2080018, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 2080018 = 1 ∧ iter 129 18720161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2080018 ↔ P 18720161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 37568. -/
theorem cell3_meet : iter 47 2080018 = iter 47 18720161 := by
  decide +kernel
/-- Cell 4 at j = 225: u = 19 + 225*32 = 7219, B = 4158226, arrivals 122/122. -/
theorem cell4_arrivals :
    iter 122 4158226 = 1 ∧ iter 122 37424033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4158226 ↔ P 37424033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 444548. -/
theorem cell4_meet : iter 27 4158226 = iter 27 37424033 := by
  decide +kernel
/-- Cell 5 at j = 225: u = 3 + 225*64 = 14403, B = 8296210, arrivals 131/107. -/
theorem cell5_arrivals :
    iter 131 8296210 = 1 ∧ iter 107 74665889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8296210 ↔ P 74665889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 8296210 = iter 130 74665889 := by
  decide +kernel
/-- Cell 6 at j = 225: u = 99 + 225*128 = 28899, B = 16645906, arrivals 108/108. -/
theorem cell6_arrivals :
    iter 108 16645906 = 1 ∧ iter 108 149813153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16645906 ↔ P 149813153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 6599. -/
theorem cell6_meet : iter 43 16645906 = iter 43 149813153 := by
  decide +kernel
/-- Cell 7 at j = 225: u = 35 + 225*256 = 57635, B = 33197842, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 33197842 = 1 ∧ iter 171 298780577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33197842 ↔ P 298780577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 4985300. -/
theorem cell7_meet : iter 17 33197842 = iter 17 298780577 := by
  decide +kernel
/-- Cell 8 at j = 225: u = 419 + 225*512 = 115619, B = 66596626, arrivals 134/134. -/
theorem cell8_arrivals :
    iter 134 66596626 = 1 ∧ iter 134 599369633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66596626 ↔ P 599369633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 1186616. -/
theorem cell8_meet : iter 28 66596626 = iter 28 599369633 := by
  decide +kernel
/-- Cell 9 at j = 225: u = 675 + 225*1024 = 231075, B = 133099282, arrivals 97/97. -/
theorem cell9_arrivals :
    iter 97 133099282 = 1 ∧ iter 97 1197893537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133099282 ↔ P 1197893537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 8432201. -/
theorem cell9_meet : iter 23 133099282 = iter 23 1197893537 := by
  decide +kernel
/-- Cell 10 at j = 225: u = 163 + 225*2048 = 460963, B = 265514770, arrivals 98/220. -/
theorem cell10_arrivals :
    iter 98 265514770 = 1 ∧ iter 220 2389632929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265514770 ↔ P 2389632929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 219, value 2. -/
theorem cell10_meet : iter 219 265514770 = iter 219 2389632929 := by
  decide +kernel
/-- Cell 11 at j = 225: u = 1187 + 225*4096 = 922787, B = 531525394, arrivals 197/175. -/
theorem cell11_arrivals :
    iter 197 531525394 = 1 ∧ iter 175 4783728545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531525394 ↔ P 4783728545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 196, value 2. -/
theorem cell11_meet : iter 196 531525394 = iter 196 4783728545 := by
  decide +kernel
/-- Cell 12 at j = 225: u = 7331 + 225*8192 = 1850531, B = 1065905938, arrivals 138/146. -/
theorem cell12_arrivals :
    iter 138 1065905938 = 1 ∧ iter 146 9593153441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065905938 ↔ P 9593153441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 1065905938 = iter 145 9593153441 := by
  decide +kernel
/-- Cell 13 at j = 225: u = 3235 + 225*16384 = 3689635, B = 2125229842, arrivals 101/139. -/
theorem cell13_arrivals :
    iter 101 2125229842 = 1 ∧ iter 139 19127068577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2125229842 ↔ P 19127068577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 138, value 2. -/
theorem cell13_meet : iter 138 2125229842 = iter 138 19127068577 := by
  decide +kernel
/-- Cell 14 at j = 225: u = 11427 + 225*32768 = 7384227, B = 4253314834, arrivals 167/178. -/
theorem cell14_arrivals :
    iter 167 4253314834 = 1 ∧ iter 178 38279833505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4253314834 ↔ P 38279833505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4253314834 ≠ iter k 38279833505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 225: u = 27811 + 225*131072 = 29519011, B = 17002950418, arrivals 118/142. -/
theorem cell16_arrivals :
    iter 118 17002950418 = 1 ∧ iter 142 153026553761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17002950418 ↔ P 153026553761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 141, value 2. -/
theorem cell16_meet : iter 141 17002950418 = iter 141 153026553761 := by
  decide +kernel
/-- Cell 17 at j = 225: u = 224419 + 225*262144 = 59206819, B = 34103127826, arrivals 208/143. -/
theorem cell17_arrivals :
    iter 208 34103127826 = 1 ∧ iter 143 306928150433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34103127826 ↔ P 306928150433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 34103127826 ≠ iter k 306928150433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 225: u = 93347 + 225*524288 = 118058147, B = 68001492754, arrivals 190/190. -/
theorem cell18_arrivals :
    iter 190 68001492754 = 1 ∧ iter 190 612013434785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68001492754 ↔ P 612013434785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 65, value 379496. -/
theorem cell18_meet : iter 65 68001492754 = iter 65 612013434785 := by
  decide +kernel
/-- Cell 28 at j = 225: u = 409824419 + 225*452984832 = 102331411619, B = 58942893092626, arrivals 179/222. -/
theorem cell28_arrivals :
    iter 179 58942893092626 = 1 ∧ iter 222 530486037833633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58942893092626 ↔ P 530486037833633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 58942893092626 ≠ iter k 530486037833633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 225: [0, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 259282 ≠ iter k 2333537 ∧
    iter k 4253314834 ≠ iter k 38279833505 ∧
    iter k 34103127826 ≠ iter k 306928150433 ∧
    iter k 58942893092626 ≠ iter k 530486037833633 :=
  ⟨cell0_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ225
