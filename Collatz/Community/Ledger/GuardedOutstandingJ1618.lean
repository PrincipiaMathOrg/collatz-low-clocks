set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1618.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1618, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1618 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1618.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1618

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










/-- Cell 0 at j = 1618: u = 0 + 1618*2 = 3236, B = 1864018, arrivals 94/94. -/
theorem cell0_arrivals :
    iter 94 1864018 = 1 ∧ iter 94 16776161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1864018 ↔ P 16776161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 21305. -/
theorem cell0_meet : iter 54 1864018 = iter 54 16776161 := by
  decide +kernel
/-- Cell 1 at j = 1618: u = 1 + 1618*4 = 6473, B = 3728530, arrivals 95/76. -/
theorem cell1_arrivals :
    iter 95 3728530 = 1 ∧ iter 76 33556769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3728530 ↔ P 33556769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3728530 ≠ iter k 33556769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1618: u = 7 + 1618*8 = 12951, B = 7459858, arrivals 77/96. -/
theorem cell2_arrivals :
    iter 77 7459858 = 1 ∧ iter 96 67138721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7459858 ↔ P 67138721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7459858 ≠ iter k 67138721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1618: u = 11 + 1618*16 = 25899, B = 14917906, arrivals 124/97. -/
theorem cell3_arrivals :
    iter 124 14917906 = 1 ∧ iter 97 134261153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14917906 ↔ P 134261153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14917906 ≠ iter k 134261153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1618: u = 19 + 1618*32 = 51795, B = 29834002, arrivals 79/182. -/
theorem cell4_arrivals :
    iter 79 29834002 = 1 ∧ iter 182 268506017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29834002 ↔ P 268506017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29834002 ≠ iter k 268506017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1618: u = 3 + 1618*64 = 103555, B = 59647762, arrivals 156/129. -/
theorem cell5_arrivals :
    iter 156 59647762 = 1 ∧ iter 129 536829857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59647762 ↔ P 536829857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 59647762 ≠ iter k 536829857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1618: u = 99 + 1618*128 = 207203, B = 119349010, arrivals 157/157. -/
theorem cell6_arrivals :
    iter 157 119349010 = 1 ∧ iter 157 1074141089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119349010 ↔ P 1074141089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 72668360. -/
theorem cell6_meet : iter 34 119349010 = iter 34 1074141089 := by
  decide +kernel
/-- Cell 7 at j = 1618: u = 35 + 1618*256 = 414243, B = 238604050, arrivals 131/66. -/
theorem cell7_arrivals :
    iter 131 238604050 = 1 ∧ iter 66 2147436449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238604050 ↔ P 2147436449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 238604050 ≠ iter k 2147436449 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1618: u = 419 + 1618*512 = 828835, B = 477409042, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 477409042 = 1 ∧ iter 167 4296681377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477409042 ↔ P 4296681377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 80653745. -/
theorem cell8_meet : iter 20 477409042 = iter 20 4296681377 := by
  decide +kernel
/-- Cell 9 at j = 1618: u = 675 + 1618*1024 = 1657507, B = 954724114, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 954724114 = 1 ∧ iter 103 8592517025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954724114 ↔ P 8592517025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 4036844. -/
theorem cell9_meet : iter 38 954724114 = iter 38 8592517025 := by
  decide +kernel
/-- Cell 10 at j = 1618: u = 163 + 1618*2048 = 3313827, B = 1908764434, arrivals 131/131. -/
theorem cell10_arrivals :
    iter 131 1908764434 = 1 ∧ iter 131 17178879905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1908764434 ↔ P 17178879905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 41, value 3026549. -/
theorem cell10_meet : iter 41 1908764434 = iter 41 17178879905 := by
  decide +kernel
/-- Cell 11 at j = 1618: u = 1187 + 1618*4096 = 6628515, B = 3818024722, arrivals 189/189. -/
theorem cell11_arrivals :
    iter 189 3818024722 = 1 ∧ iter 189 34362222497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3818024722 ↔ P 34362222497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 32287376. -/
theorem cell11_meet : iter 37 3818024722 = iter 37 34362222497 := by
  decide +kernel
/-- Cell 12 at j = 1618: u = 7331 + 1618*8192 = 13261987, B = 7638904594, arrivals 201/190. -/
theorem cell12_arrivals :
    iter 201 7638904594 = 1 ∧ iter 190 68750141345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7638904594 ↔ P 68750141345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7638904594 ≠ iter k 68750141345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1618: u = 3235 + 1618*16384 = 26512547, B = 15271227154, arrivals 191/137. -/
theorem cell13_arrivals :
    iter 191 15271227154 = 1 ∧ iter 137 137441044385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15271227154 ↔ P 137441044385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 15271227154 = iter 190 137441044385 := by
  decide +kernel
/-- Cell 14 at j = 1618: u = 11427 + 1618*32768 = 53030051, B = 30545309458, arrivals 203/192. -/
theorem cell14_arrivals :
    iter 203 30545309458 = 1 ∧ iter 192 274907785121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30545309458 ↔ P 274907785121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30545309458 ≠ iter k 274907785121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1618: u = 27811 + 1618*131072 = 212102307, B = 122170928914, arrivals 110/110. -/
theorem cell16_arrivals :
    iter 110 122170928914 = 1 ∧ iter 110 1099538360225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122170928914 ↔ P 1099538360225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 718274. -/
theorem cell16_meet : iter 57 122170928914 = iter 57 1099538360225 := by
  decide +kernel
/-- Cell 17 at j = 1618: u = 224419 + 1618*262144 = 424373411, B = 244439084818, arrivals 176/176. -/
theorem cell17_arrivals :
    iter 176 244439084818 = 1 ∧ iter 176 2199951763361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244439084818 ↔ P 2199951763361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 115, value 83153. -/
theorem cell17_meet : iter 115 244439084818 = iter 115 2199951763361 := by
  decide +kernel
/-- Cell 18 at j = 1618: u = 93347 + 1618*524288 = 848391331, B = 488673406738, arrivals 131/169. -/
theorem cell18_arrivals :
    iter 131 488673406738 = 1 ∧ iter 169 4398060660641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488673406738 ↔ P 4398060660641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 488673406738 = iter 168 4398060660641 := by
  decide +kernel
/-- Cell 28 at j = 1618: u = 409824419 + 1618*452984832 = 733339282595, B = 422403426774802, arrivals 201/196. -/
theorem cell28_arrivals :
    iter 201 422403426774802 = 1 ∧ iter 196 3801630840973217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422403426774802 ↔ P 3801630840973217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 422403426774802 ≠ iter k 3801630840973217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1618: [1, 2, 3, 4, 5, 7, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3728530 ≠ iter k 33556769 ∧
    iter k 7459858 ≠ iter k 67138721 ∧
    iter k 14917906 ≠ iter k 134261153 ∧
    iter k 29834002 ≠ iter k 268506017 ∧
    iter k 59647762 ≠ iter k 536829857 ∧
    iter k 238604050 ≠ iter k 2147436449 ∧
    iter k 7638904594 ≠ iter k 68750141345 ∧
    iter k 30545309458 ≠ iter k 274907785121 ∧
    iter k 422403426774802 ≠ iter k 3801630840973217 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1618
