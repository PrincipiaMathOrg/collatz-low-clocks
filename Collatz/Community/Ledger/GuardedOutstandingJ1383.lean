set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1383.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1383, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1383 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1383.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1383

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










/-- Cell 0 at j = 1383: u = 0 + 1383*2 = 2766, B = 1593298, arrivals 127/70. -/
theorem cell0_arrivals :
    iter 127 1593298 = 1 ∧ iter 70 14339681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1593298 ↔ P 14339681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1593298 ≠ iter k 14339681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1383: u = 1 + 1383*4 = 5533, B = 3187090, arrivals 71/117. -/
theorem cell1_arrivals :
    iter 71 3187090 = 1 ∧ iter 117 28683809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3187090 ↔ P 28683809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 3187090 = iter 116 28683809 := by
  decide +kernel
/-- Cell 2 at j = 1383: u = 7 + 1383*8 = 11071, B = 6376978, arrivals 102/99. -/
theorem cell2_arrivals :
    iter 102 6376978 = 1 ∧ iter 99 57392801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6376978 ↔ P 57392801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6376978 ≠ iter k 57392801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1383: u = 11 + 1383*16 = 22139, B = 12752146, arrivals 73/100. -/
theorem cell3_arrivals :
    iter 73 12752146 = 1 ∧ iter 100 114769313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12752146 ↔ P 114769313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12752146 ≠ iter k 114769313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1383: u = 19 + 1383*32 = 44275, B = 25502482, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 25502482 = 1 ∧ iter 153 229522337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25502482 ↔ P 229522337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 72, value 65657. -/
theorem cell4_meet : iter 72 25502482 = iter 72 229522337 := by
  decide +kernel
/-- Cell 5 at j = 1383: u = 3 + 1383*64 = 88515, B = 50984722, arrivals 178/132. -/
theorem cell5_arrivals :
    iter 178 50984722 = 1 ∧ iter 132 458862497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50984722 ↔ P 458862497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 50984722 = iter 177 458862497 := by
  decide +kernel
/-- Cell 6 at j = 1383: u = 99 + 1383*128 = 177123, B = 102022930, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 102022930 = 1 ∧ iter 103 918206369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102022930 ↔ P 918206369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 80, value 344. -/
theorem cell6_meet : iter 80 102022930 = iter 80 918206369 := by
  decide +kernel
/-- Cell 7 at j = 1383: u = 35 + 1383*256 = 354083, B = 203951890, arrivals 142/161. -/
theorem cell7_arrivals :
    iter 142 203951890 = 1 ∧ iter 161 1835567009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203951890 ↔ P 1835567009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 203951890 ≠ iter k 1835567009 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1383: u = 419 + 1383*512 = 708515, B = 408104722, arrivals 105/181. -/
theorem cell8_arrivals :
    iter 105 408104722 = 1 ∧ iter 181 3672942497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408104722 ↔ P 3672942497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 408104722 = iter 180 3672942497 := by
  decide +kernel
/-- Cell 9 at j = 1383: u = 675 + 1383*1024 = 1416867, B = 816115474, arrivals 106/158. -/
theorem cell9_arrivals :
    iter 106 816115474 = 1 ∧ iter 158 7345039265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816115474 ↔ P 7345039265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 816115474 = iter 157 7345039265 := by
  decide +kernel
/-- Cell 10 at j = 1383: u = 163 + 1383*2048 = 2832547, B = 1631547154, arrivals 164/175. -/
theorem cell10_arrivals :
    iter 164 1631547154 = 1 ∧ iter 175 14683924385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1631547154 ↔ P 14683924385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1631547154 ≠ iter k 14683924385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1383: u = 1187 + 1383*4096 = 5665955, B = 3263590162, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 3263590162 = 1 ∧ iter 146 29372311457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3263590162 ↔ P 29372311457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 737633. -/
theorem cell11_meet : iter 66 3263590162 = iter 66 29372311457 := by
  decide +kernel
/-- Cell 12 at j = 1383: u = 7331 + 1383*8192 = 11336867, B = 6530035474, arrivals 185/166. -/
theorem cell12_arrivals :
    iter 185 6530035474 = 1 ∧ iter 166 58770319265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6530035474 ↔ P 58770319265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6530035474 ≠ iter k 58770319265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1383: u = 3235 + 1383*16384 = 22662307, B = 13053488914, arrivals 186/167. -/
theorem cell13_arrivals :
    iter 186 13053488914 = 1 ∧ iter 167 117481400225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13053488914 ↔ P 117481400225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13053488914 ≠ iter k 117481400225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1383: u = 11427 + 1383*32768 = 45329571, B = 26109832978, arrivals 168/149. -/
theorem cell14_arrivals :
    iter 168 26109832978 = 1 ∧ iter 149 234988496801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26109832978 ↔ P 234988496801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26109832978 ≠ iter k 234988496801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1383: u = 27811 + 1383*131072 = 181300387, B = 104429022994, arrivals 105/189. -/
theorem cell16_arrivals :
    iter 105 104429022994 = 1 ∧ iter 189 939861206945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104429022994 ↔ P 939861206945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 188, value 2. -/
theorem cell16_meet : iter 188 104429022994 = iter 188 939861206945 := by
  decide +kernel
/-- Cell 17 at j = 1383: u = 224419 + 1383*262144 = 362769571, B = 208955272978, arrivals 171/144. -/
theorem cell17_arrivals :
    iter 171 208955272978 = 1 ∧ iter 144 1880597456801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208955272978 ↔ P 1880597456801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 208955272978 ≠ iter k 1880597456801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1383: u = 93347 + 1383*524288 = 725183651, B = 417705783058, arrivals 145/191. -/
theorem cell18_arrivals :
    iter 145 417705783058 = 1 ∧ iter 191 3759352047521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417705783058 ↔ P 3759352047521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 417705783058 = iter 190 3759352047521 := by
  decide +kernel
/-- Cell 28 at j = 1383: u = 409824419 + 1383*452984832 = 626887847075, B = 361087399915282, arrivals 272/272. -/
theorem cell28_arrivals :
    iter 272 361087399915282 = 1 ∧ iter 272 3249786599237537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361087399915282 ↔ P 3249786599237537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 36272105228. -/
theorem cell28_meet : iter 64 361087399915282 = iter 64 3249786599237537 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1383: [0, 2, 3, 7, 10, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1593298 ≠ iter k 14339681 ∧
    iter k 6376978 ≠ iter k 57392801 ∧
    iter k 12752146 ≠ iter k 114769313 ∧
    iter k 203951890 ≠ iter k 1835567009 ∧
    iter k 1631547154 ≠ iter k 14683924385 ∧
    iter k 6530035474 ≠ iter k 58770319265 ∧
    iter k 13053488914 ≠ iter k 117481400225 ∧
    iter k 26109832978 ≠ iter k 234988496801 ∧
    iter k 208955272978 ≠ iter k 1880597456801 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1383
