set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2709.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2709, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2709 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2709.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2709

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










/-- Cell 0 at j = 2709: u = 0 + 2709*2 = 5418, B = 3120850, arrivals 104/63. -/
theorem cell0_arrivals :
    iter 104 3120850 = 1 ∧ iter 63 28087649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3120850 ↔ P 28087649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3120850 ≠ iter k 28087649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2709: u = 1 + 2709*4 = 10837, B = 6242194, arrivals 105/194. -/
theorem cell1_arrivals :
    iter 105 6242194 = 1 ∧ iter 194 56179745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6242194 ↔ P 56179745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6242194 ≠ iter k 56179745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2709: u = 7 + 2709*8 = 21679, B = 12487186, arrivals 157/195. -/
theorem cell2_arrivals :
    iter 157 12487186 = 1 ∧ iter 195 112384673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12487186 ↔ P 112384673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 194, value 2. -/
theorem cell2_meet : iter 194 12487186 = iter 194 112384673 := by
  decide +kernel
/-- Cell 3 at j = 2709: u = 11 + 2709*16 = 43355, B = 24972562, arrivals 112/107. -/
theorem cell3_arrivals :
    iter 112 24972562 = 1 ∧ iter 107 224753057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24972562 ↔ P 224753057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24972562 ≠ iter k 224753057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2709: u = 19 + 2709*32 = 86707, B = 49943314, arrivals 124/235. -/
theorem cell4_arrivals :
    iter 124 49943314 = 1 ∧ iter 235 449489825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49943314 ↔ P 449489825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49943314 ≠ iter k 449489825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2709: u = 3 + 2709*64 = 173379, B = 99866386, arrivals 160/98. -/
theorem cell5_arrivals :
    iter 160 99866386 = 1 ∧ iter 98 898797473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99866386 ↔ P 898797473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 99866386 = iter 159 898797473 := by
  decide +kernel
/-- Cell 6 at j = 2709: u = 99 + 2709*128 = 346851, B = 199786258, arrivals 199/134. -/
theorem cell6_arrivals :
    iter 199 199786258 = 1 ∧ iter 134 1798076321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199786258 ↔ P 1798076321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 199786258 ≠ iter k 1798076321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2709: u = 35 + 2709*256 = 693539, B = 399478546, arrivals 227/108. -/
theorem cell7_arrivals :
    iter 227 399478546 = 1 ∧ iter 108 3595306913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399478546 ↔ P 3595306913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 399478546 ≠ iter k 3595306913 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2709: u = 419 + 2709*512 = 1387427, B = 799158034, arrivals 201/201. -/
theorem cell8_arrivals :
    iter 201 799158034 = 1 ∧ iter 201 7192422305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799158034 ↔ P 7192422305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 33752549. -/
theorem cell8_meet : iter 22 799158034 = iter 22 7192422305 := by
  decide +kernel
/-- Cell 9 at j = 2709: u = 675 + 2709*1024 = 2774691, B = 1598222098, arrivals 129/113. -/
theorem cell9_arrivals :
    iter 129 1598222098 = 1 ∧ iter 113 14383998881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1598222098 ↔ P 14383998881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 128, value 2. -/
theorem cell9_meet : iter 128 1598222098 = iter 128 14383998881 := by
  decide +kernel
/-- Cell 10 at j = 2709: u = 163 + 2709*2048 = 5548195, B = 3195760402, arrivals 165/230. -/
theorem cell10_arrivals :
    iter 165 3195760402 = 1 ∧ iter 230 28761843617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3195760402 ↔ P 28761843617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3195760402 ≠ iter k 28761843617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2709: u = 1187 + 2709*4096 = 11097251, B = 6392016658, arrivals 242/204. -/
theorem cell11_arrivals :
    iter 242 6392016658 = 1 ∧ iter 204 57528149921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6392016658 ↔ P 57528149921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 241, value 2. -/
theorem cell11_meet : iter 241 6392016658 = iter 241 57528149921 := by
  decide +kernel
/-- Cell 12 at j = 2709: u = 7331 + 2709*8192 = 22199459, B = 12786888466, arrivals 167/232. -/
theorem cell12_arrivals :
    iter 167 12786888466 = 1 ∧ iter 232 115081996193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12786888466 ↔ P 115081996193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12786888466 ≠ iter k 115081996193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2709: u = 3235 + 2709*16384 = 44387491, B = 25567194898, arrivals 206/103. -/
theorem cell13_arrivals :
    iter 206 25567194898 = 1 ∧ iter 103 230104754081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25567194898 ↔ P 230104754081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25567194898 ≠ iter k 230104754081 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2709: u = 11427 + 2709*32768 = 88779939, B = 51137244946, arrivals 104/104. -/
theorem cell14_arrivals :
    iter 104 51137244946 = 1 ∧ iter 104 460235204513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51137244946 ↔ P 460235204513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 1459503380. -/
theorem cell14_meet : iter 40 51137244946 = iter 40 460235204513 := by
  decide +kernel
/-- Cell 16 at j = 2709: u = 27811 + 2709*131072 = 355101859, B = 204538670866, arrivals 209/152. -/
theorem cell16_arrivals :
    iter 209 204538670866 = 1 ∧ iter 152 1840848037793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204538670866 ↔ P 1840848037793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 204538670866 ≠ iter k 1840848037793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2709: u = 224419 + 2709*262144 = 710372515, B = 409174568722, arrivals 137/248. -/
theorem cell17_arrivals :
    iter 137 409174568722 = 1 ∧ iter 248 3682571118497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409174568722 ↔ P 3682571118497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 409174568722 ≠ iter k 3682571118497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2709: u = 93347 + 2709*524288 = 1420389539, B = 818144374546, arrivals 138/176. -/
theorem cell18_arrivals :
    iter 138 818144374546 = 1 ∧ iter 176 7363299370913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818144374546 ↔ P 7363299370913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 818144374546 = iter 175 7363299370913 := by
  decide +kernel
/-- Cell 28 at j = 2709: u = 409824419 + 2709*452984832 = 1227545734307, B = 707066342960914, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 707066342960914 = 1 ∧ iter 216 6363597086648225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707066342960914 ↔ P 6363597086648225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 99, value 1098566. -/
theorem cell28_meet : iter 99 707066342960914 = iter 99 6363597086648225 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2709: [0, 1, 3, 4, 6, 7, 10, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3120850 ≠ iter k 28087649 ∧
    iter k 6242194 ≠ iter k 56179745 ∧
    iter k 24972562 ≠ iter k 224753057 ∧
    iter k 49943314 ≠ iter k 449489825 ∧
    iter k 199786258 ≠ iter k 1798076321 ∧
    iter k 399478546 ≠ iter k 3595306913 ∧
    iter k 3195760402 ≠ iter k 28761843617 ∧
    iter k 12786888466 ≠ iter k 115081996193 ∧
    iter k 25567194898 ≠ iter k 230104754081 ∧
    iter k 204538670866 ≠ iter k 1840848037793 ∧
    iter k 409174568722 ≠ iter k 3682571118497 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2709
