set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3164.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3164, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3164 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3164.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3164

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










/-- Cell 0 at j = 3164: u = 0 + 3164*2 = 6328, B = 3645010, arrivals 60/125. -/
theorem cell0_arrivals :
    iter 60 3645010 = 1 ∧ iter 125 32805089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3645010 ↔ P 32805089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3645010 ≠ iter k 32805089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3164: u = 1 + 3164*4 = 12657, B = 7290514, arrivals 61/88. -/
theorem cell1_arrivals :
    iter 61 7290514 = 1 ∧ iter 88 65614625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7290514 ↔ P 65614625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7290514 ≠ iter k 65614625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3164: u = 7 + 3164*8 = 25319, B = 14583826, arrivals 146/219. -/
theorem cell2_arrivals :
    iter 146 14583826 = 1 ∧ iter 219 131254433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14583826 ↔ P 131254433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14583826 ≠ iter k 131254433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3164: u = 11 + 3164*16 = 50635, B = 29165842, arrivals 220/155. -/
theorem cell3_arrivals :
    iter 220 29165842 = 1 ∧ iter 155 262492577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29165842 ↔ P 262492577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29165842 ≠ iter k 262492577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3164: u = 19 + 3164*32 = 101267, B = 58329874, arrivals 137/132. -/
theorem cell4_arrivals :
    iter 137 58329874 = 1 ∧ iter 132 524968865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58329874 ↔ P 524968865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58329874 ≠ iter k 524968865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3164: u = 3 + 3164*64 = 202499, B = 116639506, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 116639506 = 1 ∧ iter 176 1049755553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116639506 ↔ P 1049755553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 58, value 249959. -/
theorem cell5_meet : iter 58 116639506 = iter 58 1049755553 := by
  decide +kernel
/-- Cell 6 at j = 3164: u = 99 + 3164*128 = 405091, B = 233332498, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 233332498 = 1 ∧ iter 158 2099992481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233332498 ↔ P 2099992481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 369974. -/
theorem cell6_meet : iter 41 233332498 = iter 41 2099992481 := by
  decide +kernel
/-- Cell 7 at j = 3164: u = 35 + 3164*256 = 810019, B = 466571026, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 466571026 = 1 ∧ iter 83 4199139233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466571026 ↔ P 4199139233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46709786. -/
theorem cell7_meet : iter 16 466571026 = iter 16 4199139233 := by
  decide +kernel
/-- Cell 8 at j = 3164: u = 419 + 3164*512 = 1620387, B = 933342994, arrivals 152/136. -/
theorem cell8_arrivals :
    iter 152 933342994 = 1 ∧ iter 136 8400086945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933342994 ↔ P 8400086945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 933342994 = iter 151 8400086945 := by
  decide +kernel
/-- Cell 9 at j = 3164: u = 675 + 3164*1024 = 3240611, B = 1866592018, arrivals 96/161. -/
theorem cell9_arrivals :
    iter 96 1866592018 = 1 ∧ iter 161 16799328161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1866592018 ↔ P 16799328161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1866592018 ≠ iter k 16799328161 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3164: u = 163 + 3164*2048 = 6480035, B = 3732500242, arrivals 154/154. -/
theorem cell10_arrivals :
    iter 154 3732500242 = 1 ∧ iter 154 33592502177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3732500242 ↔ P 33592502177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 94, value 15032. -/
theorem cell10_meet : iter 94 3732500242 = iter 94 33592502177 := by
  decide +kernel
/-- Cell 11 at j = 3164: u = 1187 + 3164*4096 = 12960931, B = 7465496338, arrivals 98/136. -/
theorem cell11_arrivals :
    iter 98 7465496338 = 1 ∧ iter 136 67189467041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7465496338 ↔ P 67189467041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 135, value 2. -/
theorem cell11_meet : iter 135 7465496338 = iter 135 67189467041 := by
  decide +kernel
/-- Cell 12 at j = 3164: u = 7331 + 3164*8192 = 25926819, B = 14933847826, arrivals 88/256. -/
theorem cell12_arrivals :
    iter 88 14933847826 = 1 ∧ iter 256 134404630433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14933847826 ↔ P 134404630433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 255, value 2. -/
theorem cell12_meet : iter 255 14933847826 = iter 255 134404630433 := by
  decide +kernel
/-- Cell 13 at j = 3164: u = 3235 + 3164*16384 = 51842211, B = 29861113618, arrivals 230/257. -/
theorem cell13_arrivals :
    iter 230 29861113618 = 1 ∧ iter 257 268750022561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29861113618 ↔ P 268750022561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29861113618 ≠ iter k 268750022561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3164: u = 11427 + 3164*32768 = 103689379, B = 59725082386, arrivals 231/231. -/
theorem cell14_arrivals :
    iter 231 59725082386 = 1 ∧ iter 231 537525741473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59725082386 ↔ P 537525741473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 135, value 10298. -/
theorem cell14_meet : iter 135 59725082386 = iter 135 537525741473 := by
  decide +kernel
/-- Cell 16 at j = 3164: u = 27811 + 3164*131072 = 414739619, B = 238890020626, arrivals 233/233. -/
theorem cell16_arrivals :
    iter 233 238890020626 = 1 ∧ iter 233 2150010185633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238890020626 ↔ P 2150010185633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 47. -/
theorem cell16_meet : iter 167 238890020626 = iter 167 2150010185633 := by
  decide +kernel
/-- Cell 17 at j = 3164: u = 224419 + 3164*262144 = 829648035, B = 477877268242, arrivals 161/177. -/
theorem cell17_arrivals :
    iter 161 477877268242 = 1 ∧ iter 177 4300895414177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477877268242 ↔ P 4300895414177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 477877268242 = iter 176 4300895414177 := by
  decide +kernel
/-- Cell 18 at j = 3164: u = 93347 + 3164*524288 = 1658940579, B = 955549773586, arrivals 189/181. -/
theorem cell18_arrivals :
    iter 189 955549773586 = 1 ∧ iter 181 8599947962273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955549773586 ↔ P 8599947962273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 955549773586 = iter 188 8599947962273 := by
  decide +kernel
/-- Cell 28 at j = 3164: u = 409824419 + 3164*452984832 = 1433653832867, B = 825784607731474, arrivals 259/240. -/
theorem cell28_arrivals :
    iter 259 825784607731474 = 1 ∧ iter 240 7432061469583265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825784607731474 ↔ P 7432061469583265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 825784607731474 ≠ iter k 7432061469583265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3164: [0, 1, 2, 3, 4, 9, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3645010 ≠ iter k 32805089 ∧
    iter k 7290514 ≠ iter k 65614625 ∧
    iter k 14583826 ≠ iter k 131254433 ∧
    iter k 29165842 ≠ iter k 262492577 ∧
    iter k 58329874 ≠ iter k 524968865 ∧
    iter k 1866592018 ≠ iter k 16799328161 ∧
    iter k 29861113618 ≠ iter k 268750022561 ∧
    iter k 825784607731474 ≠ iter k 7432061469583265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3164
