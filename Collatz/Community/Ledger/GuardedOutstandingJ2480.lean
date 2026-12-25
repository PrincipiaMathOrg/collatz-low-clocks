set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2480.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2480, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2480 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2480.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2480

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










/-- Cell 0 at j = 2480: u = 0 + 2480*2 = 4960, B = 2857042, arrivals 85/139. -/
theorem cell0_arrivals :
    iter 85 2857042 = 1 ∧ iter 139 25713377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2857042 ↔ P 25713377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 2857042 = iter 138 25713377 := by
  decide +kernel
/-- Cell 1 at j = 2480: u = 1 + 2480*4 = 9921, B = 5714578, arrivals 102/86. -/
theorem cell1_arrivals :
    iter 102 5714578 = 1 ∧ iter 86 51431201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5714578 ↔ P 51431201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 2. -/
theorem cell1_meet : iter 101 5714578 = iter 101 51431201 := by
  decide +kernel
/-- Cell 2 at j = 2480: u = 7 + 2480*8 = 19847, B = 11431954, arrivals 133/141. -/
theorem cell2_arrivals :
    iter 133 11431954 = 1 ∧ iter 141 102887585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11431954 ↔ P 102887585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 140, value 2. -/
theorem cell2_meet : iter 140 11431954 = iter 140 102887585 := by
  decide +kernel
/-- Cell 3 at j = 2480: u = 11 + 2480*16 = 39691, B = 22862098, arrivals 169/134. -/
theorem cell3_arrivals :
    iter 169 22862098 = 1 ∧ iter 134 205758881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22862098 ↔ P 205758881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22862098 ≠ iter k 205758881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2480: u = 19 + 2480*32 = 79379, B = 45722386, arrivals 105/97. -/
theorem cell4_arrivals :
    iter 105 45722386 = 1 ∧ iter 97 411501473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45722386 ↔ P 411501473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 104, value 2. -/
theorem cell4_meet : iter 104 45722386 = iter 104 411501473 := by
  decide +kernel
/-- Cell 5 at j = 2480: u = 3 + 2480*64 = 158723, B = 91424530, arrivals 90/201. -/
theorem cell5_arrivals :
    iter 90 91424530 = 1 ∧ iter 201 822820769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91424530 ↔ P 822820769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 91424530 ≠ iter k 822820769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2480: u = 99 + 2480*128 = 317539, B = 182902546, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 182902546 = 1 ∧ iter 99 1646122913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182902546 ↔ P 1646122913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 96671. -/
theorem cell6_meet : iter 41 182902546 = iter 41 1646122913 := by
  decide +kernel
/-- Cell 7 at j = 2480: u = 35 + 2480*256 = 634915, B = 365711122, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 365711122 = 1 ∧ iter 108 3291400097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365711122 ↔ P 3291400097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36612407. -/
theorem cell7_meet : iter 16 365711122 = iter 16 3291400097 := by
  decide +kernel
/-- Cell 8 at j = 2480: u = 419 + 2480*512 = 1270179, B = 731623186, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 731623186 = 1 ∧ iter 101 6584608673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731623186 ↔ P 6584608673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 54933698. -/
theorem cell8_meet : iter 18 731623186 = iter 18 6584608673 := by
  decide +kernel
/-- Cell 9 at j = 2480: u = 675 + 2480*1024 = 2540195, B = 1463152402, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1463152402 = 1 ∧ iter 140 13168371617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1463152402 ↔ P 13168371617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 72, value 5168. -/
theorem cell9_meet : iter 72 1463152402 = iter 72 13168371617 := by
  decide +kernel
/-- Cell 10 at j = 2480: u = 163 + 2480*2048 = 5079203, B = 2925621010, arrivals 79/149. -/
theorem cell10_arrivals :
    iter 79 2925621010 = 1 ∧ iter 149 26330589089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2925621010 ↔ P 26330589089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 2925621010 = iter 148 26330589089 := by
  decide +kernel
/-- Cell 11 at j = 2480: u = 1187 + 2480*4096 = 10159267, B = 5851737874, arrivals 96/164. -/
theorem cell11_arrivals :
    iter 96 5851737874 = 1 ∧ iter 164 52665640865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5851737874 ↔ P 52665640865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 5851737874 = iter 163 52665640865 := by
  decide +kernel
/-- Cell 12 at j = 2480: u = 7331 + 2480*8192 = 20323491, B = 11706330898, arrivals 181/197. -/
theorem cell12_arrivals :
    iter 181 11706330898 = 1 ∧ iter 197 105356978081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11706330898 ↔ P 105356978081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 11706330898 = iter 196 105356978081 := by
  decide +kernel
/-- Cell 13 at j = 2480: u = 3235 + 2480*16384 = 40635555, B = 23406079762, arrivals 190/201. -/
theorem cell13_arrivals :
    iter 190 23406079762 = 1 ∧ iter 201 210654717857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23406079762 ↔ P 210654717857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23406079762 ≠ iter k 210654717857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2480: u = 11427 + 2480*32768 = 81276067, B = 46815014674, arrivals 191/191. -/
theorem cell14_arrivals :
    iter 191 46815014674 = 1 ∧ iter 191 421335132065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46815014674 ↔ P 421335132065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 351905978. -/
theorem cell14_meet : iter 34 46815014674 = iter 34 421335132065 := by
  decide +kernel
/-- Cell 16 at j = 2480: u = 27811 + 2480*131072 = 325086371, B = 187249749778, arrivals 185/182. -/
theorem cell16_arrivals :
    iter 185 187249749778 = 1 ∧ iter 182 1685247748001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187249749778 ↔ P 1685247748001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 187249749778 ≠ iter k 1685247748001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2480: u = 224419 + 2480*262144 = 650341539, B = 374596726546, arrivals 194/194. -/
theorem cell17_arrivals :
    iter 194 374596726546 = 1 ∧ iter 194 3371370538913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374596726546 ↔ P 3371370538913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 41, value 65995868. -/
theorem cell17_meet : iter 41 374596726546 = iter 41 3371370538913 := by
  decide +kernel
/-- Cell 18 at j = 2480: u = 93347 + 2480*524288 = 1300327587, B = 748988690194, arrivals 195/206. -/
theorem cell18_arrivals :
    iter 195 748988690194 = 1 ∧ iter 206 6740898211745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748988690194 ↔ P 6740898211745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 748988690194 ≠ iter k 6740898211745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2480: u = 409824419 + 2480*452984832 = 1123812207779, B = 647315831680786, arrivals 387/173. -/
theorem cell28_arrivals :
    iter 387 647315831680786 = 1 ∧ iter 173 5825842485127073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647315831680786 ↔ P 5825842485127073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 386, value 2. -/
theorem cell28_meet : iter 386 647315831680786 = iter 386 5825842485127073 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2480: [3, 5, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22862098 ≠ iter k 205758881 ∧
    iter k 91424530 ≠ iter k 822820769 ∧
    iter k 23406079762 ≠ iter k 210654717857 ∧
    iter k 187249749778 ≠ iter k 1685247748001 ∧
    iter k 748988690194 ≠ iter k 6740898211745 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2480
