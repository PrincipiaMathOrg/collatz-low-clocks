set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3483.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3483, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3483 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3483.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3483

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










/-- Cell 0 at j = 3483: u = 0 + 3483*2 = 6966, B = 4012498, arrivals 95/79. -/
theorem cell0_arrivals :
    iter 95 4012498 = 1 ∧ iter 79 36112481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4012498 ↔ P 36112481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 2. -/
theorem cell0_meet : iter 94 4012498 = iter 94 36112481 := by
  decide +kernel
/-- Cell 1 at j = 3483: u = 1 + 3483*4 = 13933, B = 8025490, arrivals 66/180. -/
theorem cell1_arrivals :
    iter 66 8025490 = 1 ∧ iter 180 72229409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8025490 ↔ P 72229409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 8025490 = iter 179 72229409 := by
  decide +kernel
/-- Cell 2 at j = 3483: u = 7 + 3483*8 = 27871, B = 16053778, arrivals 97/189. -/
theorem cell2_arrivals :
    iter 97 16053778 = 1 ∧ iter 189 144484001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16053778 ↔ P 144484001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 16053778 = iter 188 144484001 := by
  decide +kernel
/-- Cell 3 at j = 3483: u = 11 + 3483*16 = 55739, B = 32105746, arrivals 209/209. -/
theorem cell3_arrivals :
    iter 209 32105746 = 1 ∧ iter 209 288951713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32105746 ↔ P 288951713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 2319455. -/
theorem cell3_meet : iter 45 32105746 = iter 45 288951713 := by
  decide +kernel
/-- Cell 4 at j = 3483: u = 19 + 3483*32 = 111475, B = 64209682, arrivals 99/153. -/
theorem cell4_arrivals :
    iter 99 64209682 = 1 ∧ iter 153 577887137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64209682 ↔ P 577887137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 64209682 = iter 152 577887137 := by
  decide +kernel
/-- Cell 5 at j = 3483: u = 3 + 3483*64 = 222915, B = 128399122, arrivals 100/108. -/
theorem cell5_arrivals :
    iter 100 128399122 = 1 ∧ iter 108 1155592097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128399122 ↔ P 1155592097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 128399122 = iter 107 1155592097 := by
  decide +kernel
/-- Cell 6 at j = 3483: u = 99 + 3483*128 = 445923, B = 256851730, arrivals 239/117. -/
theorem cell6_arrivals :
    iter 239 256851730 = 1 ∧ iter 117 2311665569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256851730 ↔ P 2311665569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 238, value 2. -/
theorem cell6_meet : iter 238 256851730 = iter 238 2311665569 := by
  decide +kernel
/-- Cell 7 at j = 3483: u = 35 + 3483*256 = 891683, B = 513609490, arrivals 240/240. -/
theorem cell7_arrivals :
    iter 240 513609490 = 1 ∧ iter 240 4622485409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513609490 ↔ P 4622485409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 1317811295. -/
theorem cell7_meet : iter 24 513609490 = iter 24 4622485409 := by
  decide +kernel
/-- Cell 8 at j = 3483: u = 419 + 3483*512 = 1783715, B = 1027419922, arrivals 119/157. -/
theorem cell8_arrivals :
    iter 119 1027419922 = 1 ∧ iter 157 9246779297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027419922 ↔ P 9246779297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1027419922 = iter 156 9246779297 := by
  decide +kernel
/-- Cell 9 at j = 3483: u = 675 + 3483*1024 = 3567267, B = 2054745874, arrivals 112/215. -/
theorem cell9_arrivals :
    iter 112 2054745874 = 1 ∧ iter 215 18492712865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2054745874 ↔ P 18492712865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2054745874 ≠ iter k 18492712865 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3483: u = 163 + 3483*2048 = 7133347, B = 4108807954, arrivals 197/105. -/
theorem cell10_arrivals :
    iter 197 4108807954 = 1 ∧ iter 105 36979271585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4108807954 ↔ P 36979271585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4108807954 = iter 196 36979271585 := by
  decide +kernel
/-- Cell 11 at j = 3483: u = 1187 + 3483*4096 = 14267555, B = 8218111762, arrivals 160/190. -/
theorem cell11_arrivals :
    iter 160 8218111762 = 1 ∧ iter 190 73963005857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8218111762 ↔ P 73963005857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 8218111762 = iter 189 73963005857 := by
  decide +kernel
/-- Cell 12 at j = 3483: u = 7331 + 3483*8192 = 28540067, B = 16439078674, arrivals 199/199. -/
theorem cell12_arrivals :
    iter 199 16439078674 = 1 ∧ iter 199 147951708065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16439078674 ↔ P 147951708065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 53, value 13917512. -/
theorem cell12_meet : iter 53 16439078674 = iter 53 147951708065 := by
  decide +kernel
/-- Cell 13 at j = 3483: u = 3235 + 3483*16384 = 57068707, B = 32871575314, arrivals 219/162. -/
theorem cell13_arrivals :
    iter 219 32871575314 = 1 ∧ iter 162 295844177825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32871575314 ↔ P 295844177825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32871575314 ≠ iter k 295844177825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3483: u = 11427 + 3483*32768 = 114142371, B = 65746005778, arrivals 109/193. -/
theorem cell14_arrivals :
    iter 109 65746005778 = 1 ∧ iter 193 591714052001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65746005778 ↔ P 591714052001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 65746005778 = iter 192 591714052001 := by
  decide +kernel
/-- Cell 16 at j = 3483: u = 27811 + 3483*131072 = 456551587, B = 262973714194, arrivals 222/222. -/
theorem cell16_arrivals :
    iter 222 262973714194 = 1 ∧ iter 222 2366763427745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262973714194 ↔ P 2366763427745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 520627997. -/
theorem cell16_meet : iter 28 262973714194 = iter 28 2366763427745 := by
  decide +kernel
/-- Cell 17 at j = 3483: u = 224419 + 3483*262144 = 913271971, B = 526044655378, arrivals 196/166. -/
theorem cell17_arrivals :
    iter 196 526044655378 = 1 ∧ iter 166 4734401898401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526044655378 ↔ P 4734401898401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 526044655378 = iter 195 4734401898401 := by
  decide +kernel
/-- Cell 18 at j = 3483: u = 93347 + 3483*524288 = 1826188451, B = 1051884547858, arrivals 113/270. -/
theorem cell18_arrivals :
    iter 113 1051884547858 = 1 ∧ iter 270 9466960930721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051884547858 ↔ P 9466960930721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1051884547858 ≠ iter k 9466960930721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3483: u = 409824419 + 3483*452984832 = 1578155994275, B = 909017852702482, arrivals 172/218. -/
theorem cell28_arrivals :
    iter 172 909017852702482 = 1 ∧ iter 218 8181160674322337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909017852702482 ↔ P 8181160674322337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 909017852702482 = iter 217 8181160674322337 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3483: [9, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2054745874 ≠ iter k 18492712865 ∧
    iter k 32871575314 ≠ iter k 295844177825 ∧
    iter k 1051884547858 ≠ iter k 9466960930721 :=
  ⟨cell9_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3483
