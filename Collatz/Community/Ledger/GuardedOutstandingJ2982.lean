set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2982.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2982, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2982 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2982.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2982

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










/-- Cell 0 at j = 2982: u = 0 + 2982*2 = 5964, B = 3435346, arrivals 125/125. -/
theorem cell0_arrivals :
    iter 125 3435346 = 1 ∧ iter 125 30918113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3435346 ↔ P 30918113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 1262. -/
theorem cell0_meet : iter 97 3435346 = iter 97 30918113 := by
  decide +kernel
/-- Cell 1 at j = 2982: u = 1 + 2982*4 = 11929, B = 6871186, arrivals 145/145. -/
theorem cell1_arrivals :
    iter 145 6871186 = 1 ∧ iter 145 61840673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6871186 ↔ P 61840673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 580412. -/
theorem cell1_meet : iter 21 6871186 = iter 21 61840673 := by
  decide +kernel
/-- Cell 2 at j = 2982: u = 7 + 2982*8 = 23863, B = 13745170, arrivals 146/108. -/
theorem cell2_arrivals :
    iter 146 13745170 = 1 ∧ iter 108 123706529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13745170 ↔ P 123706529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13745170 = iter 145 123706529 := by
  decide +kernel
/-- Cell 3 at j = 2982: u = 11 + 2982*16 = 47723, B = 27488530, arrivals 90/128. -/
theorem cell3_arrivals :
    iter 90 27488530 = 1 ∧ iter 128 247396769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27488530 ↔ P 247396769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 27488530 = iter 127 247396769 := by
  decide +kernel
/-- Cell 4 at j = 2982: u = 19 + 2982*32 = 95443, B = 54975250, arrivals 129/148. -/
theorem cell4_arrivals :
    iter 129 54975250 = 1 ∧ iter 148 494777249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54975250 ↔ P 494777249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54975250 ≠ iter k 494777249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2982: u = 3 + 2982*64 = 190851, B = 109930258, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 109930258 = 1 ∧ iter 130 989372321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109930258 ↔ P 989372321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 105771521. -/
theorem cell5_meet : iter 27 109930258 = iter 27 989372321 := by
  decide +kernel
/-- Cell 6 at j = 2982: u = 99 + 2982*128 = 381795, B = 219914002, arrivals 112/207. -/
theorem cell6_arrivals :
    iter 112 219914002 = 1 ∧ iter 207 1979226017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219914002 ↔ P 1979226017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 219914002 ≠ iter k 1979226017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2982: u = 35 + 2982*256 = 763427, B = 439734034, arrivals 94/132. -/
theorem cell7_arrivals :
    iter 94 439734034 = 1 ∧ iter 132 3957606305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439734034 ↔ P 3957606305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 439734034 = iter 131 3957606305 := by
  decide +kernel
/-- Cell 8 at j = 2982: u = 419 + 2982*512 = 1527203, B = 879669010, arrivals 133/171. -/
theorem cell8_arrivals :
    iter 133 879669010 = 1 ∧ iter 171 7917021089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879669010 ↔ P 7917021089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 879669010 = iter 170 7917021089 := by
  decide +kernel
/-- Cell 9 at j = 2982: u = 675 + 2982*1024 = 3054243, B = 1759244050, arrivals 88/164. -/
theorem cell9_arrivals :
    iter 88 1759244050 = 1 ∧ iter 164 15833196449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1759244050 ↔ P 15833196449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 1759244050 = iter 163 15833196449 := by
  decide +kernel
/-- Cell 10 at j = 2982: u = 163 + 2982*2048 = 6107299, B = 3517804306, arrivals 135/154. -/
theorem cell10_arrivals :
    iter 135 3517804306 = 1 ∧ iter 154 31660238753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3517804306 ↔ P 31660238753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3517804306 ≠ iter k 31660238753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2982: u = 1187 + 2982*4096 = 12215459, B = 7036104466, arrivals 220/220. -/
theorem cell11_arrivals :
    iter 220 7036104466 = 1 ∧ iter 220 63324940193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7036104466 ↔ P 63324940193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 78698. -/
theorem cell11_meet : iter 148 7036104466 = iter 148 63324940193 := by
  decide +kernel
/-- Cell 12 at j = 2982: u = 7331 + 2982*8192 = 24435875, B = 14075064082, arrivals 137/194. -/
theorem cell12_arrivals :
    iter 137 14075064082 = 1 ∧ iter 194 126675576737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14075064082 ↔ P 126675576737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14075064082 ≠ iter k 126675576737 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2982: u = 3235 + 2982*16384 = 48860323, B = 28143546130, arrivals 157/176. -/
theorem cell13_arrivals :
    iter 157 28143546130 = 1 ∧ iter 176 253291915169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28143546130 ↔ P 253291915169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28143546130 ≠ iter k 253291915169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2982: u = 11427 + 2982*32768 = 97725603, B = 56289947410, arrivals 139/158. -/
theorem cell14_arrivals :
    iter 139 56289947410 = 1 ∧ iter 158 506609526689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56289947410 ↔ P 506609526689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56289947410 ≠ iter k 506609526689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2982: u = 27811 + 2982*131072 = 390884515, B = 225149480722, arrivals 168/244. -/
theorem cell16_arrivals :
    iter 168 225149480722 = 1 ∧ iter 244 2026345326497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225149480722 ↔ P 2026345326497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 243, value 2. -/
theorem cell16_meet : iter 243 225149480722 = iter 243 2026345326497 := by
  decide +kernel
/-- Cell 17 at j = 2982: u = 224419 + 2982*262144 = 781937827, B = 450396188434, arrivals 104/199. -/
theorem cell17_arrivals :
    iter 104 450396188434 = 1 ∧ iter 199 4053565695905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450396188434 ↔ P 4053565695905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 450396188434 ≠ iter k 4053565695905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2982: u = 93347 + 2982*524288 = 1563520163, B = 900587613970, arrivals 143/143. -/
theorem cell18_arrivals :
    iter 143 900587613970 = 1 ∧ iter 143 8105288525729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900587613970 ↔ P 8105288525729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 121, value 533. -/
theorem cell18_meet : iter 121 900587613970 = iter 121 8105288525729 := by
  decide +kernel
/-- Cell 28 at j = 2982: u = 409824419 + 2982*452984832 = 1351210593443, B = 778297301823250, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 778297301823250 = 1 ∧ iter 224 7004675716409249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778297301823250 ↔ P 7004675716409249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 74, value 166976279408. -/
theorem cell28_meet : iter 74 778297301823250 = iter 74 7004675716409249 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2982: [4, 6, 10, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 54975250 ≠ iter k 494777249 ∧
    iter k 219914002 ≠ iter k 1979226017 ∧
    iter k 3517804306 ≠ iter k 31660238753 ∧
    iter k 14075064082 ≠ iter k 126675576737 ∧
    iter k 28143546130 ≠ iter k 253291915169 ∧
    iter k 56289947410 ≠ iter k 506609526689 ∧
    iter k 450396188434 ≠ iter k 4053565695905 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2982
