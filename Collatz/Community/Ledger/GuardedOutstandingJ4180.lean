set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4180.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4180, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4180 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4180.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4180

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










/-- Cell 0 at j = 4180: u = 0 + 4180*2 = 8360, B = 4815442, arrivals 192/165. -/
theorem cell0_arrivals :
    iter 192 4815442 = 1 ∧ iter 165 43338977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4815442 ↔ P 43338977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4815442 ≠ iter k 43338977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4180: u = 1 + 4180*4 = 16721, B = 9631378, arrivals 71/98. -/
theorem cell1_arrivals :
    iter 71 9631378 = 1 ∧ iter 98 86682401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9631378 ↔ P 86682401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9631378 ≠ iter k 86682401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4180: u = 7 + 4180*8 = 33447, B = 19265554, arrivals 137/164. -/
theorem cell2_arrivals :
    iter 137 19265554 = 1 ∧ iter 164 173389985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19265554 ↔ P 173389985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19265554 ≠ iter k 173389985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4180: u = 11 + 4180*16 = 66891, B = 38529298, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 38529298 = 1 ∧ iter 138 346763681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38529298 ↔ P 346763681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 6178619. -/
theorem cell3_meet : iter 28 38529298 = iter 28 346763681 := by
  decide +kernel
/-- Cell 4 at j = 4180: u = 19 + 4180*32 = 133779, B = 77056786, arrivals 101/158. -/
theorem cell4_arrivals :
    iter 101 77056786 = 1 ∧ iter 158 693511073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77056786 ↔ P 693511073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77056786 ≠ iter k 693511073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4180: u = 3 + 4180*64 = 267523, B = 154093330, arrivals 186/186. -/
theorem cell5_arrivals :
    iter 186 154093330 = 1 ∧ iter 186 1386839969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154093330 ↔ P 1386839969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2045. -/
theorem cell5_meet : iter 143 154093330 = iter 143 1386839969 := by
  decide +kernel
/-- Cell 6 at j = 4180: u = 99 + 4180*128 = 535139, B = 308240146, arrivals 103/198. -/
theorem cell6_arrivals :
    iter 103 308240146 = 1 ∧ iter 198 2774161313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308240146 ↔ P 2774161313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 308240146 ≠ iter k 2774161313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4180: u = 35 + 4180*256 = 1070115, B = 616386322, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 616386322 = 1 ∧ iter 104 5547476897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616386322 ↔ P 5547476897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61708232. -/
theorem cell7_meet : iter 16 616386322 = iter 16 5547476897 := by
  decide +kernel
/-- Cell 8 at j = 4180: u = 419 + 4180*512 = 2140579, B = 1232973586, arrivals 246/162. -/
theorem cell8_arrivals :
    iter 246 1232973586 = 1 ∧ iter 162 11096762273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232973586 ↔ P 11096762273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 245, value 2. -/
theorem cell8_meet : iter 245 1232973586 = iter 245 11096762273 := by
  decide +kernel
/-- Cell 9 at j = 4180: u = 675 + 4180*1024 = 4280995, B = 2465853202, arrivals 125/247. -/
theorem cell9_arrivals :
    iter 125 2465853202 = 1 ∧ iter 247 22192678817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2465853202 ↔ P 22192678817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 246, value 2. -/
theorem cell9_meet : iter 246 2465853202 = iter 246 22192678817 := by
  decide +kernel
/-- Cell 10 at j = 4180: u = 163 + 4180*2048 = 8560803, B = 4931022610, arrivals 202/202. -/
theorem cell10_arrivals :
    iter 202 4931022610 = 1 ∧ iter 202 44379203489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4931022610 ↔ P 44379203489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 47072. -/
theorem cell10_meet : iter 88 4931022610 = iter 88 44379203489 := by
  decide +kernel
/-- Cell 11 at j = 4180: u = 1187 + 4180*4096 = 17122467, B = 9862541074, arrivals 165/165. -/
theorem cell11_arrivals :
    iter 165 9862541074 = 1 ∧ iter 165 88762869665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9862541074 ↔ P 88762869665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 13900538. -/
theorem cell11_meet : iter 38 9862541074 = iter 38 88762869665 := by
  decide +kernel
/-- Cell 12 at j = 4180: u = 7331 + 4180*8192 = 34249891, B = 19727937298, arrivals 250/193. -/
theorem cell12_arrivals :
    iter 250 19727937298 = 1 ∧ iter 193 177551435681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19727937298 ↔ P 177551435681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19727937298 ≠ iter k 177551435681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4180: u = 3235 + 4180*16384 = 68488355, B = 39449292562, arrivals 194/129. -/
theorem cell13_arrivals :
    iter 194 39449292562 = 1 ∧ iter 129 355043633057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39449292562 ↔ P 355043633057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39449292562 ≠ iter k 355043633057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4180: u = 11427 + 4180*32768 = 136981667, B = 78901440274, arrivals 176/149. -/
theorem cell14_arrivals :
    iter 176 78901440274 = 1 ∧ iter 149 710112962465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78901440274 ↔ P 710112962465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78901440274 ≠ iter k 710112962465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4180: u = 27811 + 4180*131072 = 547908771, B = 315595452178, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 315595452178 = 1 ∧ iter 151 2840359069601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315595452178 ↔ P 2840359069601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 105555242. -/
theorem cell16_meet : iter 48 315595452178 = iter 48 2840359069601 := by
  decide +kernel
/-- Cell 17 at j = 4180: u = 224419 + 4180*262144 = 1095986339, B = 631288131346, arrivals 152/198. -/
theorem cell17_arrivals :
    iter 152 631288131346 = 1 ∧ iter 198 5681593182113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631288131346 ↔ P 5681593182113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 631288131346 = iter 197 5681593182113 := by
  decide +kernel
/-- Cell 18 at j = 4180: u = 93347 + 4180*524288 = 2191617187, B = 1262371499794, arrivals 237/172. -/
theorem cell18_arrivals :
    iter 237 1262371499794 = 1 ∧ iter 172 11361343498145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262371499794 ↔ P 11361343498145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1262371499794 ≠ iter k 11361343498145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4180: u = 409824419 + 4180*452984832 = 1893886422179, B = 1090878579175186, arrivals 215/253. -/
theorem cell28_arrivals :
    iter 215 1090878579175186 = 1 ∧ iter 253 9817907212576673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090878579175186 ↔ P 9817907212576673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1090878579175186 = iter 252 9817907212576673 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4180: [0, 1, 2, 4, 6, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4815442 ≠ iter k 43338977 ∧
    iter k 9631378 ≠ iter k 86682401 ∧
    iter k 19265554 ≠ iter k 173389985 ∧
    iter k 77056786 ≠ iter k 693511073 ∧
    iter k 308240146 ≠ iter k 2774161313 ∧
    iter k 19727937298 ≠ iter k 177551435681 ∧
    iter k 39449292562 ≠ iter k 355043633057 ∧
    iter k 78901440274 ≠ iter k 710112962465 ∧
    iter k 1262371499794 ≠ iter k 11361343498145 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4180
