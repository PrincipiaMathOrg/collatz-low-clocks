set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1295.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1295, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1295 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1295.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1295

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










/-- Cell 0 at j = 1295: u = 0 + 1295*2 = 2590, B = 1491922, arrivals 92/81. -/
theorem cell0_arrivals :
    iter 92 1491922 = 1 ∧ iter 81 13427297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1491922 ↔ P 13427297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1491922 ≠ iter k 13427297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1295: u = 1 + 1295*4 = 5181, B = 2984338, arrivals 120/109. -/
theorem cell1_arrivals :
    iter 120 2984338 = 1 ∧ iter 109 26859041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2984338 ↔ P 26859041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2984338 ≠ iter k 26859041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1295: u = 7 + 1295*8 = 10367, B = 5971474, arrivals 121/186. -/
theorem cell2_arrivals :
    iter 121 5971474 = 1 ∧ iter 186 53743265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5971474 ↔ P 53743265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5971474 ≠ iter k 53743265 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1295: u = 11 + 1295*16 = 20731, B = 11941138, arrivals 111/149. -/
theorem cell3_arrivals :
    iter 111 11941138 = 1 ∧ iter 149 107470241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11941138 ↔ P 107470241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 11941138 = iter 148 107470241 := by
  decide +kernel
/-- Cell 4 at j = 1295: u = 19 + 1295*32 = 41459, B = 23880466, arrivals 253/169. -/
theorem cell4_arrivals :
    iter 253 23880466 = 1 ∧ iter 169 214924193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23880466 ↔ P 214924193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 252, value 2. -/
theorem cell4_meet : iter 252 23880466 = iter 252 214924193 := by
  decide +kernel
/-- Cell 5 at j = 1295: u = 3 + 1295*64 = 82883, B = 47740690, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 47740690 = 1 ∧ iter 86 429666209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47740690 ↔ P 429666209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 56774. -/
theorem cell5_meet : iter 43 47740690 = iter 43 429666209 := by
  decide +kernel
/-- Cell 6 at j = 1295: u = 99 + 1295*128 = 165859, B = 95534866, arrivals 114/98. -/
theorem cell6_arrivals :
    iter 114 95534866 = 1 ∧ iter 98 859813793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95534866 ↔ P 859813793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 95534866 = iter 113 859813793 := by
  decide +kernel
/-- Cell 7 at j = 1295: u = 35 + 1295*256 = 331555, B = 190975762, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 190975762 = 1 ∧ iter 126 1718781857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190975762 ↔ P 1718781857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 43018067. -/
theorem cell7_meet : iter 18 190975762 = iter 18 1718781857 := by
  decide +kernel
/-- Cell 8 at j = 1295: u = 419 + 1295*512 = 663459, B = 382152466, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 382152466 = 1 ∧ iter 100 3439372193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382152466 ↔ P 3439372193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 10213760. -/
theorem cell8_meet : iter 29 382152466 = iter 29 3439372193 := by
  decide +kernel
/-- Cell 9 at j = 1295: u = 675 + 1295*1024 = 1326755, B = 764210962, arrivals 147/169. -/
theorem cell9_arrivals :
    iter 147 764210962 = 1 ∧ iter 169 6877898657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764210962 ↔ P 6877898657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 764210962 = iter 168 6877898657 := by
  decide +kernel
/-- Cell 10 at j = 1295: u = 163 + 1295*2048 = 2652323, B = 1527738130, arrivals 91/232. -/
theorem cell10_arrivals :
    iter 91 1527738130 = 1 ∧ iter 232 13749643169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1527738130 ↔ P 13749643169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1527738130 ≠ iter k 13749643169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1295: u = 1187 + 1295*4096 = 5305507, B = 3055972114, arrivals 176/111. -/
theorem cell11_arrivals :
    iter 176 3055972114 = 1 ∧ iter 111 27503749025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3055972114 ↔ P 27503749025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3055972114 ≠ iter k 27503749025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1295: u = 7331 + 1295*8192 = 10615971, B = 6114799378, arrivals 177/272. -/
theorem cell12_arrivals :
    iter 177 6114799378 = 1 ∧ iter 272 55033194401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6114799378 ↔ P 55033194401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6114799378 ≠ iter k 55033194401 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1295: u = 3235 + 1295*16384 = 21220515, B = 12223016722, arrivals 178/189. -/
theorem cell13_arrivals :
    iter 178 12223016722 = 1 ∧ iter 189 110007150497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12223016722 ↔ P 110007150497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12223016722 ≠ iter k 110007150497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1295: u = 11427 + 1295*32768 = 42445987, B = 24448888594, arrivals 152/236. -/
theorem cell14_arrivals :
    iter 152 24448888594 = 1 ∧ iter 236 220039997345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24448888594 ↔ P 220039997345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 24448888594 = iter 235 220039997345 := by
  decide +kernel
/-- Cell 16 at j = 1295: u = 27811 + 1295*131072 = 169766051, B = 97785245458, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 97785245458 = 1 ∧ iter 200 880067209121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97785245458 ↔ P 880067209121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 89, value 51860. -/
theorem cell16_meet : iter 89 97785245458 = iter 89 880067209121 := by
  decide +kernel
/-- Cell 17 at j = 1295: u = 224419 + 1295*262144 = 339700899, B = 195667717906, arrivals 163/155. -/
theorem cell17_arrivals :
    iter 163 195667717906 = 1 ∧ iter 155 1761009461153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195667717906 ↔ P 1761009461153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 195667717906 = iter 162 1761009461153 := by
  decide +kernel
/-- Cell 18 at j = 1295: u = 93347 + 1295*524288 = 679046307, B = 391130672914, arrivals 156/183. -/
theorem cell18_arrivals :
    iter 156 391130672914 = 1 ∧ iter 183 3520176056225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391130672914 ↔ P 3520176056225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 391130672914 ≠ iter k 3520176056225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1295: u = 409824419 + 1295*452984832 = 587025181859, B = 338126504750866, arrivals 272/291. -/
theorem cell28_arrivals :
    iter 272 338126504750866 = 1 ∧ iter 291 3043138542757793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338126504750866 ↔ P 3043138542757793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 338126504750866 ≠ iter k 3043138542757793 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1295: [0, 1, 2, 10, 11, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1491922 ≠ iter k 13427297 ∧
    iter k 2984338 ≠ iter k 26859041 ∧
    iter k 5971474 ≠ iter k 53743265 ∧
    iter k 1527738130 ≠ iter k 13749643169 ∧
    iter k 3055972114 ≠ iter k 27503749025 ∧
    iter k 6114799378 ≠ iter k 55033194401 ∧
    iter k 12223016722 ≠ iter k 110007150497 ∧
    iter k 391130672914 ≠ iter k 3520176056225 ∧
    iter k 338126504750866 ≠ iter k 3043138542757793 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1295
