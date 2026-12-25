set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2306.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2306, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2306 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2306.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2306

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










/-- Cell 0 at j = 2306: u = 0 + 2306*2 = 4612, B = 2656594, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 2656594 = 1 ∧ iter 123 23909345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2656594 ↔ P 23909345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 504908. -/
theorem cell0_meet : iter 23 2656594 = iter 23 23909345 := by
  decide +kernel
/-- Cell 1 at j = 2306: u = 1 + 2306*4 = 9225, B = 5313682, arrivals 67/97. -/
theorem cell1_arrivals :
    iter 67 5313682 = 1 ∧ iter 97 47823137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5313682 ↔ P 47823137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 5313682 = iter 96 47823137 := by
  decide +kernel
/-- Cell 2 at j = 2306: u = 7 + 2306*8 = 18455, B = 10630162, arrivals 144/117. -/
theorem cell2_arrivals :
    iter 144 10630162 = 1 ∧ iter 117 95671457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10630162 ↔ P 95671457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10630162 ≠ iter k 95671457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2306: u = 11 + 2306*16 = 36907, B = 21258514, arrivals 172/172. -/
theorem cell3_arrivals :
    iter 172 21258514 = 1 ∧ iter 172 191326625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21258514 ↔ P 191326625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 11999. -/
theorem cell3_meet : iter 52 21258514 = iter 52 191326625 := by
  decide +kernel
/-- Cell 4 at j = 2306: u = 19 + 2306*32 = 73811, B = 42515218, arrivals 173/192. -/
theorem cell4_arrivals :
    iter 173 42515218 = 1 ∧ iter 192 382636961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42515218 ↔ P 382636961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42515218 ≠ iter k 382636961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2306: u = 3 + 2306*64 = 147587, B = 85010194, arrivals 193/174. -/
theorem cell5_arrivals :
    iter 193 85010194 = 1 ∧ iter 174 765091745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85010194 ↔ P 765091745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85010194 ≠ iter k 765091745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2306: u = 99 + 2306*128 = 295267, B = 170073874, arrivals 232/194. -/
theorem cell6_arrivals :
    iter 232 170073874 = 1 ∧ iter 194 1530664865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170073874 ↔ P 1530664865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 231, value 2. -/
theorem cell6_meet : iter 231 170073874 = iter 231 1530664865 := by
  decide +kernel
/-- Cell 7 at j = 2306: u = 35 + 2306*256 = 590371, B = 340053778, arrivals 195/176. -/
theorem cell7_arrivals :
    iter 195 340053778 = 1 ∧ iter 176 3060484001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340053778 ↔ P 3060484001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 340053778 ≠ iter k 3060484001 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2306: u = 419 + 2306*512 = 1181091, B = 680308498, arrivals 120/177. -/
theorem cell8_arrivals :
    iter 120 680308498 = 1 ∧ iter 177 6122776481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680308498 ↔ P 6122776481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 680308498 ≠ iter k 6122776481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2306: u = 675 + 2306*1024 = 2362019, B = 1360523026, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 1360523026 = 1 ∧ iter 178 12244707233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1360523026 ↔ P 12244707233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 82, value 3422. -/
theorem cell9_meet : iter 82 1360523026 = iter 82 12244707233 := by
  decide +kernel
/-- Cell 10 at j = 2306: u = 163 + 2306*2048 = 4722851, B = 2720362258, arrivals 133/152. -/
theorem cell10_arrivals :
    iter 133 2720362258 = 1 ∧ iter 152 24483260321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2720362258 ↔ P 24483260321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2720362258 ≠ iter k 24483260321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2306: u = 1187 + 2306*4096 = 9446563, B = 5441220370, arrivals 199/199. -/
theorem cell11_arrivals :
    iter 199 5441220370 = 1 ∧ iter 199 48970983329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5441220370 ↔ P 48970983329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 47. -/
theorem cell11_meet : iter 133 5441220370 = iter 133 48970983329 := by
  decide +kernel
/-- Cell 12 at j = 2306: u = 7331 + 2306*8192 = 18898083, B = 10885295890, arrivals 260/124. -/
theorem cell12_arrivals :
    iter 260 10885295890 = 1 ∧ iter 124 97967663009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10885295890 ↔ P 97967663009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 259, value 2. -/
theorem cell12_meet : iter 259 10885295890 = iter 259 97967663009 := by
  decide +kernel
/-- Cell 13 at j = 2306: u = 3235 + 2306*16384 = 37784739, B = 21764009746, arrivals 201/247. -/
theorem cell13_arrivals :
    iter 201 21764009746 = 1 ∧ iter 247 195876087713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21764009746 ↔ P 195876087713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 246, value 2. -/
theorem cell13_meet : iter 246 21764009746 = iter 246 195876087713 := by
  decide +kernel
/-- Cell 14 at j = 2306: u = 11427 + 2306*32768 = 75574435, B = 43530874642, arrivals 183/202. -/
theorem cell14_arrivals :
    iter 183 43530874642 = 1 ∧ iter 202 391777871777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43530874642 ↔ P 391777871777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43530874642 ≠ iter k 391777871777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2306: u = 27811 + 2306*131072 = 302279843, B = 174113189650, arrivals 101/101. -/
theorem cell16_arrivals :
    iter 101 174113189650 = 1 ∧ iter 101 1567018706849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174113189650 ↔ P 1567018706849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 258528314. -/
theorem cell16_meet : iter 30 174113189650 = iter 30 1567018706849 := by
  decide +kernel
/-- Cell 17 at j = 2306: u = 224419 + 2306*262144 = 604728483, B = 348323606290, arrivals 159/251. -/
theorem cell17_arrivals :
    iter 159 348323606290 = 1 ∧ iter 251 3134912456609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348323606290 ↔ P 3134912456609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 250, value 2. -/
theorem cell17_meet : iter 250 348323606290 = iter 250 3134912456609 := by
  decide +kernel
/-- Cell 18 at j = 2306: u = 93347 + 2306*524288 = 1209101475, B = 696442449682, arrivals 187/133. -/
theorem cell18_arrivals :
    iter 187 696442449682 = 1 ∧ iter 133 6267982047137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696442449682 ↔ P 6267982047137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 696442449682 = iter 186 6267982047137 := by
  decide +kernel
/-- Cell 28 at j = 2306: u = 409824419 + 2306*452984832 = 1044992847011, B = 601915879878418, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 601915879878418 = 1 ∧ iter 230 5417242918905761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601915879878418 ↔ P 5417242918905761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 132, value 3416483. -/
theorem cell28_meet : iter 132 601915879878418 = iter 132 5417242918905761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2306: [2, 4, 5, 7, 8, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10630162 ≠ iter k 95671457 ∧
    iter k 42515218 ≠ iter k 382636961 ∧
    iter k 85010194 ≠ iter k 765091745 ∧
    iter k 340053778 ≠ iter k 3060484001 ∧
    iter k 680308498 ≠ iter k 6122776481 ∧
    iter k 2720362258 ≠ iter k 24483260321 ∧
    iter k 43530874642 ≠ iter k 391777871777 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2306
