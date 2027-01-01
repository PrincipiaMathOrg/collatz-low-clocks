set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3270.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3270, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3270 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3270.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3270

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










/-- Cell 0 at j = 3270: u = 0 + 3270*2 = 6540, B = 3767122, arrivals 76/103. -/
theorem cell0_arrivals :
    iter 76 3767122 = 1 ∧ iter 103 33904097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3767122 ↔ P 33904097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3767122 ≠ iter k 33904097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3270: u = 1 + 3270*4 = 13081, B = 7534738, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 7534738 = 1 ∧ iter 107 67812641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7534738 ↔ P 67812641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 2038979. -/
theorem cell1_meet : iter 32 7534738 = iter 32 67812641 := by
  decide +kernel
/-- Cell 2 at j = 3270: u = 7 + 3270*8 = 26167, B = 15072274, arrivals 105/189. -/
theorem cell2_arrivals :
    iter 105 15072274 = 1 ∧ iter 189 135650465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15072274 ↔ P 135650465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 15072274 = iter 188 135650465 := by
  decide +kernel
/-- Cell 3 at j = 3270: u = 11 + 3270*16 = 52331, B = 30142738, arrivals 163/106. -/
theorem cell3_arrivals :
    iter 163 30142738 = 1 ∧ iter 106 271284641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30142738 ↔ P 271284641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30142738 ≠ iter k 271284641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3270: u = 19 + 3270*32 = 104659, B = 60283666, arrivals 80/129. -/
theorem cell4_arrivals :
    iter 80 60283666 = 1 ∧ iter 129 542552993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60283666 ↔ P 542552993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60283666 ≠ iter k 542552993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3270: u = 3 + 3270*64 = 209283, B = 120547090, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 120547090 = 1 ∧ iter 165 1084923809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120547090 ↔ P 1084923809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 8591609. -/
theorem cell5_meet : iter 26 120547090 = iter 26 1084923809 := by
  decide +kernel
/-- Cell 6 at j = 3270: u = 99 + 3270*128 = 418659, B = 241147666, arrivals 109/128. -/
theorem cell6_arrivals :
    iter 109 241147666 = 1 ∧ iter 128 2170328993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241147666 ↔ P 2170328993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 241147666 ≠ iter k 2170328993 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3270: u = 35 + 3270*256 = 837155, B = 482201362, arrivals 121/129. -/
theorem cell7_arrivals :
    iter 121 482201362 = 1 ∧ iter 129 4339812257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482201362 ↔ P 4339812257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 128, value 2. -/
theorem cell7_meet : iter 128 482201362 = iter 128 4339812257 := by
  decide +kernel
/-- Cell 8 at j = 3270: u = 419 + 3270*512 = 1674659, B = 964603666, arrivals 168/111. -/
theorem cell8_arrivals :
    iter 168 964603666 = 1 ∧ iter 111 8681432993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964603666 ↔ P 8681432993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 964603666 ≠ iter k 8681432993 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3270: u = 675 + 3270*1024 = 3349155, B = 1929113362, arrivals 85/196. -/
theorem cell9_arrivals :
    iter 85 1929113362 = 1 ∧ iter 196 17362020257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1929113362 ↔ P 17362020257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1929113362 ≠ iter k 17362020257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3270: u = 163 + 3270*2048 = 6697123, B = 3857542930, arrivals 124/197. -/
theorem cell10_arrivals :
    iter 124 3857542930 = 1 ∧ iter 197 34717886369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3857542930 ↔ P 34717886369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3857542930 ≠ iter k 34717886369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3270: u = 1187 + 3270*4096 = 13395107, B = 7715581714, arrivals 209/209. -/
theorem cell11_arrivals :
    iter 209 7715581714 = 1 ∧ iter 209 69440235425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7715581714 ↔ P 69440235425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 871931. -/
theorem cell11_meet : iter 67 7715581714 = iter 67 69440235425 := by
  decide +kernel
/-- Cell 12 at j = 3270: u = 7331 + 3270*8192 = 26795171, B = 15434018578, arrivals 137/118. -/
theorem cell12_arrivals :
    iter 137 15434018578 = 1 ∧ iter 118 138906167201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15434018578 ↔ P 138906167201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15434018578 ≠ iter k 138906167201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3270: u = 3235 + 3270*16384 = 53578915, B = 30861455122, arrivals 127/211. -/
theorem cell13_arrivals :
    iter 127 30861455122 = 1 ∧ iter 211 277753096097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30861455122 ↔ P 277753096097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 30861455122 = iter 210 277753096097 := by
  decide +kernel
/-- Cell 14 at j = 3270: u = 11427 + 3270*32768 = 107162787, B = 61725765394, arrivals 136/104. -/
theorem cell14_arrivals :
    iter 136 61725765394 = 1 ∧ iter 104 555531888545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61725765394 ↔ P 555531888545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 135, value 2. -/
theorem cell14_meet : iter 135 61725765394 = iter 135 555531888545 := by
  decide +kernel
/-- Cell 16 at j = 3270: u = 27811 + 3270*131072 = 428633251, B = 246892752658, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 246892752658 = 1 ∧ iter 214 2222034773921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246892752658 ↔ P 2222034773921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 313533326. -/
theorem cell16_meet : iter 54 246892752658 = iter 54 2222034773921 := by
  decide +kernel
/-- Cell 17 at j = 3270: u = 224419 + 3270*262144 = 857435299, B = 493882732306, arrivals 120/204. -/
theorem cell17_arrivals :
    iter 120 493882732306 = 1 ∧ iter 204 4444944590753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493882732306 ↔ P 4444944590753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 493882732306 = iter 203 4444944590753 := by
  decide +kernel
/-- Cell 18 at j = 3270: u = 93347 + 3270*524288 = 1714515107, B = 987560701714, arrivals 178/216. -/
theorem cell18_arrivals :
    iter 178 987560701714 = 1 ∧ iter 216 8888046315425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987560701714 ↔ P 8888046315425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 987560701714 = iter 215 8888046315425 := by
  decide +kernel
/-- Cell 28 at j = 3270: u = 409824419 + 3270*452984832 = 1481670225059, B = 853442049634066, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 853442049634066 = 1 ∧ iter 202 7680978446706593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853442049634066 ↔ P 7680978446706593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 109, value 25487723. -/
theorem cell28_meet : iter 109 853442049634066 = iter 109 7680978446706593 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3270: [0, 3, 4, 6, 8, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3767122 ≠ iter k 33904097 ∧
    iter k 30142738 ≠ iter k 271284641 ∧
    iter k 60283666 ≠ iter k 542552993 ∧
    iter k 241147666 ≠ iter k 2170328993 ∧
    iter k 964603666 ≠ iter k 8681432993 ∧
    iter k 1929113362 ≠ iter k 17362020257 ∧
    iter k 3857542930 ≠ iter k 34717886369 ∧
    iter k 15434018578 ≠ iter k 138906167201 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3270
