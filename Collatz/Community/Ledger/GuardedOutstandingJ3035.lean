set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3035.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3035, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3035 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3035.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3035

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










/-- Cell 0 at j = 3035: u = 0 + 3035*2 = 6070, B = 3496402, arrivals 52/106. -/
theorem cell0_arrivals :
    iter 52 3496402 = 1 ∧ iter 106 31467617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3496402 ↔ P 31467617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 3496402 = iter 105 31467617 := by
  decide +kernel
/-- Cell 1 at j = 3035: u = 1 + 3035*4 = 12141, B = 6993298, arrivals 126/172. -/
theorem cell1_arrivals :
    iter 126 6993298 = 1 ∧ iter 172 62939681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6993298 ↔ P 62939681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 6993298 = iter 171 62939681 := by
  decide +kernel
/-- Cell 2 at j = 3035: u = 7 + 3035*8 = 24287, B = 13989394, arrivals 127/192. -/
theorem cell2_arrivals :
    iter 127 13989394 = 1 ∧ iter 192 125904545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13989394 ↔ P 125904545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13989394 ≠ iter k 125904545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3035: u = 11 + 3035*16 = 48571, B = 27976978, arrivals 128/128. -/
theorem cell3_arrivals :
    iter 128 27976978 = 1 ∧ iter 128 251792801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27976978 ↔ P 251792801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 79, value 15194. -/
theorem cell3_meet : iter 79 27976978 = iter 79 251792801 := by
  decide +kernel
/-- Cell 4 at j = 3035: u = 19 + 3035*32 = 97139, B = 55952146, arrivals 121/105. -/
theorem cell4_arrivals :
    iter 121 55952146 = 1 ∧ iter 105 503569313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55952146 ↔ P 503569313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 55952146 = iter 120 503569313 := by
  decide +kernel
/-- Cell 5 at j = 3035: u = 3 + 3035*64 = 194243, B = 111884050, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 111884050 = 1 ∧ iter 122 1006956449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111884050 ↔ P 1006956449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 2523080. -/
theorem cell5_meet : iter 34 111884050 = iter 34 1006956449 := by
  decide +kernel
/-- Cell 6 at j = 3035: u = 99 + 3035*128 = 388579, B = 223821586, arrivals 131/112. -/
theorem cell6_arrivals :
    iter 131 223821586 = 1 ∧ iter 112 2014394273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223821586 ↔ P 2014394273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 223821586 ≠ iter k 2014394273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3035: u = 35 + 3035*256 = 776995, B = 447549202, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 447549202 = 1 ∧ iter 170 4027942817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447549202 ↔ P 4027942817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 510362147. -/
theorem cell7_meet : iter 22 447549202 = iter 22 4027942817 := by
  decide +kernel
/-- Cell 8 at j = 3035: u = 419 + 3035*512 = 1554339, B = 895299346, arrivals 133/87. -/
theorem cell8_arrivals :
    iter 133 895299346 = 1 ∧ iter 87 8057694113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895299346 ↔ P 8057694113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 895299346 = iter 132 8057694113 := by
  decide +kernel
/-- Cell 9 at j = 3035: u = 675 + 3035*1024 = 3108515, B = 1790504722, arrivals 96/134. -/
theorem cell9_arrivals :
    iter 96 1790504722 = 1 ∧ iter 134 16114542497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1790504722 ↔ P 16114542497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 2. -/
theorem cell9_meet : iter 133 1790504722 = iter 133 16114542497 := by
  decide +kernel
/-- Cell 10 at j = 3035: u = 163 + 3035*2048 = 6215843, B = 3580325650, arrivals 135/127. -/
theorem cell10_arrivals :
    iter 135 3580325650 = 1 ∧ iter 127 32222930849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3580325650 ↔ P 32222930849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3580325650 = iter 134 32222930849 := by
  decide +kernel
/-- Cell 11 at j = 3035: u = 1187 + 3035*4096 = 12432547, B = 7161147154, arrivals 147/239. -/
theorem cell11_arrivals :
    iter 147 7161147154 = 1 ∧ iter 239 64450324385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7161147154 ↔ P 64450324385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 238, value 2. -/
theorem cell11_meet : iter 238 7161147154 = iter 238 64450324385 := by
  decide +kernel
/-- Cell 12 at j = 3035: u = 7331 + 3035*8192 = 24870051, B = 14325149458, arrivals 175/175. -/
theorem cell12_arrivals :
    iter 175 14325149458 = 1 ∧ iter 175 128926345121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14325149458 ↔ P 128926345121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 72, value 1365923. -/
theorem cell12_meet : iter 72 14325149458 = iter 72 128926345121 := by
  decide +kernel
/-- Cell 13 at j = 3035: u = 3235 + 3035*16384 = 49728675, B = 28643716882, arrivals 146/149. -/
theorem cell13_arrivals :
    iter 146 28643716882 = 1 ∧ iter 149 257793451937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28643716882 ↔ P 257793451937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28643716882 ≠ iter k 257793451937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3035: u = 11427 + 3035*32768 = 99462307, B = 57290288914, arrivals 93/204. -/
theorem cell14_arrivals :
    iter 93 57290288914 = 1 ∧ iter 204 515612600225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57290288914 ↔ P 515612600225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57290288914 ≠ iter k 515612600225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3035: u = 27811 + 3035*131072 = 397831331, B = 229150846738, arrivals 244/244. -/
theorem cell16_arrivals :
    iter 244 229150846738 = 1 ∧ iter 244 2062357620641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229150846738 ↔ P 2062357620641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 453666431. -/
theorem cell16_meet : iter 28 229150846738 = iter 28 2062357620641 := by
  decide +kernel
/-- Cell 17 at j = 3035: u = 224419 + 3035*262144 = 795831459, B = 458398920466, arrivals 123/375. -/
theorem cell17_arrivals :
    iter 123 458398920466 = 1 ∧ iter 375 4125590284193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458398920466 ↔ P 4125590284193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 374, value 2. -/
theorem cell17_meet : iter 374 458398920466 = iter 374 4125590284193 := by
  decide +kernel
/-- Cell 18 at j = 3035: u = 93347 + 3035*524288 = 1591307427, B = 916593078034, arrivals 154/246. -/
theorem cell18_arrivals :
    iter 154 916593078034 = 1 ∧ iter 246 8249337702305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916593078034 ↔ P 8249337702305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 245, value 2. -/
theorem cell18_meet : iter 245 916593078034 = iter 245 8249337702305 := by
  decide +kernel
/-- Cell 28 at j = 3035: u = 409824419 + 3035*452984832 = 1375218789539, B = 792126022774546, arrivals 278/208. -/
theorem cell28_arrivals :
    iter 278 792126022774546 = 1 ∧ iter 208 7129134204970913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792126022774546 ↔ P 7129134204970913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 277, value 2. -/
theorem cell28_meet : iter 277 792126022774546 = iter 277 7129134204970913 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3035: [2, 6, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13989394 ≠ iter k 125904545 ∧
    iter k 223821586 ≠ iter k 2014394273 ∧
    iter k 28643716882 ≠ iter k 257793451937 ∧
    iter k 57290288914 ≠ iter k 515612600225 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3035
