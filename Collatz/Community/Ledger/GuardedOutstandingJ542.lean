set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 542.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 542, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 542 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 542.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ542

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










/-- Cell 0 at j = 542: u = 0 + 542*2 = 1084, B = 624466, arrivals 75/151. -/
theorem cell0_arrivals :
    iter 75 624466 = 1 ∧ iter 151 5620193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624466 ↔ P 5620193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 624466 = iter 150 5620193 := by
  decide +kernel
/-- Cell 1 at j = 542: u = 1 + 542*4 = 2169, B = 1249426, arrivals 122/106. -/
theorem cell1_arrivals :
    iter 122 1249426 = 1 ∧ iter 106 11244833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1249426 ↔ P 11244833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 1249426 = iter 121 11244833 := by
  decide +kernel
/-- Cell 2 at j = 542: u = 7 + 542*8 = 4343, B = 2501650, arrivals 153/91. -/
theorem cell2_arrivals :
    iter 153 2501650 = 1 ∧ iter 91 22514849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2501650 ↔ P 22514849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 2. -/
theorem cell2_meet : iter 152 2501650 = iter 152 22514849 := by
  decide +kernel
/-- Cell 3 at j = 542: u = 11 + 542*16 = 8683, B = 5001490, arrivals 124/124. -/
theorem cell3_arrivals :
    iter 124 5001490 = 1 ∧ iter 124 45013409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5001490 ↔ P 45013409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1425863. -/
theorem cell3_meet : iter 24 5001490 = iter 24 45013409 := by
  decide +kernel
/-- Cell 4 at j = 542: u = 19 + 542*32 = 17363, B = 10001170, arrivals 117/182. -/
theorem cell4_arrivals :
    iter 117 10001170 = 1 ∧ iter 182 90010529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10001170 ↔ P 90010529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10001170 ≠ iter k 90010529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 542: u = 3 + 542*64 = 34691, B = 19982098, arrivals 110/183. -/
theorem cell5_arrivals :
    iter 110 19982098 = 1 ∧ iter 183 179838881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19982098 ↔ P 179838881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19982098 ≠ iter k 179838881 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 542: u = 99 + 542*128 = 69475, B = 40017682, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 40017682 = 1 ∧ iter 95 360159137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40017682 ↔ P 360159137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 55, value 8471. -/
theorem cell6_meet : iter 55 40017682 = iter 55 360159137 := by
  decide +kernel
/-- Cell 7 at j = 542: u = 35 + 542*256 = 138787, B = 79941394, arrivals 112/82. -/
theorem cell7_arrivals :
    iter 112 79941394 = 1 ∧ iter 82 719472545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79941394 ↔ P 719472545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 111, value 2. -/
theorem cell7_meet : iter 111 79941394 = iter 111 719472545 := by
  decide +kernel
/-- Cell 8 at j = 542: u = 419 + 542*512 = 277923, B = 160083730, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 160083730 = 1 ∧ iter 148 1440753569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160083730 ↔ P 1440753569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 18029756. -/
theorem cell8_meet : iter 19 160083730 = iter 19 1440753569 := by
  decide +kernel
/-- Cell 9 at j = 542: u = 675 + 542*1024 = 555683, B = 320073490, arrivals 114/187. -/
theorem cell9_arrivals :
    iter 114 320073490 = 1 ∧ iter 187 2880661409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320073490 ↔ P 2880661409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 320073490 ≠ iter k 2880661409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 542: u = 163 + 542*2048 = 1110179, B = 639463186, arrivals 85/150. -/
theorem cell10_arrivals :
    iter 85 639463186 = 1 ∧ iter 150 5755168673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639463186 ↔ P 5755168673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 639463186 ≠ iter k 5755168673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 542: u = 1187 + 542*4096 = 2221219, B = 1279422226, arrivals 100/132. -/
theorem cell11_arrivals :
    iter 100 1279422226 = 1 ∧ iter 132 11514800033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1279422226 ↔ P 11514800033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 131, value 2. -/
theorem cell11_meet : iter 131 1279422226 = iter 131 11514800033 := by
  decide +kernel
/-- Cell 12 at j = 542: u = 7331 + 542*8192 = 4447395, B = 2561699602, arrivals 101/209. -/
theorem cell12_arrivals :
    iter 101 2561699602 = 1 ∧ iter 209 23055296417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2561699602 ↔ P 23055296417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 208, value 2. -/
theorem cell12_meet : iter 208 2561699602 = iter 208 23055296417 := by
  decide +kernel
/-- Cell 13 at j = 542: u = 3235 + 542*16384 = 8883363, B = 5116817170, arrivals 202/191. -/
theorem cell13_arrivals :
    iter 202 5116817170 = 1 ∧ iter 191 46051354529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5116817170 ↔ P 46051354529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5116817170 ≠ iter k 46051354529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 542: u = 11427 + 542*32768 = 17771683, B = 10236489490, arrivals 127/157. -/
theorem cell14_arrivals :
    iter 127 10236489490 = 1 ∧ iter 157 92128405409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10236489490 ↔ P 92128405409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 156, value 2. -/
theorem cell14_meet : iter 156 10236489490 = iter 156 92128405409 := by
  decide +kernel
/-- Cell 16 at j = 542: u = 27811 + 542*131072 = 71068835, B = 40935649042, arrivals 205/221. -/
theorem cell16_arrivals :
    iter 205 40935649042 = 1 ∧ iter 221 368420841377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40935649042 ↔ P 368420841377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 220, value 2. -/
theorem cell16_meet : iter 220 40935649042 = iter 220 368420841377 := by
  decide +kernel
/-- Cell 17 at j = 542: u = 224419 + 542*262144 = 142306467, B = 81968525074, arrivals 106/309. -/
theorem cell17_arrivals :
    iter 106 81968525074 = 1 ∧ iter 309 737716725665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81968525074 ↔ P 737716725665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 81968525074 ≠ iter k 737716725665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 542: u = 93347 + 542*524288 = 284257443, B = 163732287250, arrivals 123/161. -/
theorem cell18_arrivals :
    iter 123 163732287250 = 1 ∧ iter 161 1473590585249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163732287250 ↔ P 1473590585249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 160, value 2. -/
theorem cell18_meet : iter 160 163732287250 = iter 160 1473590585249 := by
  decide +kernel
/-- Cell 28 at j = 542: u = 409824419 + 542*452984832 = 245927603363, B = 141654299537170, arrivals 220/304. -/
theorem cell28_arrivals :
    iter 220 141654299537170 = 1 ∧ iter 304 1274888695834529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141654299537170 ↔ P 1274888695834529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 303, value 2. -/
theorem cell28_meet : iter 303 141654299537170 = iter 303 1274888695834529 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 542: [4, 5, 9, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10001170 ≠ iter k 90010529 ∧
    iter k 19982098 ≠ iter k 179838881 ∧
    iter k 320073490 ≠ iter k 2880661409 ∧
    iter k 639463186 ≠ iter k 5755168673 ∧
    iter k 5116817170 ≠ iter k 46051354529 ∧
    iter k 81968525074 ≠ iter k 737716725665 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ542
