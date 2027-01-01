set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3154.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3154, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3154 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3154.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3154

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










/-- Cell 0 at j = 3154: u = 0 + 3154*2 = 6308, B = 3633490, arrivals 152/106. -/
theorem cell0_arrivals :
    iter 152 3633490 = 1 ∧ iter 106 32701409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3633490 ↔ P 32701409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3633490 = iter 151 32701409 := by
  decide +kernel
/-- Cell 1 at j = 3154: u = 1 + 3154*4 = 12617, B = 7267474, arrivals 88/153. -/
theorem cell1_arrivals :
    iter 88 7267474 = 1 ∧ iter 153 65407265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7267474 ↔ P 65407265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7267474 ≠ iter k 65407265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3154: u = 7 + 3154*8 = 25239, B = 14537746, arrivals 51/135. -/
theorem cell2_arrivals :
    iter 51 14537746 = 1 ∧ iter 135 130839713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14537746 ↔ P 130839713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14537746 = iter 134 130839713 := by
  decide +kernel
/-- Cell 3 at j = 3154: u = 11 + 3154*16 = 50475, B = 29073682, arrivals 71/117. -/
theorem cell3_arrivals :
    iter 71 29073682 = 1 ∧ iter 117 261663137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29073682 ↔ P 261663137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 29073682 = iter 116 261663137 := by
  decide +kernel
/-- Cell 4 at j = 3154: u = 19 + 3154*32 = 100947, B = 58145554, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 58145554 = 1 ∧ iter 156 523309985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58145554 ↔ P 523309985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 65, value 974. -/
theorem cell4_meet : iter 65 58145554 = iter 65 523309985 := by
  decide +kernel
/-- Cell 5 at j = 3154: u = 3 + 3154*64 = 201859, B = 116270866, arrivals 157/111. -/
theorem cell5_arrivals :
    iter 157 116270866 = 1 ∧ iter 111 1046437793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116270866 ↔ P 1046437793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 116270866 = iter 156 1046437793 := by
  decide +kernel
/-- Cell 6 at j = 3154: u = 99 + 3154*128 = 403811, B = 232595218, arrivals 204/112. -/
theorem cell6_arrivals :
    iter 204 232595218 = 1 ∧ iter 112 2093356961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232595218 ↔ P 2093356961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 232595218 = iter 203 2093356961 := by
  decide +kernel
/-- Cell 7 at j = 3154: u = 35 + 3154*256 = 807459, B = 465096466, arrivals 197/159. -/
theorem cell7_arrivals :
    iter 197 465096466 = 1 ∧ iter 159 4185868193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465096466 ↔ P 4185868193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 196, value 2. -/
theorem cell7_meet : iter 196 465096466 = iter 196 4185868193 := by
  decide +kernel
/-- Cell 8 at j = 3154: u = 419 + 3154*512 = 1615267, B = 930393874, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 930393874 = 1 ∧ iter 122 8373544865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930393874 ↔ P 8373544865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 157181249. -/
theorem cell8_meet : iter 20 930393874 = iter 20 8373544865 := by
  decide +kernel
/-- Cell 9 at j = 3154: u = 675 + 3154*1024 = 3230371, B = 1860693778, arrivals 221/221. -/
theorem cell9_arrivals :
    iter 221 1860693778 = 1 ∧ iter 221 16746244001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1860693778 ↔ P 16746244001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 447575564. -/
theorem cell9_meet : iter 29 1860693778 = iter 29 16746244001 := by
  decide +kernel
/-- Cell 10 at j = 3154: u = 163 + 3154*2048 = 6459555, B = 3720703762, arrivals 200/200. -/
theorem cell10_arrivals :
    iter 200 3720703762 = 1 ∧ iter 200 33486333857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3720703762 ↔ P 33486333857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 182. -/
theorem cell10_meet : iter 140 3720703762 = iter 140 33486333857 := by
  decide +kernel
/-- Cell 11 at j = 3154: u = 1187 + 3154*4096 = 12919971, B = 7441903378, arrivals 144/285. -/
theorem cell11_arrivals :
    iter 144 7441903378 = 1 ∧ iter 285 66977130401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7441903378 ↔ P 66977130401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7441903378 ≠ iter k 66977130401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3154: u = 7331 + 3154*8192 = 25844899, B = 14886661906, arrivals 140/140. -/
theorem cell12_arrivals :
    iter 140 14886661906 = 1 ∧ iter 140 133979957153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14886661906 ↔ P 133979957153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 1682327. -/
theorem cell12_meet : iter 67 14886661906 = iter 67 133979957153 := by
  decide +kernel
/-- Cell 13 at j = 3154: u = 3235 + 3154*16384 = 51678371, B = 29766741778, arrivals 173/203. -/
theorem cell13_arrivals :
    iter 173 29766741778 = 1 ∧ iter 203 267900676001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29766741778 ↔ P 267900676001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 29766741778 = iter 202 267900676001 := by
  decide +kernel
/-- Cell 14 at j = 3154: u = 11427 + 3154*32768 = 103361699, B = 59536338706, arrivals 128/142. -/
theorem cell14_arrivals :
    iter 128 59536338706 = 1 ∧ iter 142 535827048353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59536338706 ↔ P 535827048353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 141, value 2. -/
theorem cell14_meet : iter 141 59536338706 = iter 141 535827048353 := by
  decide +kernel
/-- Cell 16 at j = 3154: u = 27811 + 3154*131072 = 413428899, B = 238135045906, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 238135045906 = 1 ∧ iter 144 2143215413153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238135045906 ↔ P 2143215413153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 1006902272. -/
theorem cell16_meet : iter 38 238135045906 = iter 38 2143215413153 := by
  decide +kernel
/-- Cell 17 at j = 3154: u = 224419 + 3154*262144 = 827026595, B = 476367318802, arrivals 131/207. -/
theorem cell17_arrivals :
    iter 131 476367318802 = 1 ∧ iter 207 4287305869217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476367318802 ↔ P 4287305869217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 476367318802 = iter 206 4287305869217 := by
  decide +kernel
/-- Cell 18 at j = 3154: u = 93347 + 3154*524288 = 1653697699, B = 952529874706, arrivals 132/178. -/
theorem cell18_arrivals :
    iter 132 952529874706 = 1 ∧ iter 178 8572768872353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952529874706 ↔ P 8572768872353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 952529874706 = iter 177 8572768872353 := by
  decide +kernel
/-- Cell 28 at j = 3154: u = 409824419 + 3154*452984832 = 1429123984547, B = 823175415099154, arrivals 151/251. -/
theorem cell28_arrivals :
    iter 151 823175415099154 = 1 ∧ iter 251 7408578735892385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823175415099154 ↔ P 7408578735892385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 823175415099154 = iter 250 7408578735892385 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3154: [1, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7267474 ≠ iter k 65407265 ∧
    iter k 7441903378 ≠ iter k 66977130401 :=
  ⟨cell1_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3154
