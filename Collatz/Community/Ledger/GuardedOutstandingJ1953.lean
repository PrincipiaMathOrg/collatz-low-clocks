set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1953.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1953, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1953 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1953.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1953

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










/-- Cell 0 at j = 1953: u = 0 + 1953*2 = 3906, B = 2249938, arrivals 91/164. -/
theorem cell0_arrivals :
    iter 91 2249938 = 1 ∧ iter 164 20249441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2249938 ↔ P 20249441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2249938 ≠ iter k 20249441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1953: u = 1 + 1953*4 = 7813, B = 4500370, arrivals 76/165. -/
theorem cell1_arrivals :
    iter 76 4500370 = 1 ∧ iter 165 40503329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4500370 ↔ P 40503329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4500370 ≠ iter k 40503329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1953: u = 7 + 1953*8 = 15631, B = 9003538, arrivals 204/204. -/
theorem cell2_arrivals :
    iter 204 9003538 = 1 ∧ iter 204 81031841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9003538 ↔ P 81031841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 51455. -/
theorem cell2_meet : iter 55 9003538 = iter 55 81031841 := by
  decide +kernel
/-- Cell 3 at j = 1953: u = 11 + 1953*16 = 31259, B = 18005266, arrivals 78/83. -/
theorem cell3_arrivals :
    iter 78 18005266 = 1 ∧ iter 83 162047393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18005266 ↔ P 162047393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18005266 ≠ iter k 162047393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1953: u = 19 + 1953*32 = 62515, B = 36008722, arrivals 79/95. -/
theorem cell4_arrivals :
    iter 79 36008722 = 1 ∧ iter 95 324078497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36008722 ↔ P 324078497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 94, value 2. -/
theorem cell4_meet : iter 94 36008722 = iter 94 324078497 := by
  decide +kernel
/-- Cell 5 at j = 1953: u = 3 + 1953*64 = 124995, B = 71997202, arrivals 150/112. -/
theorem cell5_arrivals :
    iter 150 71997202 = 1 ∧ iter 112 647974817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71997202 ↔ P 647974817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 71997202 = iter 149 647974817 := by
  decide +kernel
/-- Cell 6 at j = 1953: u = 99 + 1953*128 = 250083, B = 144047890, arrivals 81/162. -/
theorem cell6_arrivals :
    iter 81 144047890 = 1 ∧ iter 162 1296431009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144047890 ↔ P 1296431009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 144047890 ≠ iter k 1296431009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1953: u = 35 + 1953*256 = 500003, B = 288001810, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 288001810 = 1 ∧ iter 117 2592016289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288001810 ↔ P 2592016289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 43249052. -/
theorem cell7_meet : iter 17 288001810 = iter 17 2592016289 := by
  decide +kernel
/-- Cell 8 at j = 1953: u = 419 + 1953*512 = 1000355, B = 576204562, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 576204562 = 1 ∧ iter 145 5185841057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576204562 ↔ P 5185841057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 73008236. -/
theorem cell8_meet : iter 22 576204562 = iter 22 5185841057 := by
  decide +kernel
/-- Cell 9 at j = 1953: u = 675 + 1953*1024 = 2000547, B = 1152315154, arrivals 84/84. -/
theorem cell9_arrivals :
    iter 84 1152315154 = 1 ∧ iter 84 10370836385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152315154 ↔ P 10370836385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 2165474. -/
theorem cell9_meet : iter 36 1152315154 = iter 36 10370836385 := by
  decide +kernel
/-- Cell 10 at j = 1953: u = 163 + 1953*2048 = 3999907, B = 2303946514, arrivals 101/201. -/
theorem cell10_arrivals :
    iter 101 2303946514 = 1 ∧ iter 201 20735518625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2303946514 ↔ P 20735518625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 2303946514 = iter 200 20735518625 := by
  decide +kernel
/-- Cell 11 at j = 1953: u = 1187 + 1953*4096 = 8000675, B = 4608388882, arrivals 175/175. -/
theorem cell11_arrivals :
    iter 175 4608388882 = 1 ∧ iter 175 41475499937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4608388882 ↔ P 41475499937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 1463069. -/
theorem cell11_meet : iter 56 4608388882 = iter 56 41475499937 := by
  decide +kernel
/-- Cell 12 at j = 1953: u = 7331 + 1953*8192 = 16006307, B = 9219632914, arrivals 141/141. -/
theorem cell12_arrivals :
    iter 141 9219632914 = 1 ∧ iter 141 82976696225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9219632914 ↔ P 82976696225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 57, value 162614. -/
theorem cell12_meet : iter 57 9219632914 = iter 57 82976696225 := by
  decide +kernel
/-- Cell 13 at j = 1953: u = 3235 + 1953*16384 = 32001187, B = 18432683794, arrivals 172/158. -/
theorem cell13_arrivals :
    iter 172 18432683794 = 1 ∧ iter 158 165894154145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18432683794 ↔ P 165894154145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 18432683794 = iter 171 165894154145 := by
  decide +kernel
/-- Cell 14 at j = 1953: u = 11427 + 1953*32768 = 64007331, B = 36868222738, arrivals 178/124. -/
theorem cell14_arrivals :
    iter 178 36868222738 = 1 ∧ iter 124 331814004641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36868222738 ↔ P 331814004641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 36868222738 = iter 177 331814004641 := by
  decide +kernel
/-- Cell 16 at j = 1953: u = 27811 + 1953*131072 = 256011427, B = 147462582034, arrivals 91/180. -/
theorem cell16_arrivals :
    iter 91 147462582034 = 1 ∧ iter 180 1327163238305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147462582034 ↔ P 1327163238305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 147462582034 ≠ iter k 1327163238305 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1953: u = 224419 + 1953*262144 = 512191651, B = 295022391058, arrivals 154/219. -/
theorem cell17_arrivals :
    iter 154 295022391058 = 1 ∧ iter 219 2655201519521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295022391058 ↔ P 2655201519521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 295022391058 ≠ iter k 2655201519521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1953: u = 93347 + 1953*524288 = 1024027811, B = 589840019218, arrivals 266/193. -/
theorem cell18_arrivals :
    iter 266 589840019218 = 1 ∧ iter 193 5308560172961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589840019218 ↔ P 5308560172961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 589840019218 ≠ iter k 5308560172961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1953: u = 409824419 + 1953*452984832 = 885089201315, B = 509811379957522, arrivals 214/309. -/
theorem cell28_arrivals :
    iter 214 509811379957522 = 1 ∧ iter 309 4588302419617697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509811379957522 ↔ P 4588302419617697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 509811379957522 ≠ iter k 4588302419617697 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1953: [0, 1, 3, 6, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2249938 ≠ iter k 20249441 ∧
    iter k 4500370 ≠ iter k 40503329 ∧
    iter k 18005266 ≠ iter k 162047393 ∧
    iter k 144047890 ≠ iter k 1296431009 ∧
    iter k 147462582034 ≠ iter k 1327163238305 ∧
    iter k 295022391058 ≠ iter k 2655201519521 ∧
    iter k 589840019218 ≠ iter k 5308560172961 ∧
    iter k 509811379957522 ≠ iter k 4588302419617697 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1953
