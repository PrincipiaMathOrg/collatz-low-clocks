set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2437.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2437, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2437 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2437.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2437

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










/-- Cell 0 at j = 2437: u = 0 + 2437*2 = 4874, B = 2807506, arrivals 131/131. -/
theorem cell0_arrivals :
    iter 131 2807506 = 1 ∧ iter 131 25267553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2807506 ↔ P 25267553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 43, value 3341. -/
theorem cell0_meet : iter 43 2807506 = iter 43 25267553 := by
  decide +kernel
/-- Cell 1 at j = 2437: u = 1 + 2437*4 = 9749, B = 5615506, arrivals 105/105. -/
theorem cell1_arrivals :
    iter 105 5615506 = 1 ∧ iter 105 50539553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5615506 ↔ P 50539553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 42212. -/
theorem cell1_meet : iter 34 5615506 = iter 34 50539553 := by
  decide +kernel
/-- Cell 2 at j = 2437: u = 7 + 2437*8 = 19503, B = 11233810, arrivals 106/282. -/
theorem cell2_arrivals :
    iter 106 11233810 = 1 ∧ iter 282 101104289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11233810 ↔ P 101104289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 281, value 2. -/
theorem cell2_meet : iter 281 11233810 = iter 281 101104289 := by
  decide +kernel
/-- Cell 3 at j = 2437: u = 11 + 2437*16 = 39003, B = 22465810, arrivals 180/107. -/
theorem cell3_arrivals :
    iter 180 22465810 = 1 ∧ iter 107 202192289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22465810 ↔ P 202192289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22465810 ≠ iter k 202192289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2437: u = 19 + 2437*32 = 78003, B = 44929810, arrivals 108/108. -/
theorem cell4_arrivals :
    iter 108 44929810 = 1 ∧ iter 108 404368289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44929810 ↔ P 404368289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 5636. -/
theorem cell4_meet : iter 51 44929810 = iter 51 404368289 := by
  decide +kernel
/-- Cell 5 at j = 2437: u = 3 + 2437*64 = 155971, B = 89839378, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 89839378 = 1 ∧ iter 155 808554401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89839378 ↔ P 808554401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 22844. -/
theorem cell5_meet : iter 69 89839378 = iter 69 808554401 := by
  decide +kernel
/-- Cell 6 at j = 2437: u = 99 + 2437*128 = 312035, B = 179732242, arrivals 183/183. -/
theorem cell6_arrivals :
    iter 183 179732242 = 1 ∧ iter 183 1617590177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179732242 ↔ P 1617590177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 47. -/
theorem cell6_meet : iter 117 179732242 = iter 117 1617590177 := by
  decide +kernel
/-- Cell 7 at j = 2437: u = 35 + 2437*256 = 623907, B = 359370514, arrivals 184/157. -/
theorem cell7_arrivals :
    iter 184 359370514 = 1 ∧ iter 157 3234334625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359370514 ↔ P 3234334625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 359370514 ≠ iter k 3234334625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2437: u = 419 + 2437*512 = 1248163, B = 718941970, arrivals 139/185. -/
theorem cell8_arrivals :
    iter 139 718941970 = 1 ∧ iter 185 6470477729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718941970 ↔ P 6470477729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 718941970 = iter 184 6470477729 := by
  decide +kernel
/-- Cell 9 at j = 2437: u = 675 + 2437*1024 = 2496163, B = 1437789970, arrivals 140/132. -/
theorem cell9_arrivals :
    iter 140 1437789970 = 1 ∧ iter 132 12940109729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1437789970 ↔ P 12940109729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 139, value 2. -/
theorem cell9_meet : iter 139 1437789970 = iter 139 12940109729 := by
  decide +kernel
/-- Cell 10 at j = 2437: u = 163 + 2437*2048 = 4991139, B = 2874896146, arrivals 149/182. -/
theorem cell10_arrivals :
    iter 149 2874896146 = 1 ∧ iter 182 25874065313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2874896146 ↔ P 25874065313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2874896146 ≠ iter k 25874065313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2437: u = 1187 + 2437*4096 = 9983139, B = 5750288146, arrivals 207/207. -/
theorem cell11_arrivals :
    iter 207 5750288146 = 1 ∧ iter 207 51752593313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5750288146 ↔ P 51752593313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 47. -/
theorem cell11_meet : iter 141 5750288146 = iter 141 51752593313 := by
  decide +kernel
/-- Cell 12 at j = 2437: u = 7331 + 2437*8192 = 19971235, B = 11503431442, arrivals 100/292. -/
theorem cell12_arrivals :
    iter 100 11503431442 = 1 ∧ iter 292 103530882977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11503431442 ↔ P 103530882977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 291, value 2. -/
theorem cell12_meet : iter 291 11503431442 = iter 291 103530882977 := by
  decide +kernel
/-- Cell 13 at j = 2437: u = 3235 + 2437*16384 = 39931043, B = 23000280850, arrivals 152/201. -/
theorem cell13_arrivals :
    iter 152 23000280850 = 1 ∧ iter 201 207002527649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23000280850 ↔ P 207002527649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23000280850 ≠ iter k 207002527649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2437: u = 11427 + 2437*32768 = 79867043, B = 46003416850, arrivals 275/118. -/
theorem cell14_arrivals :
    iter 275 46003416850 = 1 ∧ iter 118 414030751649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46003416850 ↔ P 414030751649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46003416850 ≠ iter k 414030751649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2437: u = 27811 + 2437*131072 = 319450275, B = 184003358482, arrivals 193/204. -/
theorem cell16_arrivals :
    iter 193 184003358482 = 1 ∧ iter 204 1656030226337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184003358482 ↔ P 1656030226337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 184003358482 ≠ iter k 1656030226337 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2437: u = 224419 + 2437*262144 = 639069347, B = 368103943954, arrivals 156/175. -/
theorem cell17_arrivals :
    iter 156 368103943954 = 1 ∧ iter 175 3312935495585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368103943954 ↔ P 3312935495585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 368103943954 ≠ iter k 3312935495585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2437: u = 93347 + 2437*524288 = 1277783203, B = 736003125010, arrivals 195/214. -/
theorem cell18_arrivals :
    iter 195 736003125010 = 1 ∧ iter 214 6624028125089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736003125010 ↔ P 6624028125089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 736003125010 ≠ iter k 6624028125089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2437: u = 409824419 + 2437*452984832 = 1104333860003, B = 636096303361810, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 636096303361810 = 1 ∧ iter 181 5724866730256289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636096303361810 ↔ P 5724866730256289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 74, value 6933314. -/
theorem cell28_meet : iter 74 636096303361810 = iter 74 5724866730256289 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2437: [3, 7, 10, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22465810 ≠ iter k 202192289 ∧
    iter k 359370514 ≠ iter k 3234334625 ∧
    iter k 2874896146 ≠ iter k 25874065313 ∧
    iter k 23000280850 ≠ iter k 207002527649 ∧
    iter k 46003416850 ≠ iter k 414030751649 ∧
    iter k 184003358482 ≠ iter k 1656030226337 ∧
    iter k 368103943954 ≠ iter k 3312935495585 ∧
    iter k 736003125010 ≠ iter k 6624028125089 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2437
