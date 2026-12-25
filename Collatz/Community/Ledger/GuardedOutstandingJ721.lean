set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 721.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 721, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 721 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 721.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ721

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










/-- Cell 0 at j = 721: u = 0 + 721*2 = 1442, B = 830674, arrivals 115/134. -/
theorem cell0_arrivals :
    iter 115 830674 = 1 ∧ iter 134 7476065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830674 ↔ P 7476065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 830674 ≠ iter k 7476065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 721: u = 1 + 721*4 = 2885, B = 1661842, arrivals 154/116. -/
theorem cell1_arrivals :
    iter 154 1661842 = 1 ∧ iter 116 14956577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1661842 ↔ P 14956577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 1661842 = iter 153 14956577 := by
  decide +kernel
/-- Cell 2 at j = 721: u = 7 + 721*8 = 5775, B = 3326482, arrivals 109/155. -/
theorem cell2_arrivals :
    iter 109 3326482 = 1 ∧ iter 155 29938337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3326482 ↔ P 29938337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 3326482 = iter 154 29938337 := by
  decide +kernel
/-- Cell 3 at j = 721: u = 11 + 721*16 = 11547, B = 6651154, arrivals 94/175. -/
theorem cell3_arrivals :
    iter 94 6651154 = 1 ∧ iter 175 59860385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6651154 ↔ P 59860385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6651154 ≠ iter k 59860385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 721: u = 19 + 721*32 = 23091, B = 13300498, arrivals 157/165. -/
theorem cell4_arrivals :
    iter 157 13300498 = 1 ∧ iter 165 119704481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13300498 ↔ P 119704481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 13300498 = iter 164 119704481 := by
  decide +kernel
/-- Cell 5 at j = 721: u = 3 + 721*64 = 46147, B = 26580754, arrivals 101/128. -/
theorem cell5_arrivals :
    iter 101 26580754 = 1 ∧ iter 128 239226785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26580754 ↔ P 239226785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 26580754 ≠ iter k 239226785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 721: u = 99 + 721*128 = 92387, B = 53214994, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 53214994 = 1 ∧ iter 113 478934945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53214994 ↔ P 478934945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 15170915. -/
theorem cell6_meet : iter 24 53214994 = iter 24 478934945 := by
  decide +kernel
/-- Cell 7 at j = 721: u = 35 + 721*256 = 184611, B = 106336018, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 106336018 = 1 ∧ iter 84 957024161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106336018 ↔ P 957024161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 15968414. -/
theorem cell7_meet : iter 17 106336018 = iter 17 957024161 := by
  decide +kernel
/-- Cell 8 at j = 721: u = 419 + 721*512 = 369571, B = 212872978, arrivals 115/123. -/
theorem cell8_arrivals :
    iter 115 212872978 = 1 ∧ iter 123 1915856801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212872978 ↔ P 1915856801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 2. -/
theorem cell8_meet : iter 122 212872978 = iter 122 1915856801 := by
  decide +kernel
/-- Cell 9 at j = 721: u = 675 + 721*1024 = 738979, B = 425651986, arrivals 189/78. -/
theorem cell9_arrivals :
    iter 189 425651986 = 1 ∧ iter 78 3830867873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425651986 ↔ P 3830867873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 425651986 ≠ iter k 3830867873 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 721: u = 163 + 721*2048 = 1476771, B = 850620178, arrivals 87/201. -/
theorem cell10_arrivals :
    iter 87 850620178 = 1 ∧ iter 201 7655581601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850620178 ↔ P 7655581601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 850620178 = iter 200 7655581601 := by
  decide +kernel
/-- Cell 11 at j = 721: u = 1187 + 721*4096 = 2954403, B = 1701736210, arrivals 172/313. -/
theorem cell11_arrivals :
    iter 172 1701736210 = 1 ∧ iter 313 15315625889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1701736210 ↔ P 15315625889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1701736210 ≠ iter k 15315625889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 721: u = 7331 + 721*8192 = 5913763, B = 3406327570, arrivals 103/219. -/
theorem cell12_arrivals :
    iter 103 3406327570 = 1 ∧ iter 219 30656948129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3406327570 ↔ P 30656948129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 3406327570 = iter 218 30656948129 := by
  decide +kernel
/-- Cell 13 at j = 721: u = 3235 + 721*16384 = 11816099, B = 6806073106, arrivals 120/204. -/
theorem cell13_arrivals :
    iter 120 6806073106 = 1 ∧ iter 204 61254657953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6806073106 ↔ P 61254657953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 203, value 2. -/
theorem cell13_meet : iter 203 6806073106 = iter 203 61254657953 := by
  decide +kernel
/-- Cell 14 at j = 721: u = 11427 + 721*32768 = 23637155, B = 13615001362, arrivals 175/137. -/
theorem cell14_arrivals :
    iter 175 13615001362 = 1 ∧ iter 137 122535012257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13615001362 ↔ P 122535012257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 13615001362 = iter 174 122535012257 := by
  decide +kernel
/-- Cell 16 at j = 721: u = 27811 + 721*131072 = 94530723, B = 54449696530, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 54449696530 = 1 ∧ iter 188 490047268769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54449696530 ↔ P 490047268769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 76742903. -/
theorem cell16_meet : iter 38 54449696530 = iter 38 490047268769 := by
  decide +kernel
/-- Cell 17 at j = 721: u = 224419 + 721*262144 = 189230243, B = 108996620050, arrivals 216/216. -/
theorem cell17_arrivals :
    iter 216 108996620050 = 1 ∧ iter 216 980969580449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108996620050 ↔ P 980969580449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 110, value 131834. -/
theorem cell17_meet : iter 110 108996620050 = iter 110 980969580449 := by
  decide +kernel
/-- Cell 18 at j = 721: u = 93347 + 721*524288 = 378104995, B = 217788477202, arrivals 179/179. -/
theorem cell18_arrivals :
    iter 179 217788477202 = 1 ∧ iter 179 1960096294817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217788477202 ↔ P 1960096294817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 4046798. -/
theorem cell18_meet : iter 49 217788477202 = iter 49 1960096294817 := by
  decide +kernel
/-- Cell 28 at j = 721: u = 409824419 + 721*452984832 = 327011888291, B = 188358847655698, arrivals 130/165. -/
theorem cell28_arrivals :
    iter 130 188358847655698 = 1 ∧ iter 165 1695229628901281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188358847655698 ↔ P 1695229628901281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 188358847655698 ≠ iter k 1695229628901281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 721: [0, 3, 5, 9, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 830674 ≠ iter k 7476065 ∧
    iter k 6651154 ≠ iter k 59860385 ∧
    iter k 26580754 ≠ iter k 239226785 ∧
    iter k 425651986 ≠ iter k 3830867873 ∧
    iter k 1701736210 ≠ iter k 15315625889 ∧
    iter k 188358847655698 ≠ iter k 1695229628901281 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ721
