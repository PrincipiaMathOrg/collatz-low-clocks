set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4173.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4173, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4173 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4173.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4173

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










/-- Cell 0 at j = 4173: u = 0 + 4173*2 = 8346, B = 4807378, arrivals 65/173. -/
theorem cell0_arrivals :
    iter 65 4807378 = 1 ∧ iter 173 43266401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4807378 ↔ P 43266401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 4807378 = iter 172 43266401 := by
  decide +kernel
/-- Cell 1 at j = 4173: u = 1 + 4173*4 = 16693, B = 9615250, arrivals 82/66. -/
theorem cell1_arrivals :
    iter 82 9615250 = 1 ∧ iter 66 86537249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9615250 ↔ P 86537249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 2. -/
theorem cell1_meet : iter 81 9615250 = iter 81 86537249 := by
  decide +kernel
/-- Cell 2 at j = 4173: u = 7 + 4173*8 = 33391, B = 19233298, arrivals 56/83. -/
theorem cell2_arrivals :
    iter 56 19233298 = 1 ∧ iter 83 173099681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19233298 ↔ P 173099681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19233298 ≠ iter k 173099681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4173: u = 11 + 4173*16 = 66779, B = 38464786, arrivals 184/68. -/
theorem cell3_arrivals :
    iter 184 38464786 = 1 ∧ iter 68 346183073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38464786 ↔ P 346183073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 183, value 2. -/
theorem cell3_meet : iter 183 38464786 = iter 183 346183073 := by
  decide +kernel
/-- Cell 4 at j = 4173: u = 19 + 4173*32 = 133555, B = 76927762, arrivals 123/169. -/
theorem cell4_arrivals :
    iter 123 76927762 = 1 ∧ iter 169 692349857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76927762 ↔ P 692349857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 76927762 = iter 168 692349857 := by
  decide +kernel
/-- Cell 5 at j = 4173: u = 3 + 4173*64 = 267075, B = 153835282, arrivals 121/132. -/
theorem cell5_arrivals :
    iter 121 153835282 = 1 ∧ iter 132 1384517537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153835282 ↔ P 1384517537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 153835282 ≠ iter k 1384517537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4173: u = 99 + 4173*128 = 534243, B = 307724050, arrivals 198/125. -/
theorem cell6_arrivals :
    iter 198 307724050 = 1 ∧ iter 125 2769516449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307724050 ↔ P 2769516449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 307724050 ≠ iter k 2769516449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4173: u = 35 + 4173*256 = 1068323, B = 615354130, arrivals 126/199. -/
theorem cell7_arrivals :
    iter 126 615354130 = 1 ∧ iter 199 5538187169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615354130 ↔ P 5538187169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 615354130 ≠ iter k 5538187169 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4173: u = 419 + 4173*512 = 2136995, B = 1230909202, arrivals 227/322. -/
theorem cell8_arrivals :
    iter 227 1230909202 = 1 ∧ iter 322 11078182817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230909202 ↔ P 11078182817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1230909202 ≠ iter k 11078182817 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4173: u = 675 + 4173*1024 = 4273827, B = 2461724434, arrivals 98/128. -/
theorem cell9_arrivals :
    iter 98 2461724434 = 1 ∧ iter 128 22155519905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2461724434 ↔ P 22155519905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 2461724434 = iter 127 22155519905 := by
  decide +kernel
/-- Cell 10 at j = 4173: u = 163 + 4173*2048 = 8546467, B = 4922765074, arrivals 126/126. -/
theorem cell10_arrivals :
    iter 126 4922765074 = 1 ∧ iter 126 44304885665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4922765074 ↔ P 44304885665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 1112636. -/
theorem cell10_meet : iter 66 4922765074 = iter 66 44304885665 := by
  decide +kernel
/-- Cell 11 at j = 4173: u = 1187 + 4173*4096 = 17093795, B = 9846026002, arrivals 146/160. -/
theorem cell11_arrivals :
    iter 146 9846026002 = 1 ∧ iter 160 88614234017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9846026002 ↔ P 88614234017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 9846026002 = iter 159 88614234017 := by
  decide +kernel
/-- Cell 12 at j = 4173: u = 7331 + 4173*8192 = 34192547, B = 19694907154, arrivals 193/185. -/
theorem cell12_arrivals :
    iter 193 19694907154 = 1 ∧ iter 185 177254164385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19694907154 ↔ P 177254164385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 192, value 2. -/
theorem cell12_meet : iter 192 19694907154 = iter 192 177254164385 := by
  decide +kernel
/-- Cell 13 at j = 4173: u = 3235 + 4173*16384 = 68373667, B = 39383232274, arrivals 140/132. -/
theorem cell13_arrivals :
    iter 140 39383232274 = 1 ∧ iter 132 354449090465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39383232274 ↔ P 354449090465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 139, value 2. -/
theorem cell13_meet : iter 139 39383232274 = iter 139 354449090465 := by
  decide +kernel
/-- Cell 14 at j = 4173: u = 11427 + 4173*32768 = 136752291, B = 78769319698, arrivals 149/163. -/
theorem cell14_arrivals :
    iter 149 78769319698 = 1 ∧ iter 163 708923877281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78769319698 ↔ P 708923877281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 78769319698 = iter 162 708923877281 := by
  decide +kernel
/-- Cell 16 at j = 4173: u = 27811 + 4173*131072 = 546991267, B = 315066969874, arrivals 262/262. -/
theorem cell16_arrivals :
    iter 262 315066969874 = 1 ∧ iter 262 2835602728865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315066969874 ↔ P 2835602728865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 95, value 5709737. -/
theorem cell16_meet : iter 95 315066969874 = iter 95 2835602728865 := by
  decide +kernel
/-- Cell 17 at j = 4173: u = 224419 + 4173*262144 = 1094151331, B = 630231166738, arrivals 106/198. -/
theorem cell17_arrivals :
    iter 106 630231166738 = 1 ∧ iter 198 5672080500641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630231166738 ↔ P 5672080500641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 630231166738 = iter 197 5672080500641 := by
  decide +kernel
/-- Cell 18 at j = 4173: u = 93347 + 4173*524288 = 2187947171, B = 1260257570578, arrivals 137/283. -/
theorem cell18_arrivals :
    iter 137 1260257570578 = 1 ∧ iter 283 11342318135201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1260257570578 ↔ P 11342318135201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 282, value 2. -/
theorem cell18_meet : iter 282 1260257570578 = iter 282 11342318135201 := by
  decide +kernel
/-- Cell 28 at j = 4173: u = 409824419 + 4173*452984832 = 1890715528355, B = 1089052144332562, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 1089052144332562 = 1 ∧ iter 215 9801469298993057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089052144332562 ↔ P 9801469298993057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 3794254940. -/
theorem cell28_meet : iter 53 1089052144332562 = iter 53 9801469298993057 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4173: [2, 5, 6, 7, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19233298 ≠ iter k 173099681 ∧
    iter k 153835282 ≠ iter k 1384517537 ∧
    iter k 307724050 ≠ iter k 2769516449 ∧
    iter k 615354130 ≠ iter k 5538187169 ∧
    iter k 1230909202 ≠ iter k 11078182817 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ4173
