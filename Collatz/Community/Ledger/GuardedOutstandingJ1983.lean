set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1983.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1983, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1983 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1983.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1983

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










/-- Cell 0 at j = 1983: u = 0 + 1983*2 = 3966, B = 2284498, arrivals 56/72. -/
theorem cell0_arrivals :
    iter 56 2284498 = 1 ∧ iter 72 20560481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2284498 ↔ P 20560481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 71, value 2. -/
theorem cell0_meet : iter 71 2284498 = iter 71 20560481 := by
  decide +kernel
/-- Cell 1 at j = 1983: u = 1 + 1983*4 = 7933, B = 4569490, arrivals 146/119. -/
theorem cell1_arrivals :
    iter 146 4569490 = 1 ∧ iter 119 41125409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4569490 ↔ P 41125409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4569490 ≠ iter k 41125409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1983: u = 7 + 1983*8 = 15871, B = 9141778, arrivals 90/147. -/
theorem cell2_arrivals :
    iter 90 9141778 = 1 ∧ iter 147 82276001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9141778 ↔ P 82276001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9141778 ≠ iter k 82276001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1983: u = 11 + 1983*16 = 31739, B = 18281746, arrivals 186/167. -/
theorem cell3_arrivals :
    iter 186 18281746 = 1 ∧ iter 167 164535713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18281746 ↔ P 164535713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18281746 ≠ iter k 164535713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1983: u = 19 + 1983*32 = 63475, B = 36561682, arrivals 76/176. -/
theorem cell4_arrivals :
    iter 76 36561682 = 1 ∧ iter 176 329055137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36561682 ↔ P 329055137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 175, value 2. -/
theorem cell4_meet : iter 175 36561682 = iter 175 329055137 := by
  decide +kernel
/-- Cell 5 at j = 1983: u = 3 + 1983*64 = 126915, B = 73103122, arrivals 112/150. -/
theorem cell5_arrivals :
    iter 112 73103122 = 1 ∧ iter 150 657928097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73103122 ↔ P 657928097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 73103122 = iter 149 657928097 := by
  decide +kernel
/-- Cell 6 at j = 1983: u = 99 + 1983*128 = 253923, B = 146259730, arrivals 178/62. -/
theorem cell6_arrivals :
    iter 178 146259730 = 1 ∧ iter 62 1316337569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146259730 ↔ P 1316337569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 177, value 2. -/
theorem cell6_meet : iter 177 146259730 = iter 177 1316337569 := by
  decide +kernel
/-- Cell 7 at j = 1983: u = 35 + 1983*256 = 507683, B = 292425490, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 292425490 = 1 ∧ iter 152 2631829409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292425490 ↔ P 2631829409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 65870030. -/
theorem cell7_meet : iter 18 292425490 = iter 18 2631829409 := by
  decide +kernel
/-- Cell 8 at j = 1983: u = 419 + 1983*512 = 1015715, B = 585051922, arrivals 161/180. -/
theorem cell8_arrivals :
    iter 161 585051922 = 1 ∧ iter 180 5265467297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585051922 ↔ P 5265467297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 585051922 ≠ iter k 5265467297 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1983: u = 675 + 1983*1024 = 2031267, B = 1170009874, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1170009874 = 1 ∧ iter 127 10530088865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170009874 ↔ P 10530088865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 115949. -/
theorem cell9_meet : iter 45 1170009874 = iter 45 10530088865 := by
  decide +kernel
/-- Cell 10 at j = 1983: u = 163 + 1983*2048 = 4061347, B = 2339335954, arrivals 201/193. -/
theorem cell10_arrivals :
    iter 201 2339335954 = 1 ∧ iter 193 21054023585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2339335954 ↔ P 21054023585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 2339335954 = iter 200 21054023585 := by
  decide +kernel
/-- Cell 11 at j = 1983: u = 1187 + 1983*4096 = 8123555, B = 4679167762, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4679167762 = 1 ∧ iter 156 42112509857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4679167762 ↔ P 42112509857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 20. -/
theorem cell11_meet : iter 150 4679167762 = iter 150 42112509857 := by
  decide +kernel
/-- Cell 12 at j = 1983: u = 7331 + 1983*8192 = 16252067, B = 9361190674, arrivals 73/168. -/
theorem cell12_arrivals :
    iter 73 9361190674 = 1 ∧ iter 168 84250716065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9361190674 ↔ P 84250716065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9361190674 ≠ iter k 84250716065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1983: u = 3235 + 1983*16384 = 32492707, B = 18715799314, arrivals 242/139. -/
theorem cell13_arrivals :
    iter 242 18715799314 = 1 ∧ iter 139 168442193825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18715799314 ↔ P 168442193825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18715799314 ≠ iter k 168442193825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1983: u = 11427 + 1983*32768 = 64990371, B = 37434453778, arrivals 178/346. -/
theorem cell14_arrivals :
    iter 178 37434453778 = 1 ∧ iter 346 336910084001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37434453778 ↔ P 336910084001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 345, value 2. -/
theorem cell14_meet : iter 345 37434453778 = iter 345 336910084001 := by
  decide +kernel
/-- Cell 16 at j = 1983: u = 27811 + 1983*131072 = 259943587, B = 149727506194, arrivals 245/188. -/
theorem cell16_arrivals :
    iter 245 149727506194 = 1 ∧ iter 188 1347547555745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149727506194 ↔ P 1347547555745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 149727506194 ≠ iter k 1347547555745 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1983: u = 224419 + 1983*262144 = 520055971, B = 299552239378, arrivals 189/189. -/
theorem cell17_arrivals :
    iter 189 299552239378 = 1 ∧ iter 189 2695970154401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299552239378 ↔ P 2695970154401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 39, value 70366196. -/
theorem cell17_meet : iter 39 299552239378 = iter 39 2695970154401 := by
  decide +kernel
/-- Cell 18 at j = 1983: u = 93347 + 1983*524288 = 1039756451, B = 598899715858, arrivals 239/125. -/
theorem cell18_arrivals :
    iter 239 598899715858 = 1 ∧ iter 125 5390097442721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598899715858 ↔ P 5390097442721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 238, value 2. -/
theorem cell18_meet : iter 238 598899715858 = iter 238 5390097442721 := by
  decide +kernel
/-- Cell 28 at j = 1983: u = 409824419 + 1983*452984832 = 898678746275, B = 517638957854482, arrivals 233/233. -/
theorem cell28_arrivals :
    iter 233 517638957854482 = 1 ∧ iter 233 4658750620690337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517638957854482 ↔ P 4658750620690337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 211, value 533. -/
theorem cell28_meet : iter 211 517638957854482 = iter 211 4658750620690337 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1983: [1, 2, 3, 8, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4569490 ≠ iter k 41125409 ∧
    iter k 9141778 ≠ iter k 82276001 ∧
    iter k 18281746 ≠ iter k 164535713 ∧
    iter k 585051922 ≠ iter k 5265467297 ∧
    iter k 9361190674 ≠ iter k 84250716065 ∧
    iter k 18715799314 ≠ iter k 168442193825 ∧
    iter k 149727506194 ≠ iter k 1347547555745 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1983
