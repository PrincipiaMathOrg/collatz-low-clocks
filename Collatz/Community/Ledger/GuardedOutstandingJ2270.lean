set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2270.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2270, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2270 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2270.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2270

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










/-- Cell 0 at j = 2270: u = 0 + 2270*2 = 4540, B = 2615122, arrivals 69/123. -/
theorem cell0_arrivals :
    iter 69 2615122 = 1 ∧ iter 123 23536097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2615122 ↔ P 23536097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2615122 = iter 122 23536097 := by
  decide +kernel
/-- Cell 1 at j = 2270: u = 1 + 2270*4 = 9081, B = 5230738, arrivals 105/124. -/
theorem cell1_arrivals :
    iter 105 5230738 = 1 ∧ iter 124 47076641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5230738 ↔ P 47076641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5230738 ≠ iter k 47076641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2270: u = 7 + 2270*8 = 18167, B = 10464274, arrivals 106/133. -/
theorem cell2_arrivals :
    iter 106 10464274 = 1 ∧ iter 133 94178465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10464274 ↔ P 94178465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10464274 ≠ iter k 94178465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2270: u = 11 + 2270*16 = 36331, B = 20926738, arrivals 172/134. -/
theorem cell3_arrivals :
    iter 172 20926738 = 1 ∧ iter 134 188340641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20926738 ↔ P 188340641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 20926738 = iter 171 188340641 := by
  decide +kernel
/-- Cell 4 at j = 2270: u = 19 + 2270*32 = 72659, B = 41851666, arrivals 62/249. -/
theorem cell4_arrivals :
    iter 62 41851666 = 1 ∧ iter 249 376664993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41851666 ↔ P 376664993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41851666 ≠ iter k 376664993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2270: u = 3 + 2270*64 = 145283, B = 83683090, arrivals 185/185. -/
theorem cell5_arrivals :
    iter 185 83683090 = 1 ∧ iter 185 753147809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83683090 ↔ P 753147809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 5301551. -/
theorem cell5_meet : iter 23 83683090 = iter 23 753147809 := by
  decide +kernel
/-- Cell 6 at j = 2270: u = 99 + 2270*128 = 290659, B = 167419666, arrivals 110/278. -/
theorem cell6_arrivals :
    iter 110 167419666 = 1 ∧ iter 278 1506776993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167419666 ↔ P 1506776993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 277, value 2. -/
theorem cell6_meet : iter 277 167419666 = iter 277 1506776993 := by
  decide +kernel
/-- Cell 7 at j = 2270: u = 35 + 2270*256 = 581155, B = 334745362, arrivals 138/73. -/
theorem cell7_arrivals :
    iter 138 334745362 = 1 ∧ iter 73 3012708257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334745362 ↔ P 3012708257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 334745362 ≠ iter k 3012708257 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2270: u = 419 + 2270*512 = 1162659, B = 669691666, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 669691666 = 1 ∧ iter 131 6027224993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669691666 ↔ P 6027224993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 75425384. -/
theorem cell8_meet : iter 19 669691666 = iter 19 6027224993 := by
  decide +kernel
/-- Cell 9 at j = 2270: u = 675 + 2270*1024 = 2325155, B = 1339289362, arrivals 113/113. -/
theorem cell9_arrivals :
    iter 113 1339289362 = 1 ∧ iter 113 12053604257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1339289362 ↔ P 12053604257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 98, value 38. -/
theorem cell9_meet : iter 98 1339289362 = iter 98 12053604257 := by
  decide +kernel
/-- Cell 10 at j = 2270: u = 163 + 2270*2048 = 4649123, B = 2677894930, arrivals 114/209. -/
theorem cell10_arrivals :
    iter 114 2677894930 = 1 ∧ iter 209 24101054369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2677894930 ↔ P 24101054369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2677894930 ≠ iter k 24101054369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2270: u = 1187 + 2270*4096 = 9299107, B = 5356285714, arrivals 118/115. -/
theorem cell11_arrivals :
    iter 118 5356285714 = 1 ∧ iter 115 48206571425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5356285714 ↔ P 48206571425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5356285714 ≠ iter k 48206571425 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2270: u = 7331 + 2270*8192 = 18603171, B = 10715426578, arrivals 143/116. -/
theorem cell12_arrivals :
    iter 143 10715426578 = 1 ∧ iter 116 96438839201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10715426578 ↔ P 96438839201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10715426578 ≠ iter k 96438839201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2270: u = 3235 + 2270*16384 = 37194915, B = 21424271122, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 21424271122 = 1 ∧ iter 182 192818440097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21424271122 ↔ P 192818440097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 7013. -/
theorem cell13_meet : iter 142 21424271122 = iter 142 192818440097 := by
  decide +kernel
/-- Cell 14 at j = 2270: u = 11427 + 2270*32768 = 74394787, B = 42851397394, arrivals 137/194. -/
theorem cell14_arrivals :
    iter 137 42851397394 = 1 ∧ iter 194 385662576545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42851397394 ↔ P 385662576545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42851397394 ≠ iter k 385662576545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2270: u = 27811 + 2270*131072 = 297561251, B = 171395280658, arrivals 288/288. -/
theorem cell16_arrivals :
    iter 288 171395280658 = 1 ∧ iter 288 1542557525921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171395280658 ↔ P 1542557525921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 99, value 5241503. -/
theorem cell16_meet : iter 99 171395280658 = iter 99 1542557525921 := by
  decide +kernel
/-- Cell 17 at j = 2270: u = 224419 + 2270*262144 = 595291299, B = 342887788306, arrivals 140/224. -/
theorem cell17_arrivals :
    iter 140 342887788306 = 1 ∧ iter 224 3085990094753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342887788306 ↔ P 3085990094753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 342887788306 = iter 223 3085990094753 := by
  decide +kernel
/-- Cell 18 at j = 2270: u = 93347 + 2270*524288 = 1190227107, B = 685570813714, arrivals 125/187. -/
theorem cell18_arrivals :
    iter 125 685570813714 = 1 ∧ iter 187 6170137323425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685570813714 ↔ P 6170137323425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 685570813714 = iter 186 6170137323425 := by
  decide +kernel
/-- Cell 28 at j = 2270: u = 409824419 + 2270*452984832 = 1028685393059, B = 592522786402066, arrivals 222/192. -/
theorem cell28_arrivals :
    iter 222 592522786402066 = 1 ∧ iter 192 5332705077618593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592522786402066 ↔ P 5332705077618593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 221, value 2. -/
theorem cell28_meet : iter 221 592522786402066 = iter 221 5332705077618593 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2270: [1, 2, 4, 7, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5230738 ≠ iter k 47076641 ∧
    iter k 10464274 ≠ iter k 94178465 ∧
    iter k 41851666 ≠ iter k 376664993 ∧
    iter k 334745362 ≠ iter k 3012708257 ∧
    iter k 2677894930 ≠ iter k 24101054369 ∧
    iter k 5356285714 ≠ iter k 48206571425 ∧
    iter k 10715426578 ≠ iter k 96438839201 ∧
    iter k 42851397394 ≠ iter k 385662576545 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2270
