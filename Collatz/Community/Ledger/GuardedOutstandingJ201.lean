set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 201.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 201, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 201 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 201.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ201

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










/-- Cell 0 at j = 201: u = 0 + 201*2 = 402, B = 231634, arrivals 110/137. -/
theorem cell0_arrivals :
    iter 110 231634 = 1 ∧ iter 137 2084705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231634 ↔ P 2084705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 231634 ≠ iter k 2084705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 201: u = 1 + 201*4 = 805, B = 463762, arrivals 130/149. -/
theorem cell1_arrivals :
    iter 130 463762 = 1 ∧ iter 149 4173857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463762 ↔ P 4173857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 463762 ≠ iter k 4173857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 201: u = 7 + 201*8 = 1615, B = 930322, arrivals 112/150. -/
theorem cell2_arrivals :
    iter 112 930322 = 1 ∧ iter 150 8372897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930322 ↔ P 8372897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 930322 = iter 149 8372897 := by
  decide +kernel
/-- Cell 3 at j = 201: u = 11 + 201*16 = 3227, B = 1858834, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 1858834 = 1 ∧ iter 132 16729505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1858834 ↔ P 16729505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 125. -/
theorem cell3_meet : iter 63 1858834 = iter 63 16729505 := by
  decide +kernel
/-- Cell 4 at j = 201: u = 19 + 201*32 = 6451, B = 3715858, arrivals 95/217. -/
theorem cell4_arrivals :
    iter 95 3715858 = 1 ∧ iter 217 33442721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3715858 ↔ P 33442721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 216, value 2. -/
theorem cell4_meet : iter 216 3715858 = iter 216 33442721 := by
  decide +kernel
/-- Cell 5 at j = 201: u = 3 + 201*64 = 12867, B = 7411474, arrivals 61/61. -/
theorem cell5_arrivals :
    iter 61 7411474 = 1 ∧ iter 61 66703265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7411474 ↔ P 66703265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 1878149. -/
theorem cell5_meet : iter 21 7411474 = iter 21 66703265 := by
  decide +kernel
/-- Cell 6 at j = 201: u = 99 + 201*128 = 25827, B = 14876434, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 14876434 = 1 ∧ iter 127 133887905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14876434 ↔ P 133887905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 2513234. -/
theorem cell6_meet : iter 20 14876434 = iter 20 133887905 := by
  decide +kernel
/-- Cell 7 at j = 201: u = 35 + 201*256 = 51491, B = 29658898, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 29658898 = 1 ∧ iter 98 266930081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29658898 ↔ P 266930081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 4453859. -/
theorem cell7_meet : iter 17 29658898 = iter 17 266930081 := by
  decide +kernel
/-- Cell 8 at j = 201: u = 419 + 201*512 = 103331, B = 59518738, arrivals 80/80. -/
theorem cell8_arrivals :
    iter 80 59518738 = 1 ∧ iter 80 535668641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59518738 ↔ P 535668641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 3351710. -/
theorem cell8_meet : iter 20 59518738 = iter 20 535668641 := by
  decide +kernel
/-- Cell 9 at j = 201: u = 675 + 201*1024 = 206499, B = 118943506, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 118943506 = 1 ∧ iter 138 1070491553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118943506 ↔ P 1070491553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 3349064. -/
theorem cell9_meet : iter 21 118943506 = iter 21 1070491553 := by
  decide +kernel
/-- Cell 10 at j = 201: u = 163 + 201*2048 = 411811, B = 237203218, arrivals 85/147. -/
theorem cell10_arrivals :
    iter 85 237203218 = 1 ∧ iter 147 2134828961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237203218 ↔ P 2134828961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 237203218 = iter 146 2134828961 := by
  decide +kernel
/-- Cell 11 at j = 201: u = 1187 + 201*4096 = 824483, B = 474902290, arrivals 148/148. -/
theorem cell11_arrivals :
    iter 148 474902290 = 1 ∧ iter 148 4274120609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474902290 ↔ P 4274120609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 669341. -/
theorem cell11_meet : iter 38 474902290 = iter 38 4274120609 := by
  decide +kernel
/-- Cell 12 at j = 201: u = 7331 + 201*8192 = 1653923, B = 952659730, arrivals 133/106. -/
theorem cell12_arrivals :
    iter 133 952659730 = 1 ∧ iter 106 8573937569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952659730 ↔ P 8573937569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 952659730 ≠ iter k 8573937569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 201: u = 3235 + 201*16384 = 3296419, B = 1898737426, arrivals 199/131. -/
theorem cell13_arrivals :
    iter 199 1898737426 = 1 ∧ iter 131 17088636833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1898737426 ↔ P 17088636833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 198, value 2. -/
theorem cell13_meet : iter 198 1898737426 = iter 198 17088636833 := by
  decide +kernel
/-- Cell 14 at j = 201: u = 11427 + 201*32768 = 6597795, B = 3800330002, arrivals 208/208. -/
theorem cell14_arrivals :
    iter 208 3800330002 = 1 ∧ iter 208 34202970017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3800330002 ↔ P 34202970017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 217667. -/
theorem cell14_meet : iter 87 3800330002 = iter 87 34202970017 := by
  decide +kernel
/-- Cell 16 at j = 201: u = 27811 + 201*131072 = 26373283, B = 15191011090, arrivals 88/210. -/
theorem cell16_arrivals :
    iter 88 15191011090 = 1 ∧ iter 210 136719099809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15191011090 ↔ P 136719099809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 209, value 2. -/
theorem cell16_meet : iter 209 15191011090 = iter 209 136719099809 := by
  decide +kernel
/-- Cell 17 at j = 201: u = 224419 + 201*262144 = 52915363, B = 30479249170, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 30479249170 = 1 ∧ iter 173 274313242529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30479249170 ↔ P 274313242529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 49, value 15291308. -/
theorem cell17_meet : iter 49 30479249170 = iter 49 274313242529 := by
  decide +kernel
/-- Cell 18 at j = 201: u = 93347 + 201*524288 = 105475235, B = 60753735442, arrivals 231/155. -/
theorem cell18_arrivals :
    iter 231 60753735442 = 1 ∧ iter 155 546783618977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60753735442 ↔ P 546783618977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 230, value 2. -/
theorem cell18_meet : iter 230 60753735442 = iter 230 546783618977 := by
  decide +kernel
/-- Cell 28 at j = 201: u = 409824419 + 201*452984832 = 91459775651, B = 52680830775058, arrivals 163/144. -/
theorem cell28_arrivals :
    iter 163 52680830775058 = 1 ∧ iter 144 474127476975521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52680830775058 ↔ P 474127476975521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 52680830775058 ≠ iter k 474127476975521 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 201: [0, 1, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 231634 ≠ iter k 2084705 ∧
    iter k 463762 ≠ iter k 4173857 ∧
    iter k 952659730 ≠ iter k 8573937569 ∧
    iter k 52680830775058 ≠ iter k 474127476975521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ201
