set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 583.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 583, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 583 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 583.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ583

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










/-- Cell 0 at j = 583: u = 0 + 583*2 = 1166, B = 671698, arrivals 64/121. -/
theorem cell0_arrivals :
    iter 64 671698 = 1 ∧ iter 121 6045281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671698 ↔ P 6045281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 671698 ≠ iter k 6045281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 583: u = 1 + 583*4 = 2333, B = 1343890, arrivals 103/92. -/
theorem cell1_arrivals :
    iter 103 1343890 = 1 ∧ iter 92 12095009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1343890 ↔ P 12095009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1343890 ≠ iter k 12095009 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 583: u = 7 + 583*8 = 4671, B = 2690578, arrivals 66/85. -/
theorem cell2_arrivals :
    iter 66 2690578 = 1 ∧ iter 85 24215201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2690578 ↔ P 24215201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2690578 ≠ iter k 24215201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 583: u = 11 + 583*16 = 9339, B = 5379346, arrivals 94/132. -/
theorem cell3_arrivals :
    iter 94 5379346 = 1 ∧ iter 132 48414113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5379346 ↔ P 48414113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 2. -/
theorem cell3_meet : iter 131 5379346 = iter 131 48414113 := by
  decide +kernel
/-- Cell 4 at j = 583: u = 19 + 583*32 = 18675, B = 10756882, arrivals 171/125. -/
theorem cell4_arrivals :
    iter 171 10756882 = 1 ∧ iter 125 96811937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10756882 ↔ P 96811937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 170, value 2. -/
theorem cell4_meet : iter 170 10756882 = iter 170 96811937 := by
  decide +kernel
/-- Cell 5 at j = 583: u = 3 + 583*64 = 37315, B = 21493522, arrivals 99/145. -/
theorem cell5_arrivals :
    iter 99 21493522 = 1 ∧ iter 145 193441697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21493522 ↔ P 193441697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 21493522 = iter 144 193441697 := by
  decide +kernel
/-- Cell 6 at j = 583: u = 99 + 583*128 = 74723, B = 43040530, arrivals 219/97. -/
theorem cell6_arrivals :
    iter 219 43040530 = 1 ∧ iter 97 387364769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43040530 ↔ P 387364769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 218, value 2. -/
theorem cell6_meet : iter 218 43040530 = iter 218 387364769 := by
  decide +kernel
/-- Cell 7 at j = 583: u = 35 + 583*256 = 149283, B = 85987090, arrivals 136/98. -/
theorem cell7_arrivals :
    iter 136 85987090 = 1 ∧ iter 98 773883809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85987090 ↔ P 773883809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 135, value 2. -/
theorem cell7_meet : iter 135 85987090 = iter 135 773883809 := by
  decide +kernel
/-- Cell 8 at j = 583: u = 419 + 583*512 = 298915, B = 172175122, arrivals 156/102. -/
theorem cell8_arrivals :
    iter 156 172175122 = 1 ∧ iter 102 1549576097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172175122 ↔ P 1549576097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 172175122 = iter 155 1549576097 := by
  decide +kernel
/-- Cell 9 at j = 583: u = 675 + 583*1024 = 597667, B = 344256274, arrivals 176/119. -/
theorem cell9_arrivals :
    iter 176 344256274 = 1 ∧ iter 119 3098306465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344256274 ↔ P 3098306465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 344256274 ≠ iter k 3098306465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 583: u = 163 + 583*2048 = 1194147, B = 687828754, arrivals 74/112. -/
theorem cell10_arrivals :
    iter 74 687828754 = 1 ∧ iter 112 6190458785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687828754 ↔ P 6190458785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 111, value 2. -/
theorem cell10_meet : iter 111 687828754 = iter 111 6190458785 := by
  decide +kernel
/-- Cell 11 at j = 583: u = 1187 + 583*4096 = 2389155, B = 1376153362, arrivals 105/178. -/
theorem cell11_arrivals :
    iter 105 1376153362 = 1 ∧ iter 178 12385380257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1376153362 ↔ P 12385380257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1376153362 ≠ iter k 12385380257 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 583: u = 7331 + 583*8192 = 4783267, B = 2755161874, arrivals 106/103. -/
theorem cell12_arrivals :
    iter 106 2755161874 = 1 ∧ iter 103 24796456865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2755161874 ↔ P 24796456865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2755161874 ≠ iter k 24796456865 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 583: u = 3235 + 583*16384 = 9555107, B = 5503741714, arrivals 161/245. -/
theorem cell13_arrivals :
    iter 161 5503741714 = 1 ∧ iter 245 49533675425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5503741714 ↔ P 49533675425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 244, value 2. -/
theorem cell13_meet : iter 244 5503741714 = iter 244 49533675425 := by
  decide +kernel
/-- Cell 14 at j = 583: u = 11427 + 583*32768 = 19115171, B = 11010338578, arrivals 181/227. -/
theorem cell14_arrivals :
    iter 181 11010338578 = 1 ∧ iter 227 99093047201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11010338578 ↔ P 99093047201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 11010338578 = iter 226 99093047201 := by
  decide +kernel
/-- Cell 16 at j = 583: u = 27811 + 583*131072 = 76442787, B = 44031045394, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 44031045394 = 1 ∧ iter 175 396279408545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44031045394 ↔ P 396279408545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 220652687. -/
theorem cell16_meet : iter 33 44031045394 = iter 33 396279408545 := by
  decide +kernel
/-- Cell 17 at j = 583: u = 224419 + 583*262144 = 153054371, B = 88159317778, arrivals 108/230. -/
theorem cell17_arrivals :
    iter 108 88159317778 = 1 ∧ iter 230 793433860001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88159317778 ↔ P 793433860001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 88159317778 = iter 229 793433860001 := by
  decide +kernel
/-- Cell 18 at j = 583: u = 93347 + 583*524288 = 305753251, B = 176113872658, arrivals 147/147. -/
theorem cell18_arrivals :
    iter 147 176113872658 = 1 ∧ iter 147 1585024853921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176113872658 ↔ P 1585024853921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 120, value 209. -/
theorem cell18_meet : iter 120 176113872658 = iter 120 1585024853921 := by
  decide +kernel
/-- Cell 28 at j = 583: u = 409824419 + 583*452984832 = 264499981475, B = 152351989329682, arrivals 182/182. -/
theorem cell28_arrivals :
    iter 182 152351989329682 = 1 ∧ iter 182 1371167903967137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152351989329682 ↔ P 1371167903967137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 176, value 20. -/
theorem cell28_meet : iter 176 152351989329682 = iter 176 1371167903967137 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 583: [0, 1, 2, 9, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 671698 ≠ iter k 6045281 ∧
    iter k 1343890 ≠ iter k 12095009 ∧
    iter k 2690578 ≠ iter k 24215201 ∧
    iter k 344256274 ≠ iter k 3098306465 ∧
    iter k 1376153362 ≠ iter k 12385380257 ∧
    iter k 2755161874 ≠ iter k 24796456865 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ583
