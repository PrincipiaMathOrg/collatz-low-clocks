set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 224.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 224, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 224 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 224.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ224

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










/-- Cell 0 at j = 224: u = 0 + 224*2 = 448, B = 258130, arrivals 61/88. -/
theorem cell0_arrivals :
    iter 61 258130 = 1 ∧ iter 88 2323169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258130 ↔ P 2323169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 258130 ≠ iter k 2323169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 224: u = 1 + 224*4 = 897, B = 516754, arrivals 127/70. -/
theorem cell1_arrivals :
    iter 127 516754 = 1 ∧ iter 70 4650785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516754 ↔ P 4650785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 516754 ≠ iter k 4650785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 224: u = 7 + 224*8 = 1799, B = 1036306, arrivals 109/82. -/
theorem cell2_arrivals :
    iter 109 1036306 = 1 ∧ iter 82 9326753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036306 ↔ P 9326753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1036306 ≠ iter k 9326753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 224: u = 11 + 224*16 = 3595, B = 2070802, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 2070802 = 1 ∧ iter 91 18637217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2070802 ↔ P 18637217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 196787. -/
theorem cell3_meet : iter 24 2070802 = iter 24 18637217 := by
  decide +kernel
/-- Cell 4 at j = 224: u = 19 + 224*32 = 7187, B = 4139794, arrivals 130/92. -/
theorem cell4_arrivals :
    iter 130 4139794 = 1 ∧ iter 92 37258145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4139794 ↔ P 37258145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 4139794 = iter 129 37258145 := by
  decide +kernel
/-- Cell 5 at j = 224: u = 3 + 224*64 = 14339, B = 8259346, arrivals 123/93. -/
theorem cell5_arrivals :
    iter 123 8259346 = 1 ∧ iter 93 74334113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8259346 ↔ P 74334113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 122, value 2. -/
theorem cell5_meet : iter 122 8259346 = iter 122 74334113 := by
  decide +kernel
/-- Cell 6 at j = 224: u = 99 + 224*128 = 28771, B = 16572178, arrivals 178/254. -/
theorem cell6_arrivals :
    iter 178 16572178 = 1 ∧ iter 254 149149601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16572178 ↔ P 149149601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 253, value 2. -/
theorem cell6_meet : iter 253 16572178 = iter 253 149149601 := by
  decide +kernel
/-- Cell 7 at j = 224: u = 35 + 224*256 = 57379, B = 33050386, arrivals 76/76. -/
theorem cell7_arrivals :
    iter 76 33050386 = 1 ∧ iter 76 297453473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33050386 ↔ P 297453473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3308771. -/
theorem cell7_meet : iter 16 33050386 = iter 16 297453473 := by
  decide +kernel
/-- Cell 8 at j = 224: u = 419 + 224*512 = 115107, B = 66301714, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 66301714 = 1 ∧ iter 126 596715425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66301714 ↔ P 596715425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 4978244. -/
theorem cell8_meet : iter 18 66301714 = iter 18 596715425 := by
  decide +kernel
/-- Cell 9 at j = 224: u = 675 + 224*1024 = 230051, B = 132509458, arrivals 257/97. -/
theorem cell9_arrivals :
    iter 257 132509458 = 1 ∧ iter 97 1192585121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132509458 ↔ P 1192585121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 256, value 2. -/
theorem cell9_meet : iter 256 132509458 = iter 256 1192585121 := by
  decide +kernel
/-- Cell 10 at j = 224: u = 163 + 224*2048 = 458915, B = 264335122, arrivals 71/117. -/
theorem cell10_arrivals :
    iter 71 264335122 = 1 ∧ iter 117 2379016097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264335122 ↔ P 2379016097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 116, value 2. -/
theorem cell10_meet : iter 116 264335122 = iter 116 2379016097 := by
  decide +kernel
/-- Cell 11 at j = 224: u = 1187 + 224*4096 = 918691, B = 529166098, arrivals 83/118. -/
theorem cell11_arrivals :
    iter 83 529166098 = 1 ∧ iter 118 4762494881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529166098 ↔ P 4762494881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 529166098 ≠ iter k 4762494881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 224: u = 7331 + 224*8192 = 1842339, B = 1061187346, arrivals 92/176. -/
theorem cell12_arrivals :
    iter 92 1061187346 = 1 ∧ iter 176 9550686113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061187346 ↔ P 9550686113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 1061187346 = iter 175 9550686113 := by
  decide +kernel
/-- Cell 13 at j = 224: u = 3235 + 224*16384 = 3673251, B = 2115792658, arrivals 139/185. -/
theorem cell13_arrivals :
    iter 139 2115792658 = 1 ∧ iter 185 19042133921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2115792658 ↔ P 19042133921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 2115792658 = iter 184 19042133921 := by
  decide +kernel
/-- Cell 14 at j = 224: u = 11427 + 224*32768 = 7351459, B = 4234440466, arrivals 178/132. -/
theorem cell14_arrivals :
    iter 178 4234440466 = 1 ∧ iter 132 38109964193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4234440466 ↔ P 38109964193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 4234440466 = iter 177 38109964193 := by
  decide +kernel
/-- Cell 16 at j = 224: u = 27811 + 224*131072 = 29387939, B = 16927452946, arrivals 153/153. -/
theorem cell16_arrivals :
    iter 153 16927452946 = 1 ∧ iter 153 152347076513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16927452946 ↔ P 152347076513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 28661951. -/
theorem cell16_meet : iter 52 16927452946 = iter 52 152347076513 := by
  decide +kernel
/-- Cell 17 at j = 224: u = 224419 + 224*262144 = 58944675, B = 33952132882, arrivals 97/227. -/
theorem cell17_arrivals :
    iter 97 33952132882 = 1 ∧ iter 227 305569195937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33952132882 ↔ P 305569195937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 33952132882 = iter 226 305569195937 := by
  decide +kernel
/-- Cell 18 at j = 224: u = 93347 + 224*524288 = 117533859, B = 67699502866, arrivals 152/125. -/
theorem cell18_arrivals :
    iter 152 67699502866 = 1 ∧ iter 125 609295525793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67699502866 ↔ P 609295525793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 67699502866 ≠ iter k 609295525793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 224: u = 409824419 + 224*452984832 = 101878426787, B = 58681973829394, arrivals 195/206. -/
theorem cell28_arrivals :
    iter 195 58681973829394 = 1 ∧ iter 206 528137764464545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58681973829394 ↔ P 528137764464545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 58681973829394 ≠ iter k 528137764464545 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 224: [0, 1, 2, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 258130 ≠ iter k 2323169 ∧
    iter k 516754 ≠ iter k 4650785 ∧
    iter k 1036306 ≠ iter k 9326753 ∧
    iter k 529166098 ≠ iter k 4762494881 ∧
    iter k 67699502866 ≠ iter k 609295525793 ∧
    iter k 58681973829394 ≠ iter k 528137764464545 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ224
