set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 610.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 610, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 610 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 610.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ610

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










/-- Cell 0 at j = 610: u = 0 + 610*2 = 1220, B = 702802, arrivals 118/118. -/
theorem cell0_arrivals :
    iter 118 702802 = 1 ∧ iter 118 6325217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702802 ↔ P 6325217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 76, value 1019. -/
theorem cell0_meet : iter 76 702802 = iter 76 6325217 := by
  decide +kernel
/-- Cell 1 at j = 610: u = 1 + 610*4 = 2441, B = 1406098, arrivals 87/73. -/
theorem cell1_arrivals :
    iter 87 1406098 = 1 ∧ iter 73 12654881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1406098 ↔ P 12654881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 86, value 2. -/
theorem cell1_meet : iter 86 1406098 = iter 86 12654881 := by
  decide +kernel
/-- Cell 2 at j = 610: u = 7 + 610*8 = 4887, B = 2814994, arrivals 120/215. -/
theorem cell2_arrivals :
    iter 120 2814994 = 1 ∧ iter 215 25334945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2814994 ↔ P 25334945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2814994 ≠ iter k 25334945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 610: u = 11 + 610*16 = 9771, B = 5628178, arrivals 121/132. -/
theorem cell3_arrivals :
    iter 121 5628178 = 1 ∧ iter 132 50653601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5628178 ↔ P 50653601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5628178 ≠ iter k 50653601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 610: u = 19 + 610*32 = 19539, B = 11254546, arrivals 106/114. -/
theorem cell4_arrivals :
    iter 106 11254546 = 1 ∧ iter 114 101290913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11254546 ↔ P 101290913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 11254546 = iter 113 101290913 := by
  decide +kernel
/-- Cell 5 at j = 610: u = 3 + 610*64 = 39043, B = 22488850, arrivals 77/145. -/
theorem cell5_arrivals :
    iter 77 22488850 = 1 ∧ iter 145 202399649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22488850 ↔ P 202399649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 22488850 = iter 144 202399649 := by
  decide +kernel
/-- Cell 6 at j = 610: u = 99 + 610*128 = 78179, B = 45031186, arrivals 181/124. -/
theorem cell6_arrivals :
    iter 181 45031186 = 1 ∧ iter 124 405280673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45031186 ↔ P 405280673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 45031186 ≠ iter k 405280673 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 610: u = 35 + 610*256 = 156195, B = 89968402, arrivals 82/109. -/
theorem cell7_arrivals :
    iter 82 89968402 = 1 ∧ iter 109 809715617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89968402 ↔ P 809715617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 89968402 ≠ iter k 809715617 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 610: u = 419 + 610*512 = 312739, B = 180137746, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 180137746 = 1 ∧ iter 94 1621239713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180137746 ↔ P 1621239713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 9629057. -/
theorem cell8_meet : iter 28 180137746 = iter 28 1621239713 := by
  decide +kernel
/-- Cell 9 at j = 610: u = 675 + 610*1024 = 625315, B = 360181522, arrivals 81/222. -/
theorem cell9_arrivals :
    iter 81 360181522 = 1 ∧ iter 222 3241633697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360181522 ↔ P 3241633697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 360181522 ≠ iter k 3241633697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 610: u = 163 + 610*2048 = 1249443, B = 719679250, arrivals 128/185. -/
theorem cell10_arrivals :
    iter 128 719679250 = 1 ∧ iter 185 6477113249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719679250 ↔ P 6477113249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 719679250 ≠ iter k 6477113249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 610: u = 1187 + 610*4096 = 2499747, B = 1439854354, arrivals 151/186. -/
theorem cell11_arrivals :
    iter 151 1439854354 = 1 ∧ iter 186 12958689185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1439854354 ↔ P 12958689185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1439854354 ≠ iter k 12958689185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 610: u = 7331 + 610*8192 = 5004451, B = 2882563858, arrivals 103/152. -/
theorem cell12_arrivals :
    iter 103 2882563858 = 1 ∧ iter 152 25943074721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2882563858 ↔ P 25943074721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2882563858 ≠ iter k 25943074721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 610: u = 3235 + 610*16384 = 9997475, B = 5758545682, arrivals 131/188. -/
theorem cell13_arrivals :
    iter 131 5758545682 = 1 ∧ iter 188 51826911137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5758545682 ↔ P 51826911137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5758545682 ≠ iter k 51826911137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 610: u = 11427 + 610*32768 = 19999907, B = 11519946514, arrivals 116/132. -/
theorem cell14_arrivals :
    iter 116 11519946514 = 1 ∧ iter 132 103679518625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11519946514 ↔ P 103679518625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 131, value 2. -/
theorem cell14_meet : iter 131 11519946514 = iter 131 103679518625 := by
  decide +kernel
/-- Cell 16 at j = 610: u = 27811 + 610*131072 = 79981731, B = 46069477138, arrivals 210/88. -/
theorem cell16_arrivals :
    iter 210 46069477138 = 1 ∧ iter 88 414625294241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46069477138 ↔ P 414625294241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 209, value 2. -/
theorem cell16_meet : iter 209 46069477138 = iter 209 414625294241 := by
  decide +kernel
/-- Cell 17 at j = 610: u = 224419 + 610*262144 = 160132259, B = 92236181266, arrivals 103/219. -/
theorem cell17_arrivals :
    iter 103 92236181266 = 1 ∧ iter 219 830125631393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92236181266 ↔ P 830125631393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 218, value 2. -/
theorem cell17_meet : iter 218 92236181266 = iter 218 830125631393 := by
  decide +kernel
/-- Cell 18 at j = 610: u = 93347 + 610*524288 = 319909027, B = 184267599634, arrivals 231/193. -/
theorem cell18_arrivals :
    iter 231 184267599634 = 1 ∧ iter 193 1658408396705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184267599634 ↔ P 1658408396705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 230, value 2. -/
theorem cell18_meet : iter 230 184267599634 = iter 230 1658408396705 := by
  decide +kernel
/-- Cell 28 at j = 610: u = 409824419 + 610*452984832 = 276730571939, B = 159396809436946, arrivals 179/217. -/
theorem cell28_arrivals :
    iter 179 159396809436946 = 1 ∧ iter 217 1434571284932513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159396809436946 ↔ P 1434571284932513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 216, value 2. -/
theorem cell28_meet : iter 216 159396809436946 = iter 216 1434571284932513 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 610: [2, 3, 6, 7, 9, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2814994 ≠ iter k 25334945 ∧
    iter k 5628178 ≠ iter k 50653601 ∧
    iter k 45031186 ≠ iter k 405280673 ∧
    iter k 89968402 ≠ iter k 809715617 ∧
    iter k 360181522 ≠ iter k 3241633697 ∧
    iter k 719679250 ≠ iter k 6477113249 ∧
    iter k 1439854354 ≠ iter k 12958689185 ∧
    iter k 2882563858 ≠ iter k 25943074721 ∧
    iter k 5758545682 ≠ iter k 51826911137 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ610
