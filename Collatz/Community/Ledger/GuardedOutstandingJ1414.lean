set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1414.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1414, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1414 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1414.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1414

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










/-- Cell 0 at j = 1414: u = 0 + 1414*2 = 2828, B = 1629010, arrivals 70/154. -/
theorem cell0_arrivals :
    iter 70 1629010 = 1 ∧ iter 154 14661089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1629010 ↔ P 14661089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1629010 = iter 153 14661089 := by
  decide +kernel
/-- Cell 1 at j = 1414: u = 1 + 1414*4 = 5657, B = 3258514, arrivals 155/71. -/
theorem cell1_arrivals :
    iter 155 3258514 = 1 ∧ iter 71 29326625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3258514 ↔ P 29326625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 3258514 = iter 154 29326625 := by
  decide +kernel
/-- Cell 2 at j = 1414: u = 7 + 1414*8 = 11319, B = 6519826, arrivals 156/202. -/
theorem cell2_arrivals :
    iter 156 6519826 = 1 ∧ iter 202 58678433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6519826 ↔ P 58678433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 201, value 2. -/
theorem cell2_meet : iter 201 6519826 = iter 201 58678433 := by
  decide +kernel
/-- Cell 3 at j = 1414: u = 11 + 1414*16 = 22635, B = 13037842, arrivals 130/203. -/
theorem cell3_arrivals :
    iter 130 13037842 = 1 ∧ iter 203 117340577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13037842 ↔ P 117340577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13037842 ≠ iter k 117340577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1414: u = 19 + 1414*32 = 45267, B = 26073874, arrivals 112/82. -/
theorem cell4_arrivals :
    iter 112 26073874 = 1 ∧ iter 82 234664865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26073874 ↔ P 234664865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 26073874 = iter 111 234664865 := by
  decide +kernel
/-- Cell 5 at j = 1414: u = 3 + 1414*64 = 90499, B = 52127506, arrivals 159/75. -/
theorem cell5_arrivals :
    iter 159 52127506 = 1 ∧ iter 75 469147553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52127506 ↔ P 469147553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 52127506 = iter 158 469147553 := by
  decide +kernel
/-- Cell 6 at j = 1414: u = 99 + 1414*128 = 181091, B = 104308498, arrivals 141/160. -/
theorem cell6_arrivals :
    iter 141 104308498 = 1 ∧ iter 160 938776481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104308498 ↔ P 938776481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 104308498 ≠ iter k 938776481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1414: u = 35 + 1414*256 = 362019, B = 208523026, arrivals 123/85. -/
theorem cell7_arrivals :
    iter 123 208523026 = 1 ∧ iter 85 1876707233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208523026 ↔ P 1876707233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 122, value 2. -/
theorem cell7_meet : iter 122 208523026 = iter 122 1876707233 := by
  decide +kernel
/-- Cell 8 at j = 1414: u = 419 + 1414*512 = 724387, B = 417246994, arrivals 78/78. -/
theorem cell8_arrivals :
    iter 78 417246994 = 1 ∧ iter 78 3755222945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417246994 ↔ P 3755222945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 6608432. -/
theorem cell8_meet : iter 25 417246994 = iter 25 3755222945 := by
  decide +kernel
/-- Cell 9 at j = 1414: u = 675 + 1414*1024 = 1448611, B = 834400018, arrivals 87/136. -/
theorem cell9_arrivals :
    iter 87 834400018 = 1 ∧ iter 136 7509600161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834400018 ↔ P 7509600161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 834400018 ≠ iter k 7509600161 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1414: u = 163 + 1414*2048 = 2896035, B = 1668116242, arrivals 183/156. -/
theorem cell10_arrivals :
    iter 183 1668116242 = 1 ∧ iter 156 15013046177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1668116242 ↔ P 15013046177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1668116242 ≠ iter k 15013046177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1414: u = 1187 + 1414*4096 = 5792931, B = 3336728338, arrivals 165/127. -/
theorem cell11_arrivals :
    iter 165 3336728338 = 1 ∧ iter 127 30030555041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3336728338 ↔ P 30030555041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 3336728338 = iter 164 30030555041 := by
  decide +kernel
/-- Cell 12 at j = 1414: u = 7331 + 1414*8192 = 11590819, B = 6676311826, arrivals 155/212. -/
theorem cell12_arrivals :
    iter 155 6676311826 = 1 ∧ iter 212 60086806433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6676311826 ↔ P 60086806433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6676311826 ≠ iter k 60086806433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1414: u = 3235 + 1414*16384 = 23170211, B = 13346041618, arrivals 159/178. -/
theorem cell13_arrivals :
    iter 159 13346041618 = 1 ∧ iter 178 120114374561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13346041618 ↔ P 120114374561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13346041618 ≠ iter k 120114374561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1414: u = 11427 + 1414*32768 = 46345379, B = 26694938386, arrivals 130/187. -/
theorem cell14_arrivals :
    iter 130 26694938386 = 1 ∧ iter 187 240254445473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26694938386 ↔ P 240254445473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26694938386 ≠ iter k 240254445473 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1414: u = 27811 + 1414*131072 = 185363619, B = 106769444626, arrivals 216/216. -/
theorem cell16_arrivals :
    iter 216 106769444626 = 1 ∧ iter 216 960925001633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106769444626 ↔ P 960925001633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 76, value 1908866. -/
theorem cell16_meet : iter 76 106769444626 = iter 76 960925001633 := by
  decide +kernel
/-- Cell 17 at j = 1414: u = 224419 + 1414*262144 = 370896035, B = 213636116242, arrivals 163/320. -/
theorem cell17_arrivals :
    iter 163 213636116242 = 1 ∧ iter 320 1922725046177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213636116242 ↔ P 1922725046177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 213636116242 ≠ iter k 1922725046177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1414: u = 93347 + 1414*524288 = 741436579, B = 427067469586, arrivals 164/183. -/
theorem cell18_arrivals :
    iter 164 427067469586 = 1 ∧ iter 183 3843607226273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427067469586 ↔ P 3843607226273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 427067469586 ≠ iter k 3843607226273 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1414: u = 409824419 + 1414*452984832 = 640930376867, B = 369175897075474, arrivals 185/177. -/
theorem cell28_arrivals :
    iter 185 369175897075474 = 1 ∧ iter 177 3322583073679265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369175897075474 ↔ P 3322583073679265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 184, value 2. -/
theorem cell28_meet : iter 184 369175897075474 = iter 184 3322583073679265 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1414: [3, 6, 9, 10, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13037842 ≠ iter k 117340577 ∧
    iter k 104308498 ≠ iter k 938776481 ∧
    iter k 834400018 ≠ iter k 7509600161 ∧
    iter k 1668116242 ≠ iter k 15013046177 ∧
    iter k 6676311826 ≠ iter k 60086806433 ∧
    iter k 13346041618 ≠ iter k 120114374561 ∧
    iter k 26694938386 ≠ iter k 240254445473 ∧
    iter k 213636116242 ≠ iter k 1922725046177 ∧
    iter k 427067469586 ≠ iter k 3843607226273 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1414
