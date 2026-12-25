set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 697.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 697, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 697 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 697.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ697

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










/-- Cell 0 at j = 697: u = 0 + 697*2 = 1394, B = 803026, arrivals 107/153. -/
theorem cell0_arrivals :
    iter 107 803026 = 1 ∧ iter 153 7227233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803026 ↔ P 7227233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 803026 = iter 152 7227233 := by
  decide +kernel
/-- Cell 1 at j = 697: u = 1 + 697*4 = 2789, B = 1606546, arrivals 97/89. -/
theorem cell1_arrivals :
    iter 97 1606546 = 1 ∧ iter 89 14458913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1606546 ↔ P 14458913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 1606546 = iter 96 14458913 := by
  decide +kernel
/-- Cell 2 at j = 697: u = 7 + 697*8 = 5583, B = 3215890, arrivals 90/98. -/
theorem cell2_arrivals :
    iter 90 3215890 = 1 ∧ iter 98 28943009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3215890 ↔ P 28943009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 3215890 = iter 97 28943009 := by
  decide +kernel
/-- Cell 3 at j = 697: u = 11 + 697*16 = 11163, B = 6429970, arrivals 148/148. -/
theorem cell3_arrivals :
    iter 148 6429970 = 1 ∧ iter 148 57869729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6429970 ↔ P 57869729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 62, value 69761. -/
theorem cell3_meet : iter 62 6429970 = iter 62 57869729 := by
  decide +kernel
/-- Cell 4 at j = 697: u = 19 + 697*32 = 22323, B = 12858130, arrivals 84/176. -/
theorem cell4_arrivals :
    iter 84 12858130 = 1 ∧ iter 176 115723169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12858130 ↔ P 115723169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 175, value 2. -/
theorem cell4_meet : iter 175 12858130 = iter 175 115723169 := by
  decide +kernel
/-- Cell 5 at j = 697: u = 3 + 697*64 = 44611, B = 25696018, arrivals 101/166. -/
theorem cell5_arrivals :
    iter 101 25696018 = 1 ∧ iter 166 231264161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25696018 ↔ P 231264161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 25696018 ≠ iter k 231264161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 697: u = 99 + 697*128 = 89315, B = 51445522, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 51445522 = 1 ∧ iter 102 463009697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51445522 ↔ P 463009697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 5794157. -/
theorem cell6_meet : iter 19 51445522 = iter 19 463009697 := by
  decide +kernel
/-- Cell 7 at j = 697: u = 35 + 697*256 = 178467, B = 102797074, arrivals 71/71. -/
theorem cell7_arrivals :
    iter 71 102797074 = 1 ∧ iter 71 925173665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102797074 ↔ P 925173665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 15436973. -/
theorem cell7_meet : iter 17 102797074 = iter 17 925173665 := by
  decide +kernel
/-- Cell 8 at j = 697: u = 419 + 697*512 = 357283, B = 205795090, arrivals 161/104. -/
theorem cell8_arrivals :
    iter 161 205795090 = 1 ∧ iter 104 1852155809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205795090 ↔ P 1852155809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 205795090 ≠ iter k 1852155809 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 697: u = 675 + 697*1024 = 714403, B = 411496210, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 411496210 = 1 ∧ iter 105 3703465889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411496210 ↔ P 3703465889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 55115. -/
theorem cell9_meet : iter 62 411496210 = iter 62 3703465889 := by
  decide +kernel
/-- Cell 10 at j = 697: u = 163 + 697*2048 = 1427619, B = 822308626, arrivals 90/144. -/
theorem cell10_arrivals :
    iter 90 822308626 = 1 ∧ iter 144 7400777633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822308626 ↔ P 7400777633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 822308626 = iter 143 7400777633 := by
  decide +kernel
/-- Cell 11 at j = 697: u = 1187 + 697*4096 = 2856099, B = 1645113106, arrivals 183/99. -/
theorem cell11_arrivals :
    iter 183 1645113106 = 1 ∧ iter 99 14806017953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1645113106 ↔ P 14806017953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 1645113106 = iter 182 14806017953 := by
  decide +kernel
/-- Cell 12 at j = 697: u = 7331 + 697*8192 = 5717155, B = 3293081362, arrivals 81/173. -/
theorem cell12_arrivals :
    iter 81 3293081362 = 1 ∧ iter 173 29637732257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3293081362 ↔ P 29637732257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 3293081362 = iter 172 29637732257 := by
  decide +kernel
/-- Cell 13 at j = 697: u = 3235 + 697*16384 = 11422883, B = 6579580690, arrivals 147/109. -/
theorem cell13_arrivals :
    iter 147 6579580690 = 1 ∧ iter 109 59216226209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6579580690 ↔ P 59216226209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 146, value 2. -/
theorem cell13_meet : iter 146 6579580690 = iter 146 59216226209 := by
  decide +kernel
/-- Cell 14 at j = 697: u = 11427 + 697*32768 = 22850723, B = 13162016530, arrivals 148/148. -/
theorem cell14_arrivals :
    iter 148 13162016530 = 1 ∧ iter 148 118458148769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13162016530 ↔ P 118458148769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 38. -/
theorem cell14_meet : iter 133 13162016530 = iter 133 118458148769 := by
  decide +kernel
/-- Cell 16 at j = 697: u = 27811 + 697*131072 = 91384995, B = 52637757202, arrivals 150/177. -/
theorem cell16_arrivals :
    iter 150 52637757202 = 1 ∧ iter 177 473739814817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52637757202 ↔ P 473739814817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 52637757202 ≠ iter k 473739814817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 697: u = 224419 + 697*262144 = 182938787, B = 105372741394, arrivals 151/151. -/
theorem cell17_arrivals :
    iter 151 105372741394 = 1 ∧ iter 151 948354672545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105372741394 ↔ P 948354672545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 117, value 26885. -/
theorem cell17_meet : iter 117 105372741394 = iter 117 948354672545 := by
  decide +kernel
/-- Cell 18 at j = 697: u = 93347 + 697*524288 = 365522083, B = 210540719890, arrivals 274/133. -/
theorem cell18_arrivals :
    iter 274 210540719890 = 1 ∧ iter 133 1894866479009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210540719890 ↔ P 1894866479009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 210540719890 ≠ iter k 1894866479009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 697: u = 409824419 + 697*452984832 = 316140252323, B = 182096785338130, arrivals 382/184. -/
theorem cell28_arrivals :
    iter 382 182096785338130 = 1 ∧ iter 184 1638871068043169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182096785338130 ↔ P 1638871068043169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 381, value 2. -/
theorem cell28_meet : iter 381 182096785338130 = iter 381 1638871068043169 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 697: [5, 8, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 25696018 ≠ iter k 231264161 ∧
    iter k 205795090 ≠ iter k 1852155809 ∧
    iter k 52637757202 ≠ iter k 473739814817 ∧
    iter k 210540719890 ≠ iter k 1894866479009 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ697
