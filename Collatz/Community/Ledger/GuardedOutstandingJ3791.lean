set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3791.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3791, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3791 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3791.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3791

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










/-- Cell 0 at j = 3791: u = 0 + 3791*2 = 7582, B = 4367314, arrivals 100/203. -/
theorem cell0_arrivals :
    iter 100 4367314 = 1 ∧ iter 203 39305825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4367314 ↔ P 39305825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4367314 ≠ iter k 39305825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3791: u = 1 + 3791*4 = 15165, B = 8735122, arrivals 93/261. -/
theorem cell1_arrivals :
    iter 93 8735122 = 1 ∧ iter 261 78616097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8735122 ↔ P 78616097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 260, value 2. -/
theorem cell1_meet : iter 260 8735122 = iter 260 78616097 := by
  decide +kernel
/-- Cell 2 at j = 3791: u = 7 + 3791*8 = 30335, B = 17473042, arrivals 140/94. -/
theorem cell2_arrivals :
    iter 140 17473042 = 1 ∧ iter 94 157257377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17473042 ↔ P 157257377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17473042 = iter 139 157257377 := by
  decide +kernel
/-- Cell 3 at j = 3791: u = 11 + 3791*16 = 60667, B = 34944274, arrivals 114/95. -/
theorem cell3_arrivals :
    iter 114 34944274 = 1 ∧ iter 95 314498465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34944274 ↔ P 314498465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34944274 ≠ iter k 314498465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3791: u = 19 + 3791*32 = 121331, B = 69886738, arrivals 96/123. -/
theorem cell4_arrivals :
    iter 96 69886738 = 1 ∧ iter 123 628980641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69886738 ↔ P 628980641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69886738 ≠ iter k 628980641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3791: u = 3 + 3791*64 = 242627, B = 139753234, arrivals 119/105. -/
theorem cell5_arrivals :
    iter 119 139753234 = 1 ∧ iter 105 1257779105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139753234 ↔ P 1257779105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 139753234 = iter 118 1257779105 := by
  decide +kernel
/-- Cell 6 at j = 3791: u = 99 + 3791*128 = 485347, B = 279559954, arrivals 155/117. -/
theorem cell6_arrivals :
    iter 155 279559954 = 1 ∧ iter 117 2516039585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279559954 ↔ P 2516039585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 279559954 = iter 154 2516039585 := by
  decide +kernel
/-- Cell 7 at j = 3791: u = 35 + 3791*256 = 970531, B = 559025938, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 559025938 = 1 ∧ iter 191 5031233441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559025938 ↔ P 5031233441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 125922863. -/
theorem cell7_meet : iter 18 559025938 = iter 18 5031233441 := by
  decide +kernel
/-- Cell 8 at j = 3791: u = 419 + 3791*512 = 1941411, B = 1118252818, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1118252818 = 1 ∧ iter 146 10064275361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118252818 ↔ P 10064275361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 20. -/
theorem cell8_meet : iter 140 1118252818 = iter 140 10064275361 := by
  decide +kernel
/-- Cell 9 at j = 3791: u = 675 + 3791*1024 = 3882659, B = 2236411666, arrivals 101/128. -/
theorem cell9_arrivals :
    iter 101 2236411666 = 1 ∧ iter 128 20127704993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2236411666 ↔ P 20127704993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2236411666 ≠ iter k 20127704993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3791: u = 163 + 3791*2048 = 7764131, B = 4472139538, arrivals 124/186. -/
theorem cell10_arrivals :
    iter 124 4472139538 = 1 ∧ iter 186 40249255841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4472139538 ↔ P 40249255841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4472139538 = iter 185 40249255841 := by
  decide +kernel
/-- Cell 11 at j = 3791: u = 1187 + 3791*4096 = 15529123, B = 8944774930, arrivals 141/214. -/
theorem cell11_arrivals :
    iter 141 8944774930 = 1 ∧ iter 214 80502974369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8944774930 ↔ P 80502974369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8944774930 ≠ iter k 80502974369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3791: u = 7331 + 3791*8192 = 31063203, B = 17892405010, arrivals 112/104. -/
theorem cell12_arrivals :
    iter 112 17892405010 = 1 ∧ iter 104 161031645089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17892405010 ↔ P 161031645089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 111, value 2. -/
theorem cell12_meet : iter 111 17892405010 = iter 111 161031645089 := by
  decide +kernel
/-- Cell 13 at j = 3791: u = 3235 + 3791*16384 = 62114979, B = 35778227986, arrivals 208/197. -/
theorem cell13_arrivals :
    iter 208 35778227986 = 1 ∧ iter 197 322004051873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35778227986 ↔ P 322004051873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35778227986 ≠ iter k 322004051873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3791: u = 11427 + 3791*32768 = 124234915, B = 71559311122, arrivals 128/212. -/
theorem cell14_arrivals :
    iter 128 71559311122 = 1 ∧ iter 212 644033800097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71559311122 ↔ P 644033800097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 71559311122 = iter 211 644033800097 := by
  decide +kernel
/-- Cell 16 at j = 3791: u = 27811 + 3791*131072 = 496921763, B = 286226935570, arrivals 130/200. -/
theorem cell16_arrivals :
    iter 130 286226935570 = 1 ∧ iter 200 2576042420129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286226935570 ↔ P 2576042420129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 286226935570 = iter 199 2576042420129 := by
  decide +kernel
/-- Cell 17 at j = 3791: u = 224419 + 3791*262144 = 994012323, B = 572551098130, arrivals 258/117. -/
theorem cell17_arrivals :
    iter 258 572551098130 = 1 ∧ iter 117 5152959883169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572551098130 ↔ P 5152959883169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 572551098130 ≠ iter k 5152959883169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3791: u = 93347 + 3791*524288 = 1987669155, B = 1144897433362, arrivals 132/132. -/
theorem cell18_arrivals :
    iter 132 1144897433362 = 1 ∧ iter 132 10304076900257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144897433362 ↔ P 10304076900257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 113, value 713. -/
theorem cell18_meet : iter 113 1144897433362 = iter 113 10304076900257 := by
  decide +kernel
/-- Cell 28 at j = 3791: u = 409824419 + 3791*452984832 = 1717675322531, B = 989380985777938, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 989380985777938 = 1 ∧ iter 264 8904428872001441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989380985777938 ↔ P 8904428872001441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 345089306. -/
theorem cell28_meet : iter 69 989380985777938 = iter 69 8904428872001441 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3791: [0, 3, 4, 9, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4367314 ≠ iter k 39305825 ∧
    iter k 34944274 ≠ iter k 314498465 ∧
    iter k 69886738 ≠ iter k 628980641 ∧
    iter k 2236411666 ≠ iter k 20127704993 ∧
    iter k 8944774930 ≠ iter k 80502974369 ∧
    iter k 35778227986 ≠ iter k 322004051873 ∧
    iter k 572551098130 ≠ iter k 5152959883169 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3791
