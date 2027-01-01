set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3410.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3410, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3410 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3410.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3410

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










/-- Cell 0 at j = 3410: u = 0 + 3410*2 = 6820, B = 3928402, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 3928402 = 1 ∧ iter 84 35355617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3928402 ↔ P 35355617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 11. -/
theorem cell0_meet : iter 74 3928402 = iter 74 35355617 := by
  decide +kernel
/-- Cell 1 at j = 3410: u = 1 + 3410*4 = 13641, B = 7857298, arrivals 123/85. -/
theorem cell1_arrivals :
    iter 123 7857298 = 1 ∧ iter 85 70715681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7857298 ↔ P 70715681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7857298 = iter 122 70715681 := by
  decide +kernel
/-- Cell 2 at j = 3410: u = 7 + 3410*8 = 27287, B = 15717394, arrivals 105/124. -/
theorem cell2_arrivals :
    iter 105 15717394 = 1 ∧ iter 124 141456545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15717394 ↔ P 141456545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15717394 ≠ iter k 141456545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3410: u = 11 + 3410*16 = 54571, B = 31432978, arrivals 71/71. -/
theorem cell3_arrivals :
    iter 71 31432978 = 1 ∧ iter 71 282896801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31432978 ↔ P 282896801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 224282. -/
theorem cell3_meet : iter 42 31432978 = iter 42 282896801 := by
  decide +kernel
/-- Cell 4 at j = 3410: u = 19 + 3410*32 = 109139, B = 62864146, arrivals 172/107. -/
theorem cell4_arrivals :
    iter 172 62864146 = 1 ∧ iter 107 565777313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62864146 ↔ P 565777313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62864146 ≠ iter k 565777313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3410: u = 3 + 3410*64 = 218243, B = 125708050, arrivals 173/127. -/
theorem cell5_arrivals :
    iter 173 125708050 = 1 ∧ iter 127 1131372449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125708050 ↔ P 1131372449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 125708050 = iter 172 1131372449 := by
  decide +kernel
/-- Cell 6 at j = 3410: u = 99 + 3410*128 = 436579, B = 251469586, arrivals 109/212. -/
theorem cell6_arrivals :
    iter 109 251469586 = 1 ∧ iter 212 2263226273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251469586 ↔ P 2263226273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 251469586 ≠ iter k 2263226273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3410: u = 35 + 3410*256 = 872995, B = 502845202, arrivals 167/91. -/
theorem cell7_arrivals :
    iter 167 502845202 = 1 ∧ iter 91 4525606817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502845202 ↔ P 4525606817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 502845202 = iter 166 4525606817 := by
  decide +kernel
/-- Cell 8 at j = 3410: u = 419 + 3410*512 = 1746339, B = 1005891346, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 1005891346 = 1 ∧ iter 76 9053022113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005891346 ↔ P 9053022113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 169935833. -/
theorem cell8_meet : iter 20 1005891346 = iter 20 9053022113 := by
  decide +kernel
/-- Cell 9 at j = 3410: u = 675 + 3410*1024 = 3492515, B = 2011688722, arrivals 177/177. -/
theorem cell9_arrivals :
    iter 177 2011688722 = 1 ∧ iter 177 18105198497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2011688722 ↔ P 18105198497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 143376662. -/
theorem cell9_meet : iter 26 2011688722 = iter 26 18105198497 := by
  decide +kernel
/-- Cell 10 at j = 3410: u = 163 + 3410*2048 = 6983843, B = 4022693650, arrivals 140/94. -/
theorem cell10_arrivals :
    iter 140 4022693650 = 1 ∧ iter 94 36204242849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4022693650 ↔ P 36204242849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4022693650 = iter 139 36204242849 := by
  decide +kernel
/-- Cell 11 at j = 3410: u = 1187 + 3410*4096 = 13968547, B = 8045883154, arrivals 141/217. -/
theorem cell11_arrivals :
    iter 141 8045883154 = 1 ∧ iter 217 72412948385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8045883154 ↔ P 72412948385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 8045883154 = iter 216 72412948385 := by
  decide +kernel
/-- Cell 12 at j = 3410: u = 7331 + 3410*8192 = 27942051, B = 16094621458, arrivals 218/194. -/
theorem cell12_arrivals :
    iter 218 16094621458 = 1 ∧ iter 194 144851593121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16094621458 ↔ P 144851593121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 16094621458 = iter 217 144851593121 := by
  decide +kernel
/-- Cell 13 at j = 3410: u = 3235 + 3410*16384 = 55872675, B = 32182660882, arrivals 135/227. -/
theorem cell13_arrivals :
    iter 135 32182660882 = 1 ∧ iter 227 289643947937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32182660882 ↔ P 289643947937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 32182660882 = iter 226 289643947937 := by
  decide +kernel
/-- Cell 14 at j = 3410: u = 11427 + 3410*32768 = 111750307, B = 64368176914, arrivals 220/220. -/
theorem cell14_arrivals :
    iter 220 64368176914 = 1 ∧ iter 220 579313592225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64368176914 ↔ P 579313592225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 144, value 587. -/
theorem cell14_meet : iter 144 64368176914 = iter 144 579313592225 := by
  decide +kernel
/-- Cell 16 at j = 3410: u = 27811 + 3410*131072 = 446983331, B = 257462398738, arrivals 176/184. -/
theorem cell16_arrivals :
    iter 176 257462398738 = 1 ∧ iter 184 2317161588641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257462398738 ↔ P 2317161588641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 257462398738 = iter 183 2317161588641 := by
  decide +kernel
/-- Cell 17 at j = 3410: u = 224419 + 3410*262144 = 894135459, B = 515022024466, arrivals 139/185. -/
theorem cell17_arrivals :
    iter 139 515022024466 = 1 ∧ iter 185 4635198220193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515022024466 ↔ P 4635198220193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 515022024466 = iter 184 4635198220193 := by
  decide +kernel
/-- Cell 18 at j = 3410: u = 93347 + 3410*524288 = 1787915427, B = 1029839286034, arrivals 224/186. -/
theorem cell18_arrivals :
    iter 224 1029839286034 = 1 ∧ iter 186 9268553574305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029839286034 ↔ P 9268553574305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1029839286034 = iter 223 9268553574305 := by
  decide +kernel
/-- Cell 28 at j = 3410: u = 409824419 + 3410*452984832 = 1545088101539, B = 889970746486546, arrivals 210/153. -/
theorem cell28_arrivals :
    iter 210 889970746486546 = 1 ∧ iter 153 8009736718378913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889970746486546 ↔ P 8009736718378913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 889970746486546 ≠ iter k 8009736718378913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3410: [2, 4, 6, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15717394 ≠ iter k 141456545 ∧
    iter k 62864146 ≠ iter k 565777313 ∧
    iter k 251469586 ≠ iter k 2263226273 ∧
    iter k 889970746486546 ≠ iter k 8009736718378913 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3410
