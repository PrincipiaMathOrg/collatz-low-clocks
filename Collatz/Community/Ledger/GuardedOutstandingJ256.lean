set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 256.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 256, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 256 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 256.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ256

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










/-- Cell 0 at j = 256: u = 0 + 256*2 = 512, B = 294994, arrivals 50/188. -/
theorem cell0_arrivals :
    iter 50 294994 = 1 ∧ iter 188 2654945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294994 ↔ P 2654945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 187, value 2. -/
theorem cell0_meet : iter 187 294994 = iter 187 2654945 := by
  decide +kernel
/-- Cell 1 at j = 256: u = 1 + 256*4 = 1025, B = 590482, arrivals 143/97. -/
theorem cell1_arrivals :
    iter 143 590482 = 1 ∧ iter 97 5314337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590482 ↔ P 5314337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 590482 = iter 142 5314337 := by
  decide +kernel
/-- Cell 2 at j = 256: u = 7 + 256*8 = 2055, B = 1183762, arrivals 144/82. -/
theorem cell2_arrivals :
    iter 144 1183762 = 1 ∧ iter 82 10653857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183762 ↔ P 10653857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 1183762 = iter 143 10653857 := by
  decide +kernel
/-- Cell 3 at j = 256: u = 11 + 256*16 = 4107, B = 2365714, arrivals 83/153. -/
theorem cell3_arrivals :
    iter 83 2365714 = 1 ∧ iter 153 21291425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2365714 ↔ P 21291425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 2365714 = iter 152 21291425 := by
  decide +kernel
/-- Cell 4 at j = 256: u = 19 + 256*32 = 8211, B = 4729618, arrivals 62/257. -/
theorem cell4_arrivals :
    iter 62 4729618 = 1 ∧ iter 257 42566561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4729618 ↔ P 42566561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4729618 ≠ iter k 42566561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 256: u = 3 + 256*64 = 16387, B = 9438994, arrivals 71/71. -/
theorem cell5_arrivals :
    iter 71 9438994 = 1 ∧ iter 71 84950945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9438994 ↔ P 84950945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 119738. -/
theorem cell5_meet : iter 38 9438994 = iter 38 84950945 := by
  decide +kernel
/-- Cell 6 at j = 256: u = 99 + 256*128 = 32867, B = 18931474, arrivals 102/167. -/
theorem cell6_arrivals :
    iter 102 18931474 = 1 ∧ iter 167 170383265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18931474 ↔ P 170383265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 18931474 ≠ iter k 170383265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 256: u = 35 + 256*256 = 65571, B = 37768978, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 37768978 = 1 ∧ iter 149 339920801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37768978 ↔ P 339920801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3781163. -/
theorem cell7_meet : iter 16 37768978 = iter 16 339920801 := by
  decide +kernel
/-- Cell 8 at j = 256: u = 419 + 256*512 = 131491, B = 75738898, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 75738898 = 1 ∧ iter 88 681650081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75738898 ↔ P 681650081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 5686832. -/
theorem cell8_meet : iter 18 75738898 = iter 18 681650081 := by
  decide +kernel
/-- Cell 9 at j = 256: u = 675 + 256*1024 = 262819, B = 151383826, arrivals 94/178. -/
theorem cell9_arrivals :
    iter 94 151383826 = 1 ∧ iter 178 1362454433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151383826 ↔ P 1362454433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 177, value 2. -/
theorem cell9_meet : iter 177 151383826 = iter 177 1362454433 := by
  decide +kernel
/-- Cell 10 at j = 256: u = 163 + 256*2048 = 524451, B = 302083858, arrivals 60/244. -/
theorem cell10_arrivals :
    iter 60 302083858 = 1 ∧ iter 244 2718754721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302083858 ↔ P 2718754721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 243, value 2. -/
theorem cell10_meet : iter 243 302083858 = iter 243 2718754721 := by
  decide +kernel
/-- Cell 11 at j = 256: u = 1187 + 256*4096 = 1049763, B = 604663570, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 604663570 = 1 ∧ iter 180 5441972129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604663570 ↔ P 5441972129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 84, value 3422. -/
theorem cell11_meet : iter 84 604663570 = iter 84 5441972129 := by
  decide +kernel
/-- Cell 12 at j = 256: u = 7331 + 256*8192 = 2104483, B = 1212182290, arrivals 92/135. -/
theorem cell12_arrivals :
    iter 92 1212182290 = 1 ∧ iter 135 10909640609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212182290 ↔ P 10909640609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1212182290 ≠ iter k 10909640609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 256: u = 3235 + 256*16384 = 4197539, B = 2417782546, arrivals 239/182. -/
theorem cell13_arrivals :
    iter 239 2417782546 = 1 ∧ iter 182 21760042913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2417782546 ↔ P 21760042913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2417782546 ≠ iter k 21760042913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 256: u = 11427 + 256*32768 = 8400035, B = 4838420242, arrivals 156/156. -/
theorem cell14_arrivals :
    iter 156 4838420242 = 1 ∧ iter 156 43545782177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4838420242 ↔ P 43545782177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 10229105. -/
theorem cell14_meet : iter 39 4838420242 = iter 39 43545782177 := by
  decide +kernel
/-- Cell 16 at j = 256: u = 27811 + 256*131072 = 33582243, B = 19343372050, arrivals 101/166. -/
theorem cell16_arrivals :
    iter 101 19343372050 = 1 ∧ iter 166 174090348449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19343372050 ↔ P 174090348449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 19343372050 ≠ iter k 174090348449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 256: u = 224419 + 256*262144 = 67333283, B = 38783971090, arrivals 167/148. -/
theorem cell17_arrivals :
    iter 167 38783971090 = 1 ∧ iter 148 349055739809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38783971090 ↔ P 349055739809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 38783971090 ≠ iter k 349055739809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 256: u = 93347 + 256*524288 = 134311075, B = 77363179282, arrivals 130/133. -/
theorem cell18_arrivals :
    iter 130 77363179282 = 1 ∧ iter 133 696268613537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77363179282 ↔ P 696268613537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 77363179282 ≠ iter k 696268613537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 256: u = 409824419 + 256*452984832 = 116373941411, B = 67031390252818, arrivals 203/203. -/
theorem cell28_arrivals :
    iter 203 67031390252818 = 1 ∧ iter 203 603282512275361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67031390252818 ↔ P 603282512275361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 9964253675. -/
theorem cell28_meet : iter 46 67031390252818 = iter 46 603282512275361 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 256: [4, 6, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4729618 ≠ iter k 42566561 ∧
    iter k 18931474 ≠ iter k 170383265 ∧
    iter k 1212182290 ≠ iter k 10909640609 ∧
    iter k 2417782546 ≠ iter k 21760042913 ∧
    iter k 19343372050 ≠ iter k 174090348449 ∧
    iter k 38783971090 ≠ iter k 349055739809 ∧
    iter k 77363179282 ≠ iter k 696268613537 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ256
