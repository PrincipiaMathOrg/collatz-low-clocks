set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 591.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 591, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 591 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 591.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ591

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










/-- Cell 0 at j = 591: u = 0 + 591*2 = 1182, B = 680914, arrivals 48/48. -/
theorem cell0_arrivals :
    iter 48 680914 = 1 ∧ iter 48 6128225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680914 ↔ P 6128225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 24266. -/
theorem cell0_meet : iter 27 680914 = iter 27 6128225 := by
  decide +kernel
/-- Cell 1 at j = 591: u = 1 + 591*4 = 2365, B = 1362322, arrivals 130/76. -/
theorem cell1_arrivals :
    iter 130 1362322 = 1 ∧ iter 76 12260897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1362322 ↔ P 12260897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 1362322 = iter 129 12260897 := by
  decide +kernel
/-- Cell 2 at j = 591: u = 7 + 591*8 = 4735, B = 2727442, arrivals 112/104. -/
theorem cell2_arrivals :
    iter 112 2727442 = 1 ∧ iter 104 24546977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2727442 ↔ P 24546977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 2727442 = iter 111 24546977 := by
  decide +kernel
/-- Cell 3 at j = 591: u = 11 + 591*16 = 9467, B = 5453074, arrivals 75/75. -/
theorem cell3_arrivals :
    iter 75 5453074 = 1 ∧ iter 75 49077665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5453074 ↔ P 49077665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 641. -/
theorem cell3_meet : iter 40 5453074 = iter 40 49077665 := by
  decide +kernel
/-- Cell 4 at j = 591: u = 19 + 591*32 = 18931, B = 10904338, arrivals 152/217. -/
theorem cell4_arrivals :
    iter 152 10904338 = 1 ∧ iter 217 98139041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10904338 ↔ P 98139041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10904338 ≠ iter k 98139041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 591: u = 3 + 591*64 = 37827, B = 21788434, arrivals 115/115. -/
theorem cell5_arrivals :
    iter 115 21788434 = 1 ∧ iter 115 196095905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21788434 ↔ P 196095905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 2988308. -/
theorem cell5_meet : iter 52 21788434 = iter 52 196095905 := by
  decide +kernel
/-- Cell 6 at j = 591: u = 99 + 591*128 = 75747, B = 43630354, arrivals 81/78. -/
theorem cell6_arrivals :
    iter 81 43630354 = 1 ∧ iter 78 392673185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43630354 ↔ P 392673185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 43630354 ≠ iter k 392673185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 591: u = 35 + 591*256 = 151331, B = 87166738, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 87166738 = 1 ∧ iter 117 784500641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87166738 ↔ P 784500641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 19634663. -/
theorem cell7_meet : iter 18 87166738 = iter 18 784500641 := by
  decide +kernel
/-- Cell 8 at j = 591: u = 419 + 591*512 = 303011, B = 174534418, arrivals 156/118. -/
theorem cell8_arrivals :
    iter 156 174534418 = 1 ∧ iter 118 1570809761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174534418 ↔ P 1570809761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 174534418 = iter 155 1570809761 := by
  decide +kernel
/-- Cell 9 at j = 591: u = 675 + 591*1024 = 605859, B = 348974866, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 348974866 = 1 ∧ iter 138 3140773793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348974866 ↔ P 3140773793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 99, value 10673. -/
theorem cell9_meet : iter 99 348974866 = iter 99 3140773793 := by
  decide +kernel
/-- Cell 10 at j = 591: u = 163 + 591*2048 = 1210531, B = 697265938, arrivals 150/150. -/
theorem cell10_arrivals :
    iter 150 697265938 = 1 ∧ iter 150 6275393441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697265938 ↔ P 6275393441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 104, value 668. -/
theorem cell10_meet : iter 104 697265938 = iter 104 6275393441 := by
  decide +kernel
/-- Cell 11 at j = 591: u = 1187 + 591*4096 = 2421923, B = 1395027730, arrivals 159/167. -/
theorem cell11_arrivals :
    iter 159 1395027730 = 1 ∧ iter 167 12555249569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1395027730 ↔ P 12555249569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 1395027730 = iter 166 12555249569 := by
  decide +kernel
/-- Cell 12 at j = 591: u = 7331 + 591*8192 = 4848803, B = 2792910610, arrivals 87/225. -/
theorem cell12_arrivals :
    iter 87 2792910610 = 1 ∧ iter 225 25136195489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2792910610 ↔ P 25136195489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 224, value 2. -/
theorem cell12_meet : iter 224 2792910610 = iter 224 25136195489 := by
  decide +kernel
/-- Cell 13 at j = 591: u = 3235 + 591*16384 = 9686179, B = 5579239186, arrivals 226/123. -/
theorem cell13_arrivals :
    iter 226 5579239186 = 1 ∧ iter 123 50213152673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5579239186 ↔ P 50213152673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5579239186 ≠ iter k 50213152673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 591: u = 11427 + 591*32768 = 19377315, B = 11161333522, arrivals 170/170. -/
theorem cell14_arrivals :
    iter 170 11161333522 = 1 ∧ iter 170 100452001697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11161333522 ↔ P 100452001697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 55, value 63782858. -/
theorem cell14_meet : iter 55 11161333522 = iter 55 100452001697 := by
  decide +kernel
/-- Cell 16 at j = 591: u = 27811 + 591*131072 = 77491363, B = 44635025170, arrivals 202/202. -/
theorem cell16_arrivals :
    iter 202 44635025170 = 1 ∧ iter 202 401715226529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44635025170 ↔ P 401715226529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 24853268. -/
theorem cell16_meet : iter 33 44635025170 = iter 33 401715226529 := by
  decide +kernel
/-- Cell 17 at j = 591: u = 224419 + 591*262144 = 155151523, B = 89367277330, arrivals 92/165. -/
theorem cell17_arrivals :
    iter 92 89367277330 = 1 ∧ iter 165 804305495969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89367277330 ↔ P 804305495969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 89367277330 ≠ iter k 804305495969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 591: u = 93347 + 591*524288 = 309947555, B = 178529791762, arrivals 231/128. -/
theorem cell18_arrivals :
    iter 231 178529791762 = 1 ∧ iter 128 1606768125857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178529791762 ↔ P 1606768125857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 178529791762 ≠ iter k 1606768125857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 591: u = 409824419 + 591*452984832 = 268123860131, B = 154439343435538, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 154439343435538 = 1 ∧ iter 236 1389954090919841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154439343435538 ↔ P 1389954090919841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 99, value 19436078. -/
theorem cell28_meet : iter 99 154439343435538 = iter 99 1389954090919841 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 591: [4, 6, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10904338 ≠ iter k 98139041 ∧
    iter k 43630354 ≠ iter k 392673185 ∧
    iter k 5579239186 ≠ iter k 50213152673 ∧
    iter k 89367277330 ≠ iter k 804305495969 ∧
    iter k 178529791762 ≠ iter k 1606768125857 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ591
