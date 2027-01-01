set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2960.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2960, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2960 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2960.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2960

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










/-- Cell 0 at j = 2960: u = 0 + 2960*2 = 5920, B = 3410002, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3410002 = 1 ∧ iter 87 30690017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3410002 ↔ P 30690017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 43256. -/
theorem cell0_meet : iter 38 3410002 = iter 38 30690017 := by
  decide +kernel
/-- Cell 1 at j = 2960: u = 1 + 2960*4 = 11841, B = 6820498, arrivals 91/140. -/
theorem cell1_arrivals :
    iter 91 6820498 = 1 ∧ iter 140 61384481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6820498 ↔ P 61384481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6820498 ≠ iter k 61384481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2960: u = 7 + 2960*8 = 23687, B = 13643794, arrivals 119/184. -/
theorem cell2_arrivals :
    iter 119 13643794 = 1 ∧ iter 184 122794145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13643794 ↔ P 122794145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13643794 ≠ iter k 122794145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2960: u = 11 + 2960*16 = 47371, B = 27285778, arrivals 147/93. -/
theorem cell3_arrivals :
    iter 147 27285778 = 1 ∧ iter 93 245572001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27285778 ↔ P 245572001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 27285778 = iter 146 245572001 := by
  decide +kernel
/-- Cell 4 at j = 2960: u = 19 + 2960*32 = 94739, B = 54569746, arrivals 143/83. -/
theorem cell4_arrivals :
    iter 143 54569746 = 1 ∧ iter 83 491127713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54569746 ↔ P 491127713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 54569746 = iter 142 491127713 := by
  decide +kernel
/-- Cell 5 at j = 2960: u = 3 + 2960*64 = 189443, B = 109119250, arrivals 144/141. -/
theorem cell5_arrivals :
    iter 144 109119250 = 1 ∧ iter 141 982073249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109119250 ↔ P 982073249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109119250 ≠ iter k 982073249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2960: u = 99 + 2960*128 = 378979, B = 218291986, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 218291986 = 1 ∧ iter 145 1964627873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218291986 ↔ P 1964627873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 1505. -/
theorem cell6_meet : iter 117 218291986 = iter 117 1964627873 := by
  decide +kernel
/-- Cell 7 at j = 2960: u = 35 + 2960*256 = 757795, B = 436490002, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 436490002 = 1 ∧ iter 146 3928410017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436490002 ↔ P 3928410017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43698287. -/
theorem cell7_meet : iter 16 436490002 = iter 16 3928410017 := by
  decide +kernel
/-- Cell 8 at j = 2960: u = 419 + 2960*512 = 1515939, B = 873180946, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 873180946 = 1 ∧ iter 152 7858628513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873180946 ↔ P 7858628513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 65562518. -/
theorem cell8_meet : iter 18 873180946 = iter 18 7858628513 := by
  decide +kernel
/-- Cell 9 at j = 2960: u = 675 + 2960*1024 = 3031715, B = 1746267922, arrivals 148/283. -/
theorem cell9_arrivals :
    iter 148 1746267922 = 1 ∧ iter 283 15716411297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1746267922 ↔ P 15716411297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1746267922 ≠ iter k 15716411297 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2960: u = 163 + 2960*2048 = 6062243, B = 3491852050, arrivals 211/127. -/
theorem cell10_arrivals :
    iter 211 3491852050 = 1 ∧ iter 127 31426668449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3491852050 ↔ P 31426668449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 3491852050 = iter 210 31426668449 := by
  decide +kernel
/-- Cell 11 at j = 2960: u = 1187 + 2960*4096 = 12125347, B = 6984199954, arrivals 101/98. -/
theorem cell11_arrivals :
    iter 101 6984199954 = 1 ∧ iter 98 62857799585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6984199954 ↔ P 62857799585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6984199954 ≠ iter k 62857799585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2960: u = 7331 + 2960*8192 = 24255651, B = 13971255058, arrivals 151/213. -/
theorem cell12_arrivals :
    iter 151 13971255058 = 1 ∧ iter 213 125741295521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13971255058 ↔ P 125741295521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 13971255058 = iter 212 125741295521 := by
  decide +kernel
/-- Cell 13 at j = 2960: u = 3235 + 2960*16384 = 48499875, B = 27935928082, arrivals 195/195. -/
theorem cell13_arrivals :
    iter 195 27935928082 = 1 ∧ iter 195 251423352737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27935928082 ↔ P 251423352737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 74, value 221978. -/
theorem cell13_meet : iter 74 27935928082 = iter 74 251423352737 := by
  decide +kernel
/-- Cell 14 at j = 2960: u = 11427 + 2960*32768 = 97004707, B = 55874711314, arrivals 177/169. -/
theorem cell14_arrivals :
    iter 177 55874711314 = 1 ∧ iter 169 502872401825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55874711314 ↔ P 502872401825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 55874711314 = iter 176 502872401825 := by
  decide +kernel
/-- Cell 16 at j = 2960: u = 27811 + 2960*131072 = 388000931, B = 223488536338, arrivals 217/133. -/
theorem cell16_arrivals :
    iter 217 223488536338 = 1 ∧ iter 133 2011396827041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223488536338 ↔ P 2011396827041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 216, value 2. -/
theorem cell16_meet : iter 216 223488536338 = iter 216 2011396827041 := by
  decide +kernel
/-- Cell 17 at j = 2960: u = 224419 + 2960*262144 = 776170659, B = 447074299666, arrivals 156/161. -/
theorem cell17_arrivals :
    iter 156 447074299666 = 1 ∧ iter 161 4023668696993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447074299666 ↔ P 4023668696993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 447074299666 ≠ iter k 4023668696993 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2960: u = 93347 + 2960*524288 = 1551985827, B = 893943836434, arrivals 105/157. -/
theorem cell18_arrivals :
    iter 105 893943836434 = 1 ∧ iter 157 8045494527905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893943836434 ↔ P 8045494527905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 156, value 2. -/
theorem cell18_meet : iter 156 893943836434 = iter 156 8045494527905 := by
  decide +kernel
/-- Cell 28 at j = 2960: u = 409824419 + 2960*452984832 = 1341244927139, B = 772557078032146, arrivals 373/373. -/
theorem cell28_arrivals :
    iter 373 772557078032146 = 1 ∧ iter 373 6953013702289313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772557078032146 ↔ P 6953013702289313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 1103718862172. -/
theorem cell28_meet : iter 57 772557078032146 = iter 57 6953013702289313 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2960: [1, 2, 5, 9, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6820498 ≠ iter k 61384481 ∧
    iter k 13643794 ≠ iter k 122794145 ∧
    iter k 109119250 ≠ iter k 982073249 ∧
    iter k 1746267922 ≠ iter k 15716411297 ∧
    iter k 6984199954 ≠ iter k 62857799585 ∧
    iter k 447074299666 ≠ iter k 4023668696993 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2960
