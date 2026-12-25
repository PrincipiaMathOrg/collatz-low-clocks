set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2614.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2614, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2614 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2614.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2614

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










/-- Cell 0 at j = 2614: u = 0 + 2614*2 = 5228, B = 3011410, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 3011410 = 1 ∧ iter 82 27102689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3011410 ↔ P 27102689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 12089. -/
theorem cell0_meet : iter 46 3011410 = iter 46 27102689 := by
  decide +kernel
/-- Cell 1 at j = 2614: u = 1 + 2614*4 = 10457, B = 6023314, arrivals 48/83. -/
theorem cell1_arrivals :
    iter 48 6023314 = 1 ∧ iter 83 54209825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6023314 ↔ P 54209825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6023314 ≠ iter k 54209825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2614: u = 7 + 2614*8 = 20919, B = 12049426, arrivals 149/149. -/
theorem cell2_arrivals :
    iter 149 12049426 = 1 ∧ iter 149 108444833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12049426 ↔ P 108444833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 533. -/
theorem cell2_meet : iter 127 12049426 = iter 127 108444833 := by
  decide +kernel
/-- Cell 3 at j = 2614: u = 11 + 2614*16 = 41835, B = 24097042, arrivals 131/169. -/
theorem cell3_arrivals :
    iter 131 24097042 = 1 ∧ iter 169 216873377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24097042 ↔ P 216873377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 24097042 = iter 168 216873377 := by
  decide +kernel
/-- Cell 4 at j = 2614: u = 19 + 2614*32 = 83667, B = 48192274, arrivals 113/151. -/
theorem cell4_arrivals :
    iter 113 48192274 = 1 ∧ iter 151 433730465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48192274 ↔ P 433730465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 48192274 = iter 150 433730465 := by
  decide +kernel
/-- Cell 5 at j = 2614: u = 3 + 2614*64 = 167299, B = 96364306, arrivals 87/171. -/
theorem cell5_arrivals :
    iter 87 96364306 = 1 ∧ iter 171 867278753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96364306 ↔ P 867278753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 96364306 = iter 170 867278753 := by
  decide +kernel
/-- Cell 6 at j = 2614: u = 99 + 2614*128 = 334691, B = 192782098, arrivals 107/115. -/
theorem cell6_arrivals :
    iter 107 192782098 = 1 ∧ iter 115 1735038881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192782098 ↔ P 1735038881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 192782098 = iter 114 1735038881 := by
  decide +kernel
/-- Cell 7 at j = 2614: u = 35 + 2614*256 = 669219, B = 385470226, arrivals 181/116. -/
theorem cell7_arrivals :
    iter 181 385470226 = 1 ∧ iter 116 3469232033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385470226 ↔ P 3469232033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 385470226 ≠ iter k 3469232033 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2614: u = 419 + 2614*512 = 1338787, B = 771141394, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 771141394 = 1 ∧ iter 117 6940272545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771141394 ↔ P 6940272545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 13740158. -/
theorem cell8_meet : iter 28 771141394 = iter 28 6940272545 := by
  decide +kernel
/-- Cell 9 at j = 2614: u = 675 + 2614*1024 = 2677411, B = 1542188818, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1542188818 = 1 ∧ iter 118 13879699361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1542188818 ↔ P 13879699361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 70, value 196067. -/
theorem cell9_meet : iter 70 1542188818 = iter 70 13879699361 := by
  decide +kernel
/-- Cell 10 at j = 2614: u = 163 + 2614*2048 = 5353635, B = 3083693842, arrivals 203/206. -/
theorem cell10_arrivals :
    iter 203 3083693842 = 1 ∧ iter 206 27753244577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3083693842 ↔ P 27753244577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3083693842 ≠ iter k 27753244577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2614: u = 1187 + 2614*4096 = 10708131, B = 6167883538, arrivals 93/93. -/
theorem cell11_arrivals :
    iter 93 6167883538 = 1 ∧ iter 93 55510951841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6167883538 ↔ P 55510951841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 7727276. -/
theorem cell11_meet : iter 35 6167883538 = iter 35 55510951841 := by
  decide +kernel
/-- Cell 12 at j = 2614: u = 7331 + 2614*8192 = 21421219, B = 12338622226, arrivals 159/121. -/
theorem cell12_arrivals :
    iter 159 12338622226 = 1 ∧ iter 121 111047600033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12338622226 ↔ P 111047600033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 12338622226 = iter 158 111047600033 := by
  decide +kernel
/-- Cell 13 at j = 2614: u = 3235 + 2614*16384 = 42831011, B = 24670662418, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 24670662418 = 1 ∧ iter 187 222035961761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24670662418 ↔ P 222035961761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 1010. -/
theorem cell13_meet : iter 145 24670662418 = iter 145 222035961761 := by
  decide +kernel
/-- Cell 14 at j = 2614: u = 11427 + 2614*32768 = 85666979, B = 49344179986, arrivals 161/207. -/
theorem cell14_arrivals :
    iter 161 49344179986 = 1 ∧ iter 207 444097619873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49344179986 ↔ P 444097619873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 206, value 2. -/
theorem cell14_meet : iter 206 49344179986 = iter 206 444097619873 := by
  decide +kernel
/-- Cell 16 at j = 2614: u = 27811 + 2614*131072 = 342650019, B = 197366411026, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 197366411026 = 1 ∧ iter 190 1776297699233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197366411026 ↔ P 1776297699233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 494530940. -/
theorem cell16_meet : iter 34 197366411026 = iter 34 1776297699233 := by
  decide +kernel
/-- Cell 17 at j = 2614: u = 224419 + 2614*262144 = 685468835, B = 394830049042, arrivals 164/164. -/
theorem cell17_arrivals :
    iter 164 394830049042 = 1 ∧ iter 164 3553470441377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394830049042 ↔ P 3553470441377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 38. -/
theorem cell17_meet : iter 149 394830049042 = iter 149 3553470441377 := by
  decide +kernel
/-- Cell 18 at j = 2614: u = 93347 + 2614*524288 = 1370582179, B = 789455335186, arrivals 203/203. -/
theorem cell18_arrivals :
    iter 203 789455335186 = 1 ∧ iter 203 7105098016673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789455335186 ↔ P 7105098016673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 79, value 196031. -/
theorem cell18_meet : iter 79 789455335186 = iter 79 7105098016673 := by
  decide +kernel
/-- Cell 28 at j = 2614: u = 409824419 + 2614*452984832 = 1184512175267, B = 682279012953874, arrivals 254/170. -/
theorem cell28_arrivals :
    iter 254 682279012953874 = 1 ∧ iter 170 6140511116584865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682279012953874 ↔ P 6140511116584865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 682279012953874 = iter 253 6140511116584865 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2614: [1, 7, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6023314 ≠ iter k 54209825 ∧
    iter k 385470226 ≠ iter k 3469232033 ∧
    iter k 3083693842 ≠ iter k 27753244577 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ2614
