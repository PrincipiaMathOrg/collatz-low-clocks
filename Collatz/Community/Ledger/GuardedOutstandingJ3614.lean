set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3614.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3614, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3614 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3614.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3614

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










/-- Cell 0 at j = 3614: u = 0 + 3614*2 = 7228, B = 4163410, arrivals 92/130. -/
theorem cell0_arrivals :
    iter 92 4163410 = 1 ∧ iter 130 37470689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4163410 ↔ P 37470689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4163410 = iter 129 37470689 := by
  decide +kernel
/-- Cell 1 at j = 3614: u = 1 + 3614*4 = 14457, B = 8327314, arrivals 131/93. -/
theorem cell1_arrivals :
    iter 131 8327314 = 1 ∧ iter 93 74945825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8327314 ↔ P 74945825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8327314 = iter 130 74945825 := by
  decide +kernel
/-- Cell 2 at j = 3614: u = 7 + 3614*8 = 28919, B = 16657426, arrivals 132/140. -/
theorem cell2_arrivals :
    iter 132 16657426 = 1 ∧ iter 140 149916833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16657426 ↔ P 149916833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 16657426 = iter 139 149916833 := by
  decide +kernel
/-- Cell 3 at j = 3614: u = 11 + 3614*16 = 57835, B = 33313042, arrivals 125/141. -/
theorem cell3_arrivals :
    iter 125 33313042 = 1 ∧ iter 141 299817377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33313042 ↔ P 299817377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 33313042 = iter 140 299817377 := by
  decide +kernel
/-- Cell 4 at j = 3614: u = 19 + 3614*32 = 115667, B = 66624274, arrivals 58/172. -/
theorem cell4_arrivals :
    iter 58 66624274 = 1 ∧ iter 172 599618465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66624274 ↔ P 599618465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 66624274 = iter 171 599618465 := by
  decide +kernel
/-- Cell 5 at j = 3614: u = 3 + 3614*64 = 231299, B = 133228306, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 133228306 = 1 ∧ iter 127 1199054753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133228306 ↔ P 1199054753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 55, value 253784. -/
theorem cell5_meet : iter 55 133228306 = iter 55 1199054753 := by
  decide +kernel
/-- Cell 6 at j = 3614: u = 99 + 3614*128 = 462691, B = 266510098, arrivals 136/98. -/
theorem cell6_arrivals :
    iter 136 266510098 = 1 ∧ iter 98 2398590881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266510098 ↔ P 2398590881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 266510098 = iter 135 2398590881 := by
  decide +kernel
/-- Cell 7 at j = 3614: u = 35 + 3614*256 = 925219, B = 532926226, arrivals 99/137. -/
theorem cell7_arrivals :
    iter 99 532926226 = 1 ∧ iter 137 4796336033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532926226 ↔ P 4796336033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 532926226 = iter 136 4796336033 := by
  decide +kernel
/-- Cell 8 at j = 3614: u = 419 + 3614*512 = 1850787, B = 1066053394, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1066053394 = 1 ∧ iter 157 9594480545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066053394 ↔ P 9594480545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 120066428. -/
theorem cell8_meet : iter 19 1066053394 = iter 19 9594480545 := by
  decide +kernel
/-- Cell 9 at j = 3614: u = 675 + 3614*1024 = 3701411, B = 2132012818, arrivals 204/131. -/
theorem cell9_arrivals :
    iter 204 2132012818 = 1 ∧ iter 131 19188115361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2132012818 ↔ P 19188115361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2132012818 ≠ iter k 19188115361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3614: u = 163 + 3614*2048 = 7401635, B = 4263341842, arrivals 83/251. -/
theorem cell10_arrivals :
    iter 83 4263341842 = 1 ∧ iter 251 38370076577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4263341842 ↔ P 38370076577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 250, value 2. -/
theorem cell10_meet : iter 250 4263341842 = iter 250 38370076577 := by
  decide +kernel
/-- Cell 11 at j = 3614: u = 1187 + 3614*4096 = 14804131, B = 8527179538, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 8527179538 = 1 ∧ iter 117 76744615841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8527179538 ↔ P 76744615841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 227905265. -/
theorem cell11_meet : iter 29 8527179538 = iter 29 76744615841 := by
  decide +kernel
/-- Cell 12 at j = 3614: u = 7331 + 3614*8192 = 29613219, B = 17057214226, arrivals 180/150. -/
theorem cell12_arrivals :
    iter 180 17057214226 = 1 ∧ iter 150 153514928033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17057214226 ↔ P 153514928033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 17057214226 = iter 179 153514928033 := by
  decide +kernel
/-- Cell 13 at j = 3614: u = 3235 + 3614*16384 = 59215011, B = 34107846418, arrivals 135/170. -/
theorem cell13_arrivals :
    iter 135 34107846418 = 1 ∧ iter 170 306970617761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34107846418 ↔ P 306970617761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34107846418 ≠ iter k 306970617761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3614: u = 11427 + 3614*32768 = 118434979, B = 68218547986, arrivals 209/174. -/
theorem cell14_arrivals :
    iter 209 68218547986 = 1 ∧ iter 174 613966931873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68218547986 ↔ P 613966931873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68218547986 ≠ iter k 613966931873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3614: u = 27811 + 3614*131072 = 473722019, B = 272863883026, arrivals 138/146. -/
theorem cell16_arrivals :
    iter 138 272863883026 = 1 ∧ iter 146 2455774947233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272863883026 ↔ P 2455774947233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 272863883026 = iter 145 2455774947233 := by
  decide +kernel
/-- Cell 17 at j = 3614: u = 224419 + 3614*262144 = 947612835, B = 545824993042, arrivals 147/193. -/
theorem cell17_arrivals :
    iter 147 545824993042 = 1 ∧ iter 193 4912424937377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545824993042 ↔ P 4912424937377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 545824993042 = iter 192 4912424937377 := by
  decide +kernel
/-- Cell 18 at j = 3614: u = 93347 + 3614*524288 = 1894870179, B = 1091445223186, arrivals 148/175. -/
theorem cell18_arrivals :
    iter 148 1091445223186 = 1 ∧ iter 175 9823007008673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091445223186 ↔ P 9823007008673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1091445223186 ≠ iter k 9823007008673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3614: u = 409824419 + 3614*452984832 = 1637497007267, B = 943198276185874, arrivals 145/180. -/
theorem cell28_arrivals :
    iter 145 943198276185874 = 1 ∧ iter 180 8488784485672865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943198276185874 ↔ P 8488784485672865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 943198276185874 ≠ iter k 8488784485672865 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3614: [9, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2132012818 ≠ iter k 19188115361 ∧
    iter k 34107846418 ≠ iter k 306970617761 ∧
    iter k 68218547986 ≠ iter k 613966931873 ∧
    iter k 1091445223186 ≠ iter k 9823007008673 ∧
    iter k 943198276185874 ≠ iter k 8488784485672865 :=
  ⟨cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3614
