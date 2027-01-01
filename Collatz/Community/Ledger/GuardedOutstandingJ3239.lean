set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3239.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3239, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3239 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3239.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3239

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










/-- Cell 0 at j = 3239: u = 0 + 3239*2 = 6478, B = 3731410, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3731410 = 1 ∧ iter 106 33582689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3731410 ↔ P 33582689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 797834. -/
theorem cell0_meet : iter 26 3731410 = iter 26 33582689 := by
  decide +kernel
/-- Cell 1 at j = 3239: u = 1 + 3239*4 = 12957, B = 7463314, arrivals 77/199. -/
theorem cell1_arrivals :
    iter 77 7463314 = 1 ∧ iter 199 67169825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7463314 ↔ P 67169825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 198, value 2. -/
theorem cell1_meet : iter 198 7463314 = iter 198 67169825 := by
  decide +kernel
/-- Cell 2 at j = 3239: u = 7 + 3239*8 = 25919, B = 14929426, arrivals 108/108. -/
theorem cell2_arrivals :
    iter 108 14929426 = 1 ∧ iter 108 134364833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14929426 ↔ P 134364833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 1891640. -/
theorem cell2_meet : iter 22 14929426 = iter 22 134364833 := by
  decide +kernel
/-- Cell 3 at j = 3239: u = 11 + 3239*16 = 51835, B = 29857042, arrivals 182/109. -/
theorem cell3_arrivals :
    iter 182 29857042 = 1 ∧ iter 109 268713377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29857042 ↔ P 268713377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29857042 ≠ iter k 268713377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3239: u = 19 + 3239*32 = 103667, B = 59712274, arrivals 110/183. -/
theorem cell4_arrivals :
    iter 110 59712274 = 1 ∧ iter 183 537410465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59712274 ↔ P 537410465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59712274 ≠ iter k 537410465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3239: u = 3 + 3239*64 = 207299, B = 119404306, arrivals 111/184. -/
theorem cell5_arrivals :
    iter 111 119404306 = 1 ∧ iter 184 1074638753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119404306 ↔ P 1074638753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119404306 ≠ iter k 1074638753 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3239: u = 99 + 3239*128 = 414691, B = 238862098, arrivals 158/185. -/
theorem cell6_arrivals :
    iter 158 238862098 = 1 ∧ iter 185 2149758881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238862098 ↔ P 2149758881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 238862098 ≠ iter k 2149758881 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3239: u = 35 + 3239*256 = 829219, B = 477630226, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 477630226 = 1 ∧ iter 121 4298672033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477630226 ↔ P 4298672033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 73, value 22772. -/
theorem cell7_meet : iter 73 477630226 = iter 73 4298672033 := by
  decide +kernel
/-- Cell 8 at j = 3239: u = 419 + 3239*512 = 1658787, B = 955461394, arrivals 84/130. -/
theorem cell8_arrivals :
    iter 84 955461394 = 1 ∧ iter 130 8599152545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955461394 ↔ P 8599152545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 955461394 = iter 129 8599152545 := by
  decide +kernel
/-- Cell 9 at j = 3239: u = 675 + 3239*1024 = 3317411, B = 1910828818, arrivals 115/104. -/
theorem cell9_arrivals :
    iter 115 1910828818 = 1 ∧ iter 104 17197459361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1910828818 ↔ P 17197459361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1910828818 ≠ iter k 17197459361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3239: u = 163 + 3239*2048 = 6633635, B = 3820973842, arrivals 116/135. -/
theorem cell10_arrivals :
    iter 116 3820973842 = 1 ∧ iter 135 34388764577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3820973842 ↔ P 34388764577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3820973842 ≠ iter k 34388764577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3239: u = 1187 + 3239*4096 = 13268131, B = 7642443538, arrivals 185/106. -/
theorem cell11_arrivals :
    iter 185 7642443538 = 1 ∧ iter 106 68781991841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7642443538 ↔ P 68781991841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7642443538 ≠ iter k 68781991841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3239: u = 7331 + 3239*8192 = 26541219, B = 15287742226, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 15287742226 = 1 ∧ iter 134 137589680033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15287742226 ↔ P 137589680033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 86, value 194582. -/
theorem cell12_meet : iter 86 15287742226 = iter 86 137589680033 := by
  decide +kernel
/-- Cell 13 at j = 3239: u = 3235 + 3239*16384 = 53071011, B = 30568902418, arrivals 192/192. -/
theorem cell13_arrivals :
    iter 192 30568902418 = 1 ∧ iter 192 275120121761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30568902418 ↔ P 275120121761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 115283. -/
theorem cell13_meet : iter 83 30568902418 = iter 83 275120121761 := by
  decide +kernel
/-- Cell 14 at j = 3239: u = 11427 + 3239*32768 = 106146979, B = 61140659986, arrivals 212/269. -/
theorem cell14_arrivals :
    iter 212 61140659986 = 1 ∧ iter 269 550265939873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61140659986 ↔ P 550265939873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61140659986 ≠ iter k 550265939873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3239: u = 27811 + 3239*131072 = 424570019, B = 244552331026, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 244552331026 = 1 ∧ iter 195 2200970979233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244552331026 ↔ P 2200970979233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 363118394. -/
theorem cell16_meet : iter 30 244552331026 = iter 30 2200970979233 := by
  decide +kernel
/-- Cell 17 at j = 3239: u = 224419 + 3239*262144 = 849308835, B = 489201889042, arrivals 131/131. -/
theorem cell17_arrivals :
    iter 131 489201889042 = 1 ∧ iter 131 4402817001377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489201889042 ↔ P 4402817001377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 83, value 68330. -/
theorem cell17_meet : iter 83 489201889042 = iter 83 4402817001377 := by
  decide +kernel
/-- Cell 18 at j = 3239: u = 93347 + 3239*524288 = 1698262179, B = 978199015186, arrivals 216/197. -/
theorem cell18_arrivals :
    iter 216 978199015186 = 1 ∧ iter 197 8803791136673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978199015186 ↔ P 8803791136673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 978199015186 ≠ iter k 8803791136673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3239: u = 409824419 + 3239*452984832 = 1467627695267, B = 845353552473874, arrivals 267/229. -/
theorem cell28_arrivals :
    iter 267 845353552473874 = 1 ∧ iter 229 7608181972264865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845353552473874 ↔ P 7608181972264865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 845353552473874 = iter 266 7608181972264865 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3239: [3, 4, 5, 6, 9, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29857042 ≠ iter k 268713377 ∧
    iter k 59712274 ≠ iter k 537410465 ∧
    iter k 119404306 ≠ iter k 1074638753 ∧
    iter k 238862098 ≠ iter k 2149758881 ∧
    iter k 1910828818 ≠ iter k 17197459361 ∧
    iter k 3820973842 ≠ iter k 34388764577 ∧
    iter k 7642443538 ≠ iter k 68781991841 ∧
    iter k 61140659986 ≠ iter k 550265939873 ∧
    iter k 978199015186 ≠ iter k 8803791136673 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3239
