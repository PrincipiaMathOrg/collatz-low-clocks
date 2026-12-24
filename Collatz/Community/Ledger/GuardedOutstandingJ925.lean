set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 925.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 925, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 925 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 925.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ925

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










/-- Cell 0 at j = 925: u = 0 + 925*2 = 1850, B = 1065682, arrivals 82/128. -/
theorem cell0_arrivals :
    iter 82 1065682 = 1 ∧ iter 128 9591137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065682 ↔ P 9591137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 1065682 = iter 127 9591137 := by
  decide +kernel
/-- Cell 1 at j = 925: u = 1 + 925*4 = 3701, B = 2131858, arrivals 129/99. -/
theorem cell1_arrivals :
    iter 129 2131858 = 1 ∧ iter 99 19186721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2131858 ↔ P 19186721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 2131858 = iter 128 19186721 := by
  decide +kernel
/-- Cell 2 at j = 925: u = 7 + 925*8 = 7407, B = 4266514, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 4266514 = 1 ∧ iter 92 38398625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4266514 ↔ P 38398625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 51374. -/
theorem cell2_meet : iter 46 4266514 = iter 46 38398625 := by
  decide +kernel
/-- Cell 3 at j = 925: u = 11 + 925*16 = 14811, B = 8531218, arrivals 101/142. -/
theorem cell3_arrivals :
    iter 101 8531218 = 1 ∧ iter 142 76780961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8531218 ↔ P 76780961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8531218 ≠ iter k 76780961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 925: u = 19 + 925*32 = 29619, B = 17060626, arrivals 102/105. -/
theorem cell4_arrivals :
    iter 102 17060626 = 1 ∧ iter 105 153545633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17060626 ↔ P 153545633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17060626 ≠ iter k 153545633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 925: u = 3 + 925*64 = 59203, B = 34101010, arrivals 187/152. -/
theorem cell5_arrivals :
    iter 187 34101010 = 1 ∧ iter 152 306909089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34101010 ↔ P 306909089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34101010 ≠ iter k 306909089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 925: u = 99 + 925*128 = 118499, B = 68255506, arrivals 115/104. -/
theorem cell6_arrivals :
    iter 115 68255506 = 1 ∧ iter 104 614299553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68255506 ↔ P 614299553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 68255506 ≠ iter k 614299553 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 925: u = 35 + 925*256 = 236835, B = 136417042, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 136417042 = 1 ∧ iter 89 1227753377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136417042 ↔ P 1227753377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 56, value 14438. -/
theorem cell7_meet : iter 56 136417042 = iter 56 1227753377 := by
  decide +kernel
/-- Cell 8 at j = 925: u = 419 + 925*512 = 474019, B = 273035026, arrivals 155/163. -/
theorem cell8_arrivals :
    iter 155 273035026 = 1 ∧ iter 163 2457315233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273035026 ↔ P 2457315233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 273035026 = iter 162 2457315233 := by
  decide +kernel
/-- Cell 9 at j = 925: u = 675 + 925*1024 = 947875, B = 545976082, arrivals 248/107. -/
theorem cell9_arrivals :
    iter 248 545976082 = 1 ∧ iter 107 4913784737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545976082 ↔ P 4913784737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 545976082 ≠ iter k 4913784737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 925: u = 163 + 925*2048 = 1894563, B = 1091268370, arrivals 76/184. -/
theorem cell10_arrivals :
    iter 76 1091268370 = 1 ∧ iter 184 9821415329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091268370 ↔ P 9821415329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 1091268370 = iter 183 9821415329 := by
  decide +kernel
/-- Cell 11 at j = 925: u = 1187 + 925*4096 = 3789987, B = 2183032594, arrivals 166/101. -/
theorem cell11_arrivals :
    iter 166 2183032594 = 1 ∧ iter 101 19647293345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2183032594 ↔ P 19647293345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2183032594 ≠ iter k 19647293345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 925: u = 7331 + 925*8192 = 7584931, B = 4368920338, arrivals 78/78. -/
theorem cell12_arrivals :
    iter 78 4368920338 = 1 ∧ iter 78 39320283041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4368920338 ↔ P 39320283041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 46, value 1948328. -/
theorem cell12_meet : iter 46 4368920338 = iter 46 39320283041 := by
  decide +kernel
/-- Cell 13 at j = 925: u = 3235 + 925*16384 = 15158435, B = 8731258642, arrivals 160/168. -/
theorem cell13_arrivals :
    iter 160 8731258642 = 1 ∧ iter 168 78581327777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8731258642 ↔ P 78581327777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 8731258642 = iter 167 78581327777 := by
  decide +kernel
/-- Cell 14 at j = 925: u = 11427 + 925*32768 = 30321827, B = 17465372434, arrivals 226/234. -/
theorem cell14_arrivals :
    iter 226 17465372434 = 1 ∧ iter 234 157188351905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17465372434 ↔ P 157188351905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 17465372434 = iter 233 157188351905 := by
  decide +kernel
/-- Cell 16 at j = 925: u = 27811 + 925*131072 = 121269411, B = 69851180818, arrivals 98/163. -/
theorem cell16_arrivals :
    iter 98 69851180818 = 1 ∧ iter 163 628660627361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69851180818 ↔ P 628660627361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 69851180818 ≠ iter k 628660627361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 925: u = 224419 + 925*262144 = 242707619, B = 139799588626, arrivals 83/153. -/
theorem cell17_arrivals :
    iter 83 139799588626 = 1 ∧ iter 153 1258196297633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139799588626 ↔ P 1258196297633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 139799588626 = iter 152 1258196297633 := by
  decide +kernel
/-- Cell 18 at j = 925: u = 93347 + 925*524288 = 485059747, B = 279394414354, arrivals 100/238. -/
theorem cell18_arrivals :
    iter 100 279394414354 = 1 ∧ iter 238 2514549729185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279394414354 ↔ P 2514549729185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 237, value 2. -/
theorem cell18_meet : iter 237 279394414354 = iter 237 2514549729185 := by
  decide +kernel
/-- Cell 28 at j = 925: u = 409824419 + 925*452984832 = 419420794019, B = 241586377355026, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 241586377355026 = 1 ∧ iter 189 2174277396195233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241586377355026 ↔ P 2174277396195233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 10640577836. -/
theorem cell28_meet : iter 43 241586377355026 = iter 43 2174277396195233 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 925: [3, 4, 5, 6, 9, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8531218 ≠ iter k 76780961 ∧
    iter k 17060626 ≠ iter k 153545633 ∧
    iter k 34101010 ≠ iter k 306909089 ∧
    iter k 68255506 ≠ iter k 614299553 ∧
    iter k 545976082 ≠ iter k 4913784737 ∧
    iter k 2183032594 ≠ iter k 19647293345 ∧
    iter k 69851180818 ≠ iter k 628660627361 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ925
