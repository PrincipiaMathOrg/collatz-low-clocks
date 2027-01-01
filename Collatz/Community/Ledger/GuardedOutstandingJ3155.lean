set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3155.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3155, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3155 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3155.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3155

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










/-- Cell 0 at j = 3155: u = 0 + 3155*2 = 6310, B = 3634642, arrivals 76/76. -/
theorem cell0_arrivals :
    iter 76 3634642 = 1 ∧ iter 76 32711777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3634642 ↔ P 32711777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 204680. -/
theorem cell0_meet : iter 20 3634642 = iter 20 32711777 := by
  decide +kernel
/-- Cell 1 at j = 3155: u = 1 + 3155*4 = 12621, B = 7269778, arrivals 134/69. -/
theorem cell1_arrivals :
    iter 134 7269778 = 1 ∧ iter 69 65428001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7269778 ↔ P 65428001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7269778 ≠ iter k 65428001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3155: u = 7 + 3155*8 = 25247, B = 14542354, arrivals 135/146. -/
theorem cell2_arrivals :
    iter 135 14542354 = 1 ∧ iter 146 130881185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14542354 ↔ P 130881185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14542354 ≠ iter k 130881185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3155: u = 11 + 3155*16 = 50491, B = 29082898, arrivals 109/117. -/
theorem cell3_arrivals :
    iter 109 29082898 = 1 ∧ iter 117 261746081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29082898 ↔ P 261746081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 29082898 = iter 116 261746081 := by
  decide +kernel
/-- Cell 4 at j = 3155: u = 19 + 3155*32 = 100979, B = 58163986, arrivals 118/118. -/
theorem cell4_arrivals :
    iter 118 58163986 = 1 ∧ iter 118 523475873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58163986 ↔ P 523475873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 7470245. -/
theorem cell4_meet : iter 41 58163986 = iter 41 523475873 := by
  decide +kernel
/-- Cell 5 at j = 3155: u = 3 + 3155*64 = 201923, B = 116307730, arrivals 73/195. -/
theorem cell5_arrivals :
    iter 73 116307730 = 1 ∧ iter 195 1046769569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116307730 ↔ P 1046769569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 116307730 = iter 194 1046769569 := by
  decide +kernel
/-- Cell 6 at j = 3155: u = 99 + 3155*128 = 403939, B = 232668946, arrivals 134/150. -/
theorem cell6_arrivals :
    iter 134 232668946 = 1 ∧ iter 150 2094020513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232668946 ↔ P 2094020513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 232668946 = iter 149 2094020513 := by
  decide +kernel
/-- Cell 7 at j = 3155: u = 35 + 3155*256 = 807715, B = 465243922, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 465243922 = 1 ∧ iter 113 4187195297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465243922 ↔ P 4187195297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 157197125. -/
theorem cell7_meet : iter 19 465243922 = iter 19 4187195297 := by
  decide +kernel
/-- Cell 8 at j = 3155: u = 419 + 3155*512 = 1615779, B = 930688786, arrivals 84/236. -/
theorem cell8_arrivals :
    iter 84 930688786 = 1 ∧ iter 236 8376199073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930688786 ↔ P 8376199073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 235, value 2. -/
theorem cell8_meet : iter 235 930688786 = iter 235 8376199073 := by
  decide +kernel
/-- Cell 9 at j = 3155: u = 675 + 3155*1024 = 3231395, B = 1861283602, arrivals 115/153. -/
theorem cell9_arrivals :
    iter 115 1861283602 = 1 ∧ iter 153 16751552417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1861283602 ↔ P 16751552417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 1861283602 = iter 152 16751552417 := by
  decide +kernel
/-- Cell 10 at j = 3155: u = 163 + 3155*2048 = 6461603, B = 3721883410, arrivals 78/143. -/
theorem cell10_arrivals :
    iter 78 3721883410 = 1 ∧ iter 143 33496950689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3721883410 ↔ P 33496950689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3721883410 ≠ iter k 33496950689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3155: u = 1187 + 3155*4096 = 12924067, B = 7444262674, arrivals 117/139. -/
theorem cell11_arrivals :
    iter 117 7444262674 = 1 ∧ iter 139 66998364065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7444262674 ↔ P 66998364065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 7444262674 = iter 138 66998364065 := by
  decide +kernel
/-- Cell 12 at j = 3155: u = 7331 + 3155*8192 = 25853091, B = 14891380498, arrivals 126/140. -/
theorem cell12_arrivals :
    iter 126 14891380498 = 1 ∧ iter 140 134022424481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14891380498 ↔ P 134022424481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 14891380498 = iter 139 134022424481 := by
  decide +kernel
/-- Cell 13 at j = 3155: u = 3235 + 3155*16384 = 51694755, B = 29776178962, arrivals 108/119. -/
theorem cell13_arrivals :
    iter 108 29776178962 = 1 ∧ iter 119 267985610657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29776178962 ↔ P 267985610657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29776178962 ≠ iter k 267985610657 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3155: u = 11427 + 3155*32768 = 103394467, B = 59555213074, arrivals 109/128. -/
theorem cell14_arrivals :
    iter 109 59555213074 = 1 ∧ iter 128 535996917665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59555213074 ↔ P 535996917665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59555213074 ≠ iter k 535996917665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3155: u = 27811 + 3155*131072 = 413559971, B = 238210543378, arrivals 233/233. -/
theorem cell16_arrivals :
    iter 233 238210543378 = 1 ∧ iter 233 2143894890401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238210543378 ↔ P 2143894890401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1061105771. -/
theorem cell16_meet : iter 30 238210543378 = iter 30 2143894890401 := by
  decide +kernel
/-- Cell 17 at j = 3155: u = 224419 + 3155*262144 = 827288739, B = 476518313746, arrivals 150/150. -/
theorem cell17_arrivals :
    iter 150 476518313746 = 1 ∧ iter 150 4288664823713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476518313746 ↔ P 4288664823713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 77, value 1419896. -/
theorem cell17_meet : iter 77 476518313746 = iter 77 4288664823713 := by
  decide +kernel
/-- Cell 18 at j = 3155: u = 93347 + 3155*524288 = 1654221987, B = 952831864594, arrivals 170/170. -/
theorem cell18_arrivals :
    iter 170 952831864594 = 1 ∧ iter 170 8575486781345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952831864594 ↔ P 8575486781345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 114, value 24011. -/
theorem cell18_meet : iter 114 952831864594 = iter 114 8575486781345 := by
  decide +kernel
/-- Cell 28 at j = 3155: u = 409824419 + 3155*452984832 = 1429576969379, B = 823436334362386, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 823436334362386 = 1 ∧ iter 167 7410927009261473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823436334362386 ↔ P 7410927009261473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 118, value 144092. -/
theorem cell28_meet : iter 118 823436334362386 = iter 118 7410927009261473 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3155: [1, 2, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7269778 ≠ iter k 65428001 ∧
    iter k 14542354 ≠ iter k 130881185 ∧
    iter k 3721883410 ≠ iter k 33496950689 ∧
    iter k 29776178962 ≠ iter k 267985610657 ∧
    iter k 59555213074 ≠ iter k 535996917665 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3155
