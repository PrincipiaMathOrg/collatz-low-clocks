set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1925.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1925, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1925 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1925.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1925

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










/-- Cell 0 at j = 1925: u = 0 + 1925*2 = 3850, B = 2217682, arrivals 94/94. -/
theorem cell0_arrivals :
    iter 94 2217682 = 1 ∧ iter 94 19959137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2217682 ↔ P 19959137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 124886. -/
theorem cell0_meet : iter 20 2217682 = iter 20 19959137 := by
  decide +kernel
/-- Cell 1 at j = 1925: u = 1 + 1925*4 = 7701, B = 4435858, arrivals 95/95. -/
theorem cell1_arrivals :
    iter 95 4435858 = 1 ∧ iter 95 39922721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4435858 ↔ P 39922721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 67, value 1505. -/
theorem cell1_meet : iter 67 4435858 = iter 67 39922721 := by
  decide +kernel
/-- Cell 2 at j = 1925: u = 7 + 1925*8 = 15407, B = 8874514, arrivals 139/185. -/
theorem cell2_arrivals :
    iter 139 8874514 = 1 ∧ iter 185 79870625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8874514 ↔ P 79870625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 184, value 2. -/
theorem cell2_meet : iter 184 8874514 = iter 184 79870625 := by
  decide +kernel
/-- Cell 3 at j = 1925: u = 11 + 1925*16 = 30811, B = 17747218, arrivals 186/83. -/
theorem cell3_arrivals :
    iter 186 17747218 = 1 ∧ iter 83 159724961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17747218 ↔ P 159724961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17747218 ≠ iter k 159724961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1925: u = 19 + 1925*32 = 61619, B = 35492626, arrivals 103/103. -/
theorem cell4_arrivals :
    iter 103 35492626 = 1 ∧ iter 103 319433633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35492626 ↔ P 319433633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 1800875. -/
theorem cell4_meet : iter 36 35492626 = iter 36 319433633 := by
  decide +kernel
/-- Cell 5 at j = 1925: u = 3 + 1925*64 = 123203, B = 70965010, arrivals 142/85. -/
theorem cell5_arrivals :
    iter 142 70965010 = 1 ∧ iter 85 638685089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70965010 ↔ P 638685089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70965010 ≠ iter k 638685089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1925: u = 99 + 1925*128 = 246499, B = 141983506, arrivals 184/132. -/
theorem cell6_arrivals :
    iter 184 141983506 = 1 ∧ iter 132 1277851553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141983506 ↔ P 1277851553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 183, value 2. -/
theorem cell6_meet : iter 183 141983506 = iter 183 1277851553 := by
  decide +kernel
/-- Cell 7 at j = 1925: u = 35 + 1925*256 = 492835, B = 283873042, arrivals 136/133. -/
theorem cell7_arrivals :
    iter 136 283873042 = 1 ∧ iter 133 2554857377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283873042 ↔ P 2554857377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 283873042 ≠ iter k 2554857377 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1925: u = 419 + 1925*512 = 986019, B = 567947026, arrivals 107/172. -/
theorem cell8_arrivals :
    iter 107 567947026 = 1 ∧ iter 172 5111523233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567947026 ↔ P 5111523233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 567947026 ≠ iter k 5111523233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1925: u = 675 + 1925*1024 = 1971875, B = 1135800082, arrivals 119/103. -/
theorem cell9_arrivals :
    iter 119 1135800082 = 1 ∧ iter 103 10222200737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135800082 ↔ P 10222200737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 118, value 2. -/
theorem cell9_meet : iter 118 1135800082 = iter 118 10222200737 := by
  decide +kernel
/-- Cell 10 at j = 1925: u = 163 + 1925*2048 = 3942563, B = 2270916370, arrivals 104/204. -/
theorem cell10_arrivals :
    iter 104 2270916370 = 1 ∧ iter 204 20438247329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2270916370 ↔ P 20438247329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 203, value 2. -/
theorem cell10_meet : iter 203 2270916370 = iter 203 20438247329 := by
  decide +kernel
/-- Cell 11 at j = 1925: u = 1187 + 1925*4096 = 7885987, B = 4542328594, arrivals 175/175. -/
theorem cell11_arrivals :
    iter 175 4542328594 = 1 ∧ iter 175 40880957345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4542328594 ↔ P 40880957345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 8930. -/
theorem cell11_meet : iter 141 4542328594 = iter 141 40880957345 := by
  decide +kernel
/-- Cell 12 at j = 1925: u = 7331 + 1925*8192 = 15776931, B = 9087512338, arrivals 214/176. -/
theorem cell12_arrivals :
    iter 214 9087512338 = 1 ∧ iter 176 81787611041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9087512338 ↔ P 81787611041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 9087512338 = iter 213 81787611041 := by
  decide +kernel
/-- Cell 13 at j = 1925: u = 3235 + 1925*16384 = 31542435, B = 18168442642, arrivals 169/215. -/
theorem cell13_arrivals :
    iter 169 18168442642 = 1 ∧ iter 215 163515983777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18168442642 ↔ P 163515983777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 18168442642 = iter 214 163515983777 := by
  decide +kernel
/-- Cell 14 at j = 1925: u = 11427 + 1925*32768 = 63089827, B = 36339740434, arrivals 178/208. -/
theorem cell14_arrivals :
    iter 178 36339740434 = 1 ∧ iter 208 327057663905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36339740434 ↔ P 327057663905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 36339740434 = iter 207 327057663905 := by
  decide +kernel
/-- Cell 16 at j = 1925: u = 27811 + 1925*131072 = 252341411, B = 145348652818, arrivals 153/180. -/
theorem cell16_arrivals :
    iter 153 145348652818 = 1 ∧ iter 180 1308137875361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145348652818 ↔ P 1308137875361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 145348652818 ≠ iter k 1308137875361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1925: u = 224419 + 1925*262144 = 504851619, B = 290794532626, arrivals 135/219. -/
theorem cell17_arrivals :
    iter 135 290794532626 = 1 ∧ iter 219 2617150793633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290794532626 ↔ P 2617150793633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 218, value 2. -/
theorem cell17_meet : iter 218 290794532626 = iter 218 2617150793633 := by
  decide +kernel
/-- Cell 18 at j = 1925: u = 93347 + 1925*524288 = 1009347747, B = 581384302354, arrivals 285/193. -/
theorem cell18_arrivals :
    iter 285 581384302354 = 1 ∧ iter 193 5232458721185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581384302354 ↔ P 5232458721185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 284, value 2. -/
theorem cell18_meet : iter 284 581384302354 = iter 284 5232458721185 := by
  decide +kernel
/-- Cell 28 at j = 1925: u = 409824419 + 1925*452984832 = 872405626019, B = 502505640587026, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 502505640587026 = 1 ∧ iter 225 4522550765283233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502505640587026 ↔ P 4522550765283233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 100, value 3513332. -/
theorem cell28_meet : iter 100 502505640587026 = iter 100 4522550765283233 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1925: [3, 5, 7, 8, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17747218 ≠ iter k 159724961 ∧
    iter k 70965010 ≠ iter k 638685089 ∧
    iter k 283873042 ≠ iter k 2554857377 ∧
    iter k 567947026 ≠ iter k 5111523233 ∧
    iter k 145348652818 ≠ iter k 1308137875361 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1925
