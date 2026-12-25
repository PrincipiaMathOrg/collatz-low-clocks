set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2778.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2778, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2778 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2778.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2778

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










/-- Cell 0 at j = 2778: u = 0 + 2778*2 = 5556, B = 3200338, arrivals 239/82. -/
theorem cell0_arrivals :
    iter 239 3200338 = 1 ∧ iter 82 28803041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3200338 ↔ P 28803041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3200338 ≠ iter k 28803041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2778: u = 1 + 2778*4 = 11113, B = 6401170, arrivals 99/156. -/
theorem cell1_arrivals :
    iter 99 6401170 = 1 ∧ iter 156 57610529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6401170 ↔ P 57610529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6401170 ≠ iter k 57610529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2778: u = 7 + 2778*8 = 22231, B = 12805138, arrivals 84/176. -/
theorem cell2_arrivals :
    iter 84 12805138 = 1 ∧ iter 176 115246241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12805138 ↔ P 115246241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 12805138 = iter 175 115246241 := by
  decide +kernel
/-- Cell 3 at j = 2778: u = 11 + 2778*16 = 44459, B = 25608466, arrivals 185/120. -/
theorem cell3_arrivals :
    iter 185 25608466 = 1 ∧ iter 120 230476193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25608466 ↔ P 230476193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25608466 ≠ iter k 230476193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2778: u = 19 + 2778*32 = 88915, B = 51215122, arrivals 105/178. -/
theorem cell4_arrivals :
    iter 105 51215122 = 1 ∧ iter 178 460936097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51215122 ↔ P 460936097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51215122 ≠ iter k 460936097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2778: u = 3 + 2778*64 = 177795, B = 102410002, arrivals 87/187. -/
theorem cell5_arrivals :
    iter 87 102410002 = 1 ∧ iter 187 921690017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102410002 ↔ P 921690017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 102410002 = iter 186 921690017 := by
  decide +kernel
/-- Cell 6 at j = 2778: u = 99 + 2778*128 = 355683, B = 204873490, arrivals 142/180. -/
theorem cell6_arrivals :
    iter 142 204873490 = 1 ∧ iter 180 1843861409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204873490 ↔ P 1843861409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 204873490 = iter 179 1843861409 := by
  decide +kernel
/-- Cell 7 at j = 2778: u = 35 + 2778*256 = 711203, B = 409653010, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 409653010 = 1 ∧ iter 108 3686877089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409653010 ↔ P 3686877089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 52, value 231212. -/
theorem cell7_meet : iter 52 409653010 = iter 52 3686877089 := by
  decide +kernel
/-- Cell 8 at j = 2778: u = 419 + 2778*512 = 1422755, B = 819506962, arrivals 144/190. -/
theorem cell8_arrivals :
    iter 144 819506962 = 1 ∧ iter 190 7375562657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819506962 ↔ P 7375562657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 819506962 = iter 189 7375562657 := by
  decide +kernel
/-- Cell 9 at j = 2778: u = 675 + 2778*1024 = 2845347, B = 1638919954, arrivals 145/137. -/
theorem cell9_arrivals :
    iter 145 1638919954 = 1 ∧ iter 137 14750279585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1638919954 ↔ P 14750279585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 1638919954 = iter 144 14750279585 := by
  decide +kernel
/-- Cell 10 at j = 2778: u = 163 + 2778*2048 = 5689507, B = 3277156114, arrivals 165/92. -/
theorem cell10_arrivals :
    iter 165 3277156114 = 1 ∧ iter 92 29494405025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3277156114 ↔ P 29494405025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3277156114 ≠ iter k 29494405025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2778: u = 1187 + 2778*4096 = 11379875, B = 6554808082, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6554808082 = 1 ∧ iter 185 58993272737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6554808082 ↔ P 58993272737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 87594923. -/
theorem cell11_meet : iter 30 6554808082 = iter 30 58993272737 := by
  decide +kernel
/-- Cell 12 at j = 2778: u = 7331 + 2778*8192 = 22764707, B = 13112471314, arrivals 121/162. -/
theorem cell12_arrivals :
    iter 121 13112471314 = 1 ∧ iter 162 118012241825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13112471314 ↔ P 118012241825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13112471314 ≠ iter k 118012241825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2778: u = 3235 + 2778*16384 = 45517987, B = 26218360594, arrivals 95/244. -/
theorem cell13_arrivals :
    iter 95 26218360594 = 1 ∧ iter 244 235965245345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26218360594 ↔ P 235965245345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26218360594 ≠ iter k 235965245345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2778: u = 11427 + 2778*32768 = 91040931, B = 52439576338, arrivals 150/131. -/
theorem cell14_arrivals :
    iter 150 52439576338 = 1 ∧ iter 131 471956187041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52439576338 ↔ P 471956187041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52439576338 ≠ iter k 471956187041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2778: u = 27811 + 2778*131072 = 364145827, B = 209747996434, arrivals 182/190. -/
theorem cell16_arrivals :
    iter 182 209747996434 = 1 ∧ iter 190 1887731967905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209747996434 ↔ P 1887731967905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 209747996434 = iter 189 1887731967905 := by
  decide +kernel
/-- Cell 17 at j = 2778: u = 224419 + 2778*262144 = 728460451, B = 419593219858, arrivals 199/167. -/
theorem cell17_arrivals :
    iter 199 419593219858 = 1 ∧ iter 167 3776338978721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419593219858 ↔ P 3776338978721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 419593219858 = iter 198 3776338978721 := by
  decide +kernel
/-- Cell 18 at j = 2778: u = 93347 + 2778*524288 = 1456565411, B = 838981676818, arrivals 168/127. -/
theorem cell18_arrivals :
    iter 168 838981676818 = 1 ∧ iter 127 7550835091361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838981676818 ↔ P 7550835091361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 838981676818 ≠ iter k 7550835091361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2778: u = 409824419 + 2778*452984832 = 1258801687715, B = 725069772123922, arrivals 262/341. -/
theorem cell28_arrivals :
    iter 262 725069772123922 = 1 ∧ iter 341 6525627949115297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725069772123922 ↔ P 6525627949115297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 725069772123922 ≠ iter k 6525627949115297 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2778: [0, 1, 3, 4, 10, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3200338 ≠ iter k 28803041 ∧
    iter k 6401170 ≠ iter k 57610529 ∧
    iter k 25608466 ≠ iter k 230476193 ∧
    iter k 51215122 ≠ iter k 460936097 ∧
    iter k 3277156114 ≠ iter k 29494405025 ∧
    iter k 13112471314 ≠ iter k 118012241825 ∧
    iter k 26218360594 ≠ iter k 235965245345 ∧
    iter k 52439576338 ≠ iter k 471956187041 ∧
    iter k 838981676818 ≠ iter k 7550835091361 ∧
    iter k 725069772123922 ≠ iter k 6525627949115297 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2778
