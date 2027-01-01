set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3133.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3133, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3133 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3133.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3133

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










/-- Cell 0 at j = 3133: u = 0 + 3133*2 = 6266, B = 3609298, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 3609298 = 1 ∧ iter 95 32483681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3609298 ↔ P 32483681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 19316. -/
theorem cell0_meet : iter 44 3609298 = iter 44 32483681 := by
  decide +kernel
/-- Cell 1 at j = 3133: u = 1 + 3133*4 = 12533, B = 7219090, arrivals 153/153. -/
theorem cell1_arrivals :
    iter 153 7219090 = 1 ∧ iter 153 64971809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7219090 ↔ P 64971809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 6113. -/
theorem cell1_meet : iter 53 7219090 = iter 53 64971809 := by
  decide +kernel
/-- Cell 2 at j = 3133: u = 7 + 3133*8 = 25071, B = 14440978, arrivals 65/135. -/
theorem cell2_arrivals :
    iter 65 14440978 = 1 ∧ iter 135 129968801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14440978 ↔ P 129968801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14440978 = iter 134 129968801 := by
  decide +kernel
/-- Cell 3 at j = 3133: u = 11 + 3133*16 = 50139, B = 28880146, arrivals 98/128. -/
theorem cell3_arrivals :
    iter 98 28880146 = 1 ∧ iter 128 259921313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28880146 ↔ P 259921313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 28880146 = iter 127 259921313 := by
  decide +kernel
/-- Cell 4 at j = 3133: u = 19 + 3133*32 = 100275, B = 57758482, arrivals 129/183. -/
theorem cell4_arrivals :
    iter 129 57758482 = 1 ∧ iter 183 519826337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57758482 ↔ P 519826337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 57758482 = iter 182 519826337 := by
  decide +kernel
/-- Cell 5 at j = 3133: u = 3 + 3133*64 = 200515, B = 115496722, arrivals 165/119. -/
theorem cell5_arrivals :
    iter 165 115496722 = 1 ∧ iter 119 1039470497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115496722 ↔ P 1039470497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 115496722 = iter 164 1039470497 := by
  decide +kernel
/-- Cell 6 at j = 3133: u = 99 + 3133*128 = 401123, B = 231046930, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 231046930 = 1 ∧ iter 85 2079422369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231046930 ↔ P 2079422369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 17408. -/
theorem cell6_meet : iter 66 231046930 = iter 66 2079422369 := by
  decide +kernel
/-- Cell 7 at j = 3133: u = 35 + 3133*256 = 802083, B = 461999890, arrivals 94/178. -/
theorem cell7_arrivals :
    iter 94 461999890 = 1 ∧ iter 178 4157999009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461999890 ↔ P 4157999009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 177, value 2. -/
theorem cell7_meet : iter 177 461999890 = iter 177 4157999009 := by
  decide +kernel
/-- Cell 8 at j = 3133: u = 419 + 3133*512 = 1604515, B = 924200722, arrivals 133/187. -/
theorem cell8_arrivals :
    iter 133 924200722 = 1 ∧ iter 187 8317806497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924200722 ↔ P 8317806497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 924200722 = iter 186 8317806497 := by
  decide +kernel
/-- Cell 9 at j = 3133: u = 675 + 3133*1024 = 3208867, B = 1848307474, arrivals 161/142. -/
theorem cell9_arrivals :
    iter 161 1848307474 = 1 ∧ iter 142 16634767265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1848307474 ↔ P 16634767265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1848307474 ≠ iter k 16634767265 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3133: u = 163 + 3133*2048 = 6416547, B = 3695931154, arrivals 162/238. -/
theorem cell10_arrivals :
    iter 162 3695931154 = 1 ∧ iter 238 33263380385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3695931154 ↔ P 33263380385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 237, value 2. -/
theorem cell10_meet : iter 237 3695931154 = iter 237 33263380385 := by
  decide +kernel
/-- Cell 11 at j = 3133: u = 1187 + 3133*4096 = 12833955, B = 7392358162, arrivals 182/125. -/
theorem cell11_arrivals :
    iter 182 7392358162 = 1 ∧ iter 125 66531223457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7392358162 ↔ P 66531223457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7392358162 ≠ iter k 66531223457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3133: u = 7331 + 3133*8192 = 25672867, B = 14787571474, arrivals 183/183. -/
theorem cell12_arrivals :
    iter 183 14787571474 = 1 ∧ iter 183 133088143265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14787571474 ↔ P 133088143265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 20. -/
theorem cell12_meet : iter 177 14787571474 = iter 177 133088143265 := by
  decide +kernel
/-- Cell 13 at j = 3133: u = 3235 + 3133*16384 = 51334307, B = 29568560914, arrivals 173/192. -/
theorem cell13_arrivals :
    iter 173 29568560914 = 1 ∧ iter 192 266117048225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29568560914 ↔ P 266117048225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29568560914 ≠ iter k 266117048225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3133: u = 11427 + 3133*32768 = 102673571, B = 59139976978, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 59139976978 = 1 ∧ iter 204 532259792801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59139976978 ↔ P 532259792801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 333414047. -/
theorem cell14_meet : iter 36 59139976978 = iter 36 532259792801 := by
  decide +kernel
/-- Cell 16 at j = 3133: u = 27811 + 3133*131072 = 410676387, B = 236549598994, arrivals 130/271. -/
theorem cell16_arrivals :
    iter 130 236549598994 = 1 ∧ iter 271 2128946390945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236549598994 ↔ P 2128946390945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 236549598994 ≠ iter k 2128946390945 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3133: u = 224419 + 3133*262144 = 821521571, B = 473196424978, arrivals 80/253. -/
theorem cell17_arrivals :
    iter 80 473196424978 = 1 ∧ iter 253 4258767824801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473196424978 ↔ P 4258767824801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 473196424978 ≠ iter k 4258767824801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3133: u = 93347 + 3133*524288 = 1642687651, B = 946188087058, arrivals 132/178. -/
theorem cell18_arrivals :
    iter 132 946188087058 = 1 ∧ iter 178 8515692783521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946188087058 ↔ P 8515692783521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 946188087058 = iter 177 8515692783521 := by
  decide +kernel
/-- Cell 28 at j = 3133: u = 409824419 + 3133*452984832 = 1419611303075, B = 817696110571282, arrivals 137/137. -/
theorem cell28_arrivals :
    iter 137 817696110571282 = 1 ∧ iter 137 7359264995141537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817696110571282 ↔ P 7359264995141537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 2566861184. -/
theorem cell28_meet : iter 69 817696110571282 = iter 69 7359264995141537 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3133: [9, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1848307474 ≠ iter k 16634767265 ∧
    iter k 7392358162 ≠ iter k 66531223457 ∧
    iter k 29568560914 ≠ iter k 266117048225 ∧
    iter k 236549598994 ≠ iter k 2128946390945 ∧
    iter k 473196424978 ≠ iter k 4258767824801 :=
  ⟨cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3133
