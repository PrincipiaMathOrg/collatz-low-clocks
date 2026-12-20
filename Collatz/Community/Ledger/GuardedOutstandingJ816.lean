set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 816.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 816, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 816 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 816.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ816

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










/-- Cell 0 at j = 816: u = 0 + 816*2 = 1632, B = 940114, arrivals 196/120. -/
theorem cell0_arrivals :
    iter 196 940114 = 1 ∧ iter 120 8461025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940114 ↔ P 8461025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 195, value 2. -/
theorem cell0_meet : iter 195 940114 = iter 195 8461025 := by
  decide +kernel
/-- Cell 1 at j = 816: u = 1 + 816*4 = 3265, B = 1880722, arrivals 105/121. -/
theorem cell1_arrivals :
    iter 105 1880722 = 1 ∧ iter 121 16926497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1880722 ↔ P 16926497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 1880722 = iter 120 16926497 := by
  decide +kernel
/-- Cell 2 at j = 816: u = 7 + 816*8 = 6535, B = 3764242, arrivals 57/122. -/
theorem cell2_arrivals :
    iter 57 3764242 = 1 ∧ iter 122 33878177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3764242 ↔ P 33878177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3764242 ≠ iter k 33878177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 816: u = 11 + 816*16 = 13067, B = 7526674, arrivals 107/164. -/
theorem cell3_arrivals :
    iter 107 7526674 = 1 ∧ iter 164 67740065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7526674 ↔ P 67740065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7526674 ≠ iter k 67740065 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 816: u = 19 + 816*32 = 26131, B = 15051538, arrivals 135/162. -/
theorem cell4_arrivals :
    iter 135 15051538 = 1 ∧ iter 162 135463841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15051538 ↔ P 135463841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15051538 ≠ iter k 135463841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 816: u = 3 + 816*64 = 52227, B = 30082834, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 30082834 = 1 ∧ iter 144 270745505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30082834 ↔ P 270745505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 536015. -/
theorem cell5_meet : iter 28 30082834 = iter 28 270745505 := by
  decide +kernel
/-- Cell 6 at j = 816: u = 99 + 816*128 = 104547, B = 60219154, arrivals 64/110. -/
theorem cell6_arrivals :
    iter 64 60219154 = 1 ∧ iter 110 541972385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60219154 ↔ P 541972385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 2. -/
theorem cell6_meet : iter 109 60219154 = iter 109 541972385 := by
  decide +kernel
/-- Cell 7 at j = 816: u = 35 + 816*256 = 208931, B = 120344338, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 120344338 = 1 ∧ iter 81 1083099041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120344338 ↔ P 1083099041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12048023. -/
theorem cell7_meet : iter 16 120344338 = iter 16 1083099041 := by
  decide +kernel
/-- Cell 8 at j = 816: u = 419 + 816*512 = 418211, B = 240889618, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 240889618 = 1 ∧ iter 147 2168006561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240889618 ↔ P 2168006561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 18087122. -/
theorem cell8_meet : iter 18 240889618 = iter 18 2168006561 := by
  decide +kernel
/-- Cell 9 at j = 816: u = 675 + 816*1024 = 836259, B = 481685266, arrivals 186/129. -/
theorem cell9_arrivals :
    iter 186 481685266 = 1 ∧ iter 129 4335167393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481685266 ↔ P 4335167393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 481685266 ≠ iter k 4335167393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 816: u = 163 + 816*2048 = 1671331, B = 962686738, arrivals 84/130. -/
theorem cell10_arrivals :
    iter 84 962686738 = 1 ∧ iter 130 8664180641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962686738 ↔ P 8664180641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 962686738 = iter 129 8664180641 := by
  decide +kernel
/-- Cell 11 at j = 816: u = 1187 + 816*4096 = 3343523, B = 1925869330, arrivals 131/115. -/
theorem cell11_arrivals :
    iter 131 1925869330 = 1 ∧ iter 115 17332823969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1925869330 ↔ P 17332823969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 2. -/
theorem cell11_meet : iter 130 1925869330 = iter 130 17332823969 := by
  decide +kernel
/-- Cell 12 at j = 816: u = 7331 + 816*8192 = 6692003, B = 3854593810, arrivals 143/170. -/
theorem cell12_arrivals :
    iter 143 3854593810 = 1 ∧ iter 170 34691344289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3854593810 ↔ P 34691344289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3854593810 ≠ iter k 34691344289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 816: u = 3235 + 816*16384 = 13372579, B = 7702605586, arrivals 152/198. -/
theorem cell13_arrivals :
    iter 152 7702605586 = 1 ∧ iter 198 69323450273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7702605586 ↔ P 69323450273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 7702605586 = iter 197 69323450273 := by
  decide +kernel
/-- Cell 14 at j = 816: u = 11427 + 816*32768 = 26750115, B = 15408066322, arrivals 88/248. -/
theorem cell14_arrivals :
    iter 88 15408066322 = 1 ∧ iter 248 138672596897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15408066322 ↔ P 138672596897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 247, value 2. -/
theorem cell14_meet : iter 247 15408066322 = iter 247 138672596897 := by
  decide +kernel
/-- Cell 16 at j = 816: u = 27811 + 816*131072 = 106982563, B = 61621956370, arrivals 212/193. -/
theorem cell16_arrivals :
    iter 212 61621956370 = 1 ∧ iter 193 554597607329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61621956370 ↔ P 554597607329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 61621956370 ≠ iter k 554597607329 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 816: u = 224419 + 816*262144 = 214133923, B = 123341139730, arrivals 140/140. -/
theorem cell17_arrivals :
    iter 140 123341139730 = 1 ∧ iter 140 1110070257569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123341139730 ↔ P 1110070257569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 37, value 12877067. -/
theorem cell17_meet : iter 37 123341139730 = iter 37 1110070257569 := by
  decide +kernel
/-- Cell 18 at j = 816: u = 93347 + 816*524288 = 427912355, B = 246477516562, arrivals 138/214. -/
theorem cell18_arrivals :
    iter 138 246477516562 = 1 ∧ iter 214 2218297649057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246477516562 ↔ P 2218297649057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 246477516562 = iter 213 2218297649057 := by
  decide +kernel
/-- Cell 28 at j = 816: u = 409824419 + 816*452984832 = 370045447331, B = 213146177662738, arrivals 211/200. -/
theorem cell28_arrivals :
    iter 211 213146177662738 = 1 ∧ iter 200 1918315598964641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213146177662738 ↔ P 1918315598964641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 213146177662738 ≠ iter k 1918315598964641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 816: [2, 3, 4, 9, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3764242 ≠ iter k 33878177 ∧
    iter k 7526674 ≠ iter k 67740065 ∧
    iter k 15051538 ≠ iter k 135463841 ∧
    iter k 481685266 ≠ iter k 4335167393 ∧
    iter k 3854593810 ≠ iter k 34691344289 ∧
    iter k 61621956370 ≠ iter k 554597607329 ∧
    iter k 213146177662738 ≠ iter k 1918315598964641 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ816
