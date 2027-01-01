set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4077.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4077, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4077 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4077.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4077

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










/-- Cell 0 at j = 4077: u = 0 + 4077*2 = 8154, B = 4696786, arrivals 116/89. -/
theorem cell0_arrivals :
    iter 116 4696786 = 1 ∧ iter 89 42271073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4696786 ↔ P 42271073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4696786 ≠ iter k 42271073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4077: u = 1 + 4077*4 = 16309, B = 9394066, arrivals 174/174. -/
theorem cell1_arrivals :
    iter 174 9394066 = 1 ∧ iter 174 84546593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9394066 ↔ P 84546593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 1262. -/
theorem cell1_meet : iter 146 9394066 = iter 146 84546593 := by
  decide +kernel
/-- Cell 2 at j = 4077: u = 7 + 4077*8 = 32623, B = 18790930, arrivals 91/118. -/
theorem cell2_arrivals :
    iter 91 18790930 = 1 ∧ iter 118 169118369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18790930 ↔ P 169118369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18790930 ≠ iter k 169118369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4077: u = 11 + 4077*16 = 65243, B = 37580050, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 37580050 = 1 ∧ iter 138 338220449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37580050 ↔ P 338220449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 34322231. -/
theorem cell3_meet : iter 35 37580050 = iter 35 338220449 := by
  decide +kernel
/-- Cell 4 at j = 4077: u = 19 + 4077*32 = 130483, B = 75158290, arrivals 196/93. -/
theorem cell4_arrivals :
    iter 196 75158290 = 1 ∧ iter 93 676424609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75158290 ↔ P 676424609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75158290 ≠ iter k 676424609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4077: u = 3 + 4077*64 = 260931, B = 150296338, arrivals 140/124. -/
theorem cell5_arrivals :
    iter 140 150296338 = 1 ∧ iter 124 1352667041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150296338 ↔ P 1352667041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 150296338 = iter 139 1352667041 := by
  decide +kernel
/-- Cell 6 at j = 4077: u = 99 + 4077*128 = 521955, B = 300646162, arrivals 198/152. -/
theorem cell6_arrivals :
    iter 198 300646162 = 1 ∧ iter 152 2705815457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300646162 ↔ P 2705815457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 300646162 = iter 197 2705815457 := by
  decide +kernel
/-- Cell 7 at j = 4077: u = 35 + 4077*256 = 1043747, B = 601198354, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 601198354 = 1 ∧ iter 142 5410785185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601198354 ↔ P 5410785185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 87, value 34445. -/
theorem cell7_meet : iter 87 601198354 = iter 87 5410785185 := by
  decide +kernel
/-- Cell 8 at j = 4077: u = 419 + 4077*512 = 2087843, B = 1202597650, arrivals 124/127. -/
theorem cell8_arrivals :
    iter 124 1202597650 = 1 ∧ iter 127 10823378849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202597650 ↔ P 10823378849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1202597650 ≠ iter k 10823378849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4077: u = 675 + 4077*1024 = 4175523, B = 2405101330, arrivals 125/201. -/
theorem cell9_arrivals :
    iter 125 2405101330 = 1 ∧ iter 201 21645911969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2405101330 ↔ P 21645911969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2405101330 = iter 200 21645911969 := by
  decide +kernel
/-- Cell 10 at j = 4077: u = 163 + 4077*2048 = 8349859, B = 4809518866, arrivals 145/99. -/
theorem cell10_arrivals :
    iter 145 4809518866 = 1 ∧ iter 99 43285669793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4809518866 ↔ P 43285669793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 4809518866 = iter 144 43285669793 := by
  decide +kernel
/-- Cell 11 at j = 4077: u = 1187 + 4077*4096 = 16700579, B = 9619533586, arrivals 184/114. -/
theorem cell11_arrivals :
    iter 184 9619533586 = 1 ∧ iter 114 86575802273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9619533586 ↔ P 86575802273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 9619533586 = iter 183 86575802273 := by
  decide +kernel
/-- Cell 12 at j = 4077: u = 7331 + 4077*8192 = 33406115, B = 19241922322, arrivals 215/204. -/
theorem cell12_arrivals :
    iter 215 19241922322 = 1 ∧ iter 204 173177300897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19241922322 ↔ P 173177300897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19241922322 ≠ iter k 173177300897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4077: u = 3235 + 4077*16384 = 66800803, B = 38477262610, arrivals 216/102. -/
theorem cell13_arrivals :
    iter 216 38477262610 = 1 ∧ iter 102 346295363489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38477262610 ↔ P 346295363489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 38477262610 = iter 215 346295363489 := by
  decide +kernel
/-- Cell 14 at j = 4077: u = 11427 + 4077*32768 = 133606563, B = 76957380370, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 76957380370 = 1 ∧ iter 149 692616423329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76957380370 ↔ P 692616423329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 692. -/
theorem cell14_meet : iter 125 76957380370 = iter 125 692616423329 := by
  decide +kernel
/-- Cell 16 at j = 4077: u = 27811 + 4077*131072 = 534408355, B = 307819212562, arrivals 208/105. -/
theorem cell16_arrivals :
    iter 208 307819212562 = 1 ∧ iter 105 2770372913057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307819212562 ↔ P 2770372913057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 307819212562 ≠ iter k 2770372913057 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4077: u = 224419 + 4077*262144 = 1068985507, B = 615735652114, arrivals 133/209. -/
theorem cell17_arrivals :
    iter 133 615735652114 = 1 ∧ iter 209 5541620869025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615735652114 ↔ P 5541620869025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 615735652114 = iter 208 5541620869025 := by
  decide +kernel
/-- Cell 18 at j = 4077: u = 93347 + 4077*524288 = 2137615523, B = 1231266541330, arrivals 210/153. -/
theorem cell18_arrivals :
    iter 210 1231266541330 = 1 ∧ iter 153 11081398871969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231266541330 ↔ P 11081398871969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1231266541330 ≠ iter k 11081398871969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4077: u = 409824419 + 4077*452984832 = 1847228984483, B = 1064003895062290, arrivals 177/253. -/
theorem cell28_arrivals :
    iter 177 1064003895062290 = 1 ∧ iter 253 9576035055560609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064003895062290 ↔ P 9576035055560609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1064003895062290 = iter 252 9576035055560609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4077: [0, 2, 4, 8, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4696786 ≠ iter k 42271073 ∧
    iter k 18790930 ≠ iter k 169118369 ∧
    iter k 75158290 ≠ iter k 676424609 ∧
    iter k 1202597650 ≠ iter k 10823378849 ∧
    iter k 19241922322 ≠ iter k 173177300897 ∧
    iter k 307819212562 ≠ iter k 2770372913057 ∧
    iter k 1231266541330 ≠ iter k 11081398871969 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4077
