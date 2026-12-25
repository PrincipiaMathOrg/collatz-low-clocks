set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2617.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2617, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2617 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2617.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2617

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










/-- Cell 0 at j = 2617: u = 0 + 2617*2 = 5234, B = 3014866, arrivals 90/93. -/
theorem cell0_arrivals :
    iter 90 3014866 = 1 ∧ iter 93 27133793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3014866 ↔ P 27133793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3014866 ≠ iter k 27133793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2617: u = 1 + 2617*4 = 10469, B = 6030226, arrivals 91/205. -/
theorem cell1_arrivals :
    iter 91 6030226 = 1 ∧ iter 205 54272033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6030226 ↔ P 54272033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 204, value 2. -/
theorem cell1_meet : iter 204 6030226 = iter 204 54272033 := by
  decide +kernel
/-- Cell 2 at j = 2617: u = 7 + 2617*8 = 20943, B = 12063250, arrivals 122/168. -/
theorem cell2_arrivals :
    iter 122 12063250 = 1 ∧ iter 168 108569249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12063250 ↔ P 108569249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 12063250 = iter 167 108569249 := by
  decide +kernel
/-- Cell 3 at j = 2617: u = 11 + 2617*16 = 41883, B = 24124690, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 24124690 = 1 ∧ iter 96 217122209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24124690 ↔ P 217122209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 3438821. -/
theorem cell3_meet : iter 25 24124690 = iter 25 217122209 := by
  decide +kernel
/-- Cell 4 at j = 2617: u = 19 + 2617*32 = 83763, B = 48247570, arrivals 113/113. -/
theorem cell4_arrivals :
    iter 113 48247570 = 1 ∧ iter 113 434228129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48247570 ↔ P 434228129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 4647476. -/
theorem cell4_meet : iter 43 48247570 = iter 43 434228129 := by
  decide +kernel
/-- Cell 5 at j = 2617: u = 3 + 2617*64 = 167491, B = 96474898, arrivals 163/125. -/
theorem cell5_arrivals :
    iter 163 96474898 = 1 ∧ iter 125 868274081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96474898 ↔ P 868274081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 96474898 = iter 162 868274081 := by
  decide +kernel
/-- Cell 6 at j = 2617: u = 99 + 2617*128 = 335075, B = 193003282, arrivals 172/172. -/
theorem cell6_arrivals :
    iter 172 193003282 = 1 ∧ iter 172 1737029537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193003282 ↔ P 1737029537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 21737387. -/
theorem cell6_meet : iter 19 193003282 = iter 19 1737029537 := by
  decide +kernel
/-- Cell 7 at j = 2617: u = 35 + 2617*256 = 669987, B = 385912594, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 385912594 = 1 ∧ iter 154 3473213345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385912594 ↔ P 3473213345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 57952253. -/
theorem cell7_meet : iter 17 385912594 = iter 17 3473213345 := by
  decide +kernel
/-- Cell 8 at j = 2617: u = 419 + 2617*512 = 1340323, B = 772026130, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 772026130 = 1 ∧ iter 155 6948235169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772026130 ↔ P 6948235169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 9170615. -/
theorem cell8_meet : iter 27 772026130 = iter 27 6948235169 := by
  decide +kernel
/-- Cell 9 at j = 2617: u = 675 + 2617*1024 = 2680483, B = 1543958290, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 1543958290 = 1 ∧ iter 102 13895624609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1543958290 ↔ P 13895624609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 1032797. -/
theorem cell9_meet : iter 47 1543958290 = iter 47 13895624609 := by
  decide +kernel
/-- Cell 10 at j = 2617: u = 163 + 2617*2048 = 5359779, B = 3087232786, arrivals 122/168. -/
theorem cell10_arrivals :
    iter 122 3087232786 = 1 ∧ iter 168 27785095073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3087232786 ↔ P 27785095073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 3087232786 = iter 167 27785095073 := by
  decide +kernel
/-- Cell 11 at j = 2617: u = 1187 + 2617*4096 = 10720419, B = 6174961426, arrivals 104/215. -/
theorem cell11_arrivals :
    iter 104 6174961426 = 1 ∧ iter 215 55574652833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6174961426 ↔ P 55574652833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6174961426 ≠ iter k 55574652833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2617: u = 7331 + 2617*8192 = 21445795, B = 12352778002, arrivals 178/159. -/
theorem cell12_arrivals :
    iter 178 12352778002 = 1 ∧ iter 159 111175002017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12352778002 ↔ P 111175002017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12352778002 ≠ iter k 111175002017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2617: u = 3235 + 2617*16384 = 42880163, B = 24698973970, arrivals 122/217. -/
theorem cell13_arrivals :
    iter 122 24698973970 = 1 ∧ iter 217 222290765729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24698973970 ↔ P 222290765729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24698973970 ≠ iter k 222290765729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2617: u = 11427 + 2617*32768 = 85765283, B = 49400803090, arrivals 161/237. -/
theorem cell14_arrivals :
    iter 161 49400803090 = 1 ∧ iter 237 444607227809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49400803090 ↔ P 444607227809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 236, value 2. -/
theorem cell14_meet : iter 236 49400803090 = iter 236 444607227809 := by
  decide +kernel
/-- Cell 16 at j = 2617: u = 27811 + 2617*131072 = 343043235, B = 197592903442, arrivals 174/174. -/
theorem cell16_arrivals :
    iter 174 197592903442 = 1 ∧ iter 174 1778336130977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197592903442 ↔ P 1778336130977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 220043756. -/
theorem cell16_meet : iter 32 197592903442 = iter 32 1778336130977 := by
  decide +kernel
/-- Cell 17 at j = 2617: u = 224419 + 2617*262144 = 686255267, B = 395283033874, arrivals 183/221. -/
theorem cell17_arrivals :
    iter 183 395283033874 = 1 ∧ iter 221 3557547304865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395283033874 ↔ P 3557547304865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 395283033874 = iter 220 3557547304865 := by
  decide +kernel
/-- Cell 18 at j = 2617: u = 93347 + 2617*524288 = 1372155043, B = 790361304850, arrivals 119/165. -/
theorem cell18_arrivals :
    iter 119 790361304850 = 1 ∧ iter 165 7113251743649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790361304850 ↔ P 7113251743649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 790361304850 = iter 164 7113251743649 := by
  decide +kernel
/-- Cell 28 at j = 2617: u = 409824419 + 2617*452984832 = 1185871129763, B = 683061770743570, arrivals 246/246. -/
theorem cell28_arrivals :
    iter 246 683061770743570 = 1 ∧ iter 246 6147555936692129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683061770743570 ↔ P 6147555936692129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 131, value 287192. -/
theorem cell28_meet : iter 131 683061770743570 = iter 131 6147555936692129 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2617: [0, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3014866 ≠ iter k 27133793 ∧
    iter k 6174961426 ≠ iter k 55574652833 ∧
    iter k 12352778002 ≠ iter k 111175002017 ∧
    iter k 24698973970 ≠ iter k 222290765729 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2617
