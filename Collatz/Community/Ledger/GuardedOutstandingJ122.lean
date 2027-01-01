set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 122.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 122, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 122 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 122.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ122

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










/-- Cell 0 at j = 122: u = 0 + 122*2 = 244, B = 140626, arrivals 71/160. -/
theorem cell0_arrivals :
    iter 71 140626 = 1 ∧ iter 160 1265633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140626 ↔ P 1265633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 140626 ≠ iter k 1265633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 122: u = 1 + 122*4 = 489, B = 281746, arrivals 88/58. -/
theorem cell1_arrivals :
    iter 88 281746 = 1 ∧ iter 58 2535713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281746 ↔ P 2535713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 281746 = iter 87 2535713 := by
  decide +kernel
/-- Cell 2 at j = 122: u = 7 + 122*8 = 983, B = 566290, arrivals 59/135. -/
theorem cell2_arrivals :
    iter 59 566290 = 1 ∧ iter 135 5096609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566290 ↔ P 5096609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 566290 = iter 134 5096609 := by
  decide +kernel
/-- Cell 3 at j = 122: u = 11 + 122*16 = 1963, B = 1130770, arrivals 144/117. -/
theorem cell3_arrivals :
    iter 144 1130770 = 1 ∧ iter 117 10176929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130770 ↔ P 10176929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1130770 ≠ iter k 10176929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 122: u = 19 + 122*32 = 3923, B = 2259730, arrivals 88/107. -/
theorem cell4_arrivals :
    iter 88 2259730 = 1 ∧ iter 107 20337569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2259730 ↔ P 20337569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2259730 ≠ iter k 20337569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 122: u = 3 + 122*64 = 7811, B = 4499218, arrivals 76/146. -/
theorem cell5_arrivals :
    iter 76 4499218 = 1 ∧ iter 146 40492961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4499218 ↔ P 40492961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 4499218 = iter 145 40492961 := by
  decide +kernel
/-- Cell 6 at j = 122: u = 99 + 122*128 = 15715, B = 9051922, arrivals 147/90. -/
theorem cell6_arrivals :
    iter 147 9051922 = 1 ∧ iter 90 81467297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9051922 ↔ P 81467297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 9051922 ≠ iter k 81467297 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 122: u = 35 + 122*256 = 31267, B = 18009874, arrivals 132/232. -/
theorem cell7_arrivals :
    iter 132 18009874 = 1 ∧ iter 232 162088865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18009874 ↔ P 162088865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 231, value 2. -/
theorem cell7_meet : iter 231 18009874 = iter 231 162088865 := by
  decide +kernel
/-- Cell 8 at j = 122: u = 419 + 122*512 = 62883, B = 36220690, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 36220690 = 1 ∧ iter 149 325986209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36220690 ↔ P 325986209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 13768076. -/
theorem cell8_meet : iter 22 36220690 = iter 22 325986209 := by
  decide +kernel
/-- Cell 9 at j = 122: u = 675 + 122*1024 = 125603, B = 72347410, arrivals 112/169. -/
theorem cell9_arrivals :
    iter 112 72347410 = 1 ∧ iter 169 651126689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72347410 ↔ P 651126689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 72347410 ≠ iter k 651126689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 122: u = 163 + 122*2048 = 250019, B = 144011026, arrivals 81/113. -/
theorem cell10_arrivals :
    iter 81 144011026 = 1 ∧ iter 113 1296099233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144011026 ↔ P 1296099233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 112, value 2. -/
theorem cell10_meet : iter 112 144011026 = iter 112 1296099233 := by
  decide +kernel
/-- Cell 11 at j = 122: u = 1187 + 122*4096 = 500899, B = 288517906, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 288517906 = 1 ∧ iter 171 2596661153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288517906 ↔ P 2596661153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 105, value 47. -/
theorem cell11_meet : iter 105 288517906 = iter 105 2596661153 := by
  decide +kernel
/-- Cell 12 at j = 122: u = 7331 + 122*8192 = 1006755, B = 579890962, arrivals 145/172. -/
theorem cell12_arrivals :
    iter 145 579890962 = 1 ∧ iter 172 5219018657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579890962 ↔ P 5219018657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 579890962 ≠ iter k 5219018657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 122: u = 3235 + 122*16384 = 2002083, B = 1153199890, arrivals 84/173. -/
theorem cell13_arrivals :
    iter 84 1153199890 = 1 ∧ iter 173 10378799009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153199890 ↔ P 10378799009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1153199890 ≠ iter k 10378799009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 122: u = 11427 + 122*32768 = 4009123, B = 2309254930, arrivals 117/174. -/
theorem cell14_arrivals :
    iter 117 2309254930 = 1 ∧ iter 174 20783294369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2309254930 ↔ P 20783294369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2309254930 ≠ iter k 20783294369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 122: u = 27811 + 122*131072 = 16018595, B = 9226710802, arrivals 138/195. -/
theorem cell16_arrivals :
    iter 138 9226710802 = 1 ∧ iter 195 83040397217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9226710802 ↔ P 83040397217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 9226710802 ≠ iter k 83040397217 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 122: u = 224419 + 122*262144 = 32205987, B = 18550648594, arrivals 104/104. -/
theorem cell17_arrivals :
    iter 104 18550648594 = 1 ∧ iter 104 166955837345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18550648594 ↔ P 166955837345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 61, value 20450. -/
theorem cell17_meet : iter 61 18550648594 = iter 61 166955837345 := by
  decide +kernel
/-- Cell 18 at j = 122: u = 93347 + 122*524288 = 64056483, B = 36896534290, arrivals 78/197. -/
theorem cell18_arrivals :
    iter 78 36896534290 = 1 ∧ iter 197 332068808609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36896534290 ↔ P 332068808609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 36896534290 ≠ iter k 332068808609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 122: u = 409824419 + 122*452984832 = 55673973923, B = 32068208979730, arrivals 183/221. -/
theorem cell28_arrivals :
    iter 183 32068208979730 = 1 ∧ iter 221 288613880817569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32068208979730 ↔ P 288613880817569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 32068208979730 = iter 220 288613880817569 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 122: [0, 3, 4, 6, 9, 12, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 140626 ≠ iter k 1265633 ∧
    iter k 1130770 ≠ iter k 10176929 ∧
    iter k 2259730 ≠ iter k 20337569 ∧
    iter k 9051922 ≠ iter k 81467297 ∧
    iter k 72347410 ≠ iter k 651126689 ∧
    iter k 579890962 ≠ iter k 5219018657 ∧
    iter k 1153199890 ≠ iter k 10378799009 ∧
    iter k 2309254930 ≠ iter k 20783294369 ∧
    iter k 9226710802 ≠ iter k 83040397217 ∧
    iter k 36896534290 ≠ iter k 332068808609 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ122
