set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2926.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2926, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2926 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2926.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2926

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










/-- Cell 0 at j = 2926: u = 0 + 2926*2 = 5852, B = 3370834, arrivals 74/144. -/
theorem cell0_arrivals :
    iter 74 3370834 = 1 ∧ iter 144 30337505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3370834 ↔ P 30337505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3370834 = iter 143 30337505 := by
  decide +kernel
/-- Cell 1 at j = 2926: u = 1 + 2926*4 = 11705, B = 6742162, arrivals 137/137. -/
theorem cell1_arrivals :
    iter 137 6742162 = 1 ∧ iter 137 60679457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6742162 ↔ P 60679457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 240266. -/
theorem cell1_meet : iter 27 6742162 = iter 27 60679457 := by
  decide +kernel
/-- Cell 2 at j = 2926: u = 7 + 2926*8 = 23415, B = 13487122, arrivals 76/127. -/
theorem cell2_arrivals :
    iter 76 13487122 = 1 ∧ iter 127 121384097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13487122 ↔ P 121384097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13487122 ≠ iter k 121384097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2926: u = 11 + 2926*16 = 46827, B = 26972434, arrivals 250/166. -/
theorem cell3_arrivals :
    iter 250 26972434 = 1 ∧ iter 166 242751905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26972434 ↔ P 242751905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 249, value 2. -/
theorem cell3_meet : iter 249 26972434 = iter 249 242751905 := by
  decide +kernel
/-- Cell 4 at j = 2926: u = 19 + 2926*32 = 93651, B = 53943058, arrivals 167/140. -/
theorem cell4_arrivals :
    iter 167 53943058 = 1 ∧ iter 140 485487521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53943058 ↔ P 485487521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53943058 ≠ iter k 485487521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2926: u = 3 + 2926*64 = 187267, B = 107865874, arrivals 168/168. -/
theorem cell5_arrivals :
    iter 168 107865874 = 1 ∧ iter 168 970792865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107865874 ↔ P 970792865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 1170227. -/
theorem cell5_meet : iter 62 107865874 = iter 62 970792865 := by
  decide +kernel
/-- Cell 6 at j = 2926: u = 99 + 2926*128 = 374627, B = 215785234, arrivals 215/215. -/
theorem cell6_arrivals :
    iter 215 215785234 = 1 ∧ iter 215 1942067105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215785234 ↔ P 1942067105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 97, value 237566. -/
theorem cell6_meet : iter 97 215785234 = iter 97 1942067105 := by
  decide +kernel
/-- Cell 7 at j = 2926: u = 35 + 2926*256 = 749091, B = 431476498, arrivals 113/151. -/
theorem cell7_arrivals :
    iter 113 431476498 = 1 ∧ iter 151 3883288481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431476498 ↔ P 3883288481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 150, value 2. -/
theorem cell7_meet : iter 150 431476498 = iter 150 3883288481 := by
  decide +kernel
/-- Cell 8 at j = 2926: u = 419 + 2926*512 = 1498531, B = 863153938, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 863153938 = 1 ∧ iter 133 7768385441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863153938 ↔ P 7768385441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 97214465. -/
theorem cell8_meet : iter 19 863153938 = iter 19 7768385441 := by
  decide +kernel
/-- Cell 9 at j = 2926: u = 675 + 2926*1024 = 2996899, B = 1726213906, arrivals 61/199. -/
theorem cell9_arrivals :
    iter 61 1726213906 = 1 ∧ iter 199 15535925153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1726213906 ↔ P 15535925153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 1726213906 = iter 198 15535925153 := by
  decide +kernel
/-- Cell 10 at j = 2926: u = 163 + 2926*2048 = 5992611, B = 3451744018, arrivals 108/165. -/
theorem cell10_arrivals :
    iter 108 3451744018 = 1 ∧ iter 165 31065696161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3451744018 ↔ P 31065696161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3451744018 ≠ iter k 31065696161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2926: u = 1187 + 2926*4096 = 11986083, B = 6903983890, arrivals 193/155. -/
theorem cell11_arrivals :
    iter 193 6903983890 = 1 ∧ iter 155 62135855009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6903983890 ↔ P 62135855009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 6903983890 = iter 192 62135855009 := by
  decide +kernel
/-- Cell 12 at j = 2926: u = 7331 + 2926*8192 = 23977123, B = 13810822930, arrivals 156/170. -/
theorem cell12_arrivals :
    iter 156 13810822930 = 1 ∧ iter 170 124297406369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13810822930 ↔ P 124297406369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 169, value 2. -/
theorem cell12_meet : iter 169 13810822930 = iter 169 124297406369 := by
  decide +kernel
/-- Cell 13 at j = 2926: u = 3235 + 2926*16384 = 47942819, B = 27615063826, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 27615063826 = 1 ∧ iter 130 248535574433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27615063826 ↔ P 248535574433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 312428. -/
theorem cell13_meet : iter 83 27615063826 = iter 83 248535574433 := by
  decide +kernel
/-- Cell 14 at j = 2926: u = 11427 + 2926*32768 = 95890595, B = 55232982802, arrivals 158/196. -/
theorem cell14_arrivals :
    iter 158 55232982802 = 1 ∧ iter 196 497096845217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55232982802 ↔ P 497096845217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 55232982802 = iter 195 497096845217 := by
  decide +kernel
/-- Cell 16 at j = 2926: u = 27811 + 2926*131072 = 383544483, B = 220921622290, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 220921622290 = 1 ∧ iter 160 1988294600609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220921622290 ↔ P 1988294600609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 7397372. -/
theorem cell16_meet : iter 64 220921622290 = iter 64 1988294600609 := by
  decide +kernel
/-- Cell 17 at j = 2926: u = 224419 + 2926*262144 = 767257763, B = 441940471570, arrivals 91/264. -/
theorem cell17_arrivals :
    iter 91 441940471570 = 1 ∧ iter 264 3977464244129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441940471570 ↔ P 3977464244129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 441940471570 ≠ iter k 3977464244129 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2926: u = 93347 + 2926*524288 = 1534160035, B = 883676180242, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 883676180242 = 1 ∧ iter 200 7953085622177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883676180242 ↔ P 7953085622177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 58381760. -/
theorem cell18_meet : iter 44 883676180242 = iter 44 7953085622177 := by
  decide +kernel
/-- Cell 28 at j = 2926: u = 409824419 + 2926*452984832 = 1325843442851, B = 763685823082258, arrivals 270/262. -/
theorem cell28_arrivals :
    iter 270 763685823082258 = 1 ∧ iter 262 6873172407740321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763685823082258 ↔ P 6873172407740321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 763685823082258 = iter 269 6873172407740321 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2926: [2, 4, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13487122 ≠ iter k 121384097 ∧
    iter k 53943058 ≠ iter k 485487521 ∧
    iter k 3451744018 ≠ iter k 31065696161 ∧
    iter k 441940471570 ≠ iter k 3977464244129 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2926
