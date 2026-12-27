set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3421.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3421, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3421 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3421.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3421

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










/-- Cell 0 at j = 3421: u = 0 + 3421*2 = 6842, B = 3941074, arrivals 141/130. -/
theorem cell0_arrivals :
    iter 141 3941074 = 1 ∧ iter 130 35469665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3941074 ↔ P 35469665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3941074 ≠ iter k 35469665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3421: u = 1 + 3421*4 = 13685, B = 7882642, arrivals 123/77. -/
theorem cell1_arrivals :
    iter 123 7882642 = 1 ∧ iter 77 70943777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7882642 ↔ P 70943777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7882642 = iter 122 70943777 := by
  decide +kernel
/-- Cell 2 at j = 3421: u = 7 + 3421*8 = 27375, B = 15768082, arrivals 124/235. -/
theorem cell2_arrivals :
    iter 124 15768082 = 1 ∧ iter 235 141912737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15768082 ↔ P 141912737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15768082 ≠ iter k 141912737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3421: u = 11 + 3421*16 = 54747, B = 31534354, arrivals 190/190. -/
theorem cell3_arrivals :
    iter 190 31534354 = 1 ∧ iter 190 283809185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31534354 ↔ P 283809185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 600014. -/
theorem cell3_meet : iter 39 31534354 = iter 39 283809185 := by
  decide +kernel
/-- Cell 4 at j = 3421: u = 19 + 3421*32 = 109491, B = 63066898, arrivals 186/191. -/
theorem cell4_arrivals :
    iter 186 63066898 = 1 ∧ iter 191 567602081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63066898 ↔ P 567602081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63066898 ≠ iter k 567602081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3421: u = 3 + 3421*64 = 218947, B = 126113554, arrivals 203/127. -/
theorem cell5_arrivals :
    iter 203 126113554 = 1 ∧ iter 127 1135021985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126113554 ↔ P 1135021985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 202, value 2. -/
theorem cell5_meet : iter 202 126113554 = iter 202 1135021985 := by
  decide +kernel
/-- Cell 6 at j = 3421: u = 99 + 3421*128 = 437987, B = 252280594, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 252280594 = 1 ∧ iter 104 2270525345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252280594 ↔ P 2270525345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 11986994. -/
theorem cell6_meet : iter 25 252280594 = iter 25 2270525345 := by
  decide +kernel
/-- Cell 7 at j = 3421: u = 35 + 3421*256 = 875811, B = 504467218, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 504467218 = 1 ∧ iter 105 4540204961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504467218 ↔ P 4540204961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 35, value 5688083. -/
theorem cell7_meet : iter 35 504467218 = iter 35 4540204961 := by
  decide +kernel
/-- Cell 8 at j = 3421: u = 419 + 3421*512 = 1751971, B = 1009135378, arrivals 168/176. -/
theorem cell8_arrivals :
    iter 168 1009135378 = 1 ∧ iter 176 9082218401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009135378 ↔ P 9082218401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1009135378 = iter 175 9082218401 := by
  decide +kernel
/-- Cell 9 at j = 3421: u = 675 + 3421*1024 = 3503779, B = 2018176786, arrivals 131/169. -/
theorem cell9_arrivals :
    iter 131 2018176786 = 1 ∧ iter 169 18163591073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2018176786 ↔ P 18163591073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 2018176786 = iter 168 18163591073 := by
  decide +kernel
/-- Cell 10 at j = 3421: u = 163 + 3421*2048 = 7006371, B = 4035669778, arrivals 151/108. -/
theorem cell10_arrivals :
    iter 151 4035669778 = 1 ∧ iter 108 36321028001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4035669778 ↔ P 36321028001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4035669778 ≠ iter k 36321028001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3421: u = 1187 + 3421*4096 = 14013603, B = 8071835410, arrivals 309/109. -/
theorem cell11_arrivals :
    iter 309 8071835410 = 1 ∧ iter 109 72646518689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8071835410 ↔ P 72646518689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 308, value 2. -/
theorem cell11_meet : iter 308 8071835410 = iter 308 72646518689 := by
  decide +kernel
/-- Cell 12 at j = 3421: u = 7331 + 3421*8192 = 28032163, B = 16146525970, arrivals 199/145. -/
theorem cell12_arrivals :
    iter 199 16146525970 = 1 ∧ iter 145 145318733729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16146525970 ↔ P 145318733729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16146525970 = iter 198 145318733729 := by
  decide +kernel
/-- Cell 13 at j = 3421: u = 3235 + 3421*16384 = 56052899, B = 32286469906, arrivals 135/219. -/
theorem cell13_arrivals :
    iter 135 32286469906 = 1 ∧ iter 219 290578229153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32286469906 ↔ P 290578229153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 32286469906 = iter 218 290578229153 := by
  decide +kernel
/-- Cell 14 at j = 3421: u = 11427 + 3421*32768 = 112110755, B = 64575794962, arrivals 220/220. -/
theorem cell14_arrivals :
    iter 220 64575794962 = 1 ∧ iter 220 581182154657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64575794962 ↔ P 581182154657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 819134129. -/
theorem cell14_meet : iter 38 64575794962 = iter 38 581182154657 := by
  decide +kernel
/-- Cell 16 at j = 3421: u = 27811 + 3421*131072 = 448425123, B = 258292870930, arrivals 114/187. -/
theorem cell16_arrivals :
    iter 114 258292870930 = 1 ∧ iter 187 2324635838369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258292870930 ↔ P 2324635838369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 258292870930 ≠ iter k 2324635838369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3421: u = 224419 + 3421*262144 = 897019043, B = 516682968850, arrivals 131/223. -/
theorem cell17_arrivals :
    iter 131 516682968850 = 1 ∧ iter 223 4650146719649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516682968850 ↔ P 4650146719649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 516682968850 = iter 222 4650146719649 := by
  decide +kernel
/-- Cell 18 at j = 3421: u = 93347 + 3421*524288 = 1793682595, B = 1033161174802, arrivals 200/167. -/
theorem cell18_arrivals :
    iter 200 1033161174802 = 1 ∧ iter 167 9298450573217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033161174802 ↔ P 9298450573217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1033161174802 ≠ iter k 9298450573217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3421: u = 409824419 + 3421*452984832 = 1550070934691, B = 892840858382098, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 892840858382098 = 1 ∧ iter 221 8035567725438881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892840858382098 ↔ P 8035567725438881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 7575972302. -/
theorem cell28_meet : iter 85 892840858382098 = iter 85 8035567725438881 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3421: [0, 2, 4, 10, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3941074 ≠ iter k 35469665 ∧
    iter k 15768082 ≠ iter k 141912737 ∧
    iter k 63066898 ≠ iter k 567602081 ∧
    iter k 4035669778 ≠ iter k 36321028001 ∧
    iter k 258292870930 ≠ iter k 2324635838369 ∧
    iter k 1033161174802 ≠ iter k 9298450573217 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3421
