set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 936.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 936, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 936 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 936.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ936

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










/-- Cell 0 at j = 936: u = 0 + 936*2 = 1872, B = 1078354, arrivals 109/117. -/
theorem cell0_arrivals :
    iter 109 1078354 = 1 ∧ iter 117 9705185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078354 ↔ P 9705185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 1078354 = iter 116 9705185 := by
  decide +kernel
/-- Cell 1 at j = 936: u = 1 + 936*4 = 3745, B = 2157202, arrivals 80/175. -/
theorem cell1_arrivals :
    iter 80 2157202 = 1 ∧ iter 175 19414817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2157202 ↔ P 19414817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2157202 ≠ iter k 19414817 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 936: u = 7 + 936*8 = 7495, B = 4317202, arrivals 138/138. -/
theorem cell2_arrivals :
    iter 138 4317202 = 1 ∧ iter 138 38854817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4317202 ↔ P 38854817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 31, value 28847. -/
theorem cell2_meet : iter 31 4317202 = iter 31 38854817 := by
  decide +kernel
/-- Cell 3 at j = 936: u = 11 + 936*16 = 14987, B = 8632594, arrivals 158/158. -/
theorem cell3_arrivals :
    iter 158 8632594 = 1 ∧ iter 158 77693345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8632594 ↔ P 77693345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 935489. -/
theorem cell3_meet : iter 46 8632594 = iter 46 77693345 := by
  decide +kernel
/-- Cell 4 at j = 936: u = 19 + 936*32 = 29971, B = 17263378, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 17263378 = 1 ∧ iter 135 155370401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17263378 ↔ P 155370401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 10654616. -/
theorem cell4_meet : iter 53 17263378 = iter 53 155370401 := by
  decide +kernel
/-- Cell 5 at j = 936: u = 3 + 936*64 = 59907, B = 34506514, arrivals 160/136. -/
theorem cell5_arrivals :
    iter 160 34506514 = 1 ∧ iter 136 310558625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34506514 ↔ P 310558625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 34506514 = iter 159 310558625 := by
  decide +kernel
/-- Cell 6 at j = 936: u = 99 + 936*128 = 119907, B = 69066514, arrivals 77/172. -/
theorem cell6_arrivals :
    iter 77 69066514 = 1 ∧ iter 172 621598625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69066514 ↔ P 621598625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 69066514 ≠ iter k 621598625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 936: u = 35 + 936*256 = 239651, B = 138039058, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 138039058 = 1 ∧ iter 162 1242351521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138039058 ↔ P 1242351521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13819493. -/
theorem cell7_meet : iter 16 138039058 = iter 16 1242351521 := by
  decide +kernel
/-- Cell 8 at j = 936: u = 419 + 936*512 = 479651, B = 276279058, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 276279058 = 1 ∧ iter 144 2486511521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276279058 ↔ P 2486511521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 20744327. -/
theorem cell8_meet : iter 18 276279058 = iter 18 2486511521 := by
  decide +kernel
/-- Cell 9 at j = 936: u = 675 + 936*1024 = 959139, B = 552464146, arrivals 164/91. -/
theorem cell9_arrivals :
    iter 164 552464146 = 1 ∧ iter 91 4972177313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552464146 ↔ P 4972177313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 552464146 ≠ iter k 4972177313 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 936: u = 163 + 936*2048 = 1917091, B = 1104244498, arrivals 165/146. -/
theorem cell10_arrivals :
    iter 165 1104244498 = 1 ∧ iter 146 9938200481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104244498 ↔ P 9938200481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1104244498 ≠ iter k 9938200481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 936: u = 1187 + 936*4096 = 3835043, B = 2208984850, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 2208984850 = 1 ∧ iter 185 19880863649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2208984850 ↔ P 19880863649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 13119860. -/
theorem cell11_meet : iter 28 2208984850 = iter 28 19880863649 := by
  decide +kernel
/-- Cell 12 at j = 936: u = 7331 + 936*8192 = 7675043, B = 4420824850, arrivals 148/186. -/
theorem cell12_arrivals :
    iter 148 4420824850 = 1 ∧ iter 186 39787423649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4420824850 ↔ P 39787423649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 4420824850 = iter 185 39787423649 := by
  decide +kernel
/-- Cell 13 at j = 936: u = 3235 + 936*16384 = 15338659, B = 8835067666, arrivals 214/168. -/
theorem cell13_arrivals :
    iter 214 8835067666 = 1 ∧ iter 168 79515608993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8835067666 ↔ P 79515608993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 8835067666 = iter 213 79515608993 := by
  decide +kernel
/-- Cell 14 at j = 936: u = 11427 + 936*32768 = 30682275, B = 17672990482, arrivals 96/226. -/
theorem cell14_arrivals :
    iter 96 17672990482 = 1 ∧ iter 226 159056914337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17672990482 ↔ P 159056914337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 225, value 2. -/
theorem cell14_meet : iter 225 17672990482 = iter 225 159056914337 := by
  decide +kernel
/-- Cell 16 at j = 936: u = 27811 + 936*131072 = 122711203, B = 70681653010, arrivals 171/247. -/
theorem cell16_arrivals :
    iter 171 70681653010 = 1 ∧ iter 247 636134877089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70681653010 ↔ P 636134877089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 246, value 2. -/
theorem cell16_meet : iter 246 70681653010 = iter 246 636134877089 := by
  decide +kernel
/-- Cell 17 at j = 936: u = 224419 + 936*262144 = 245591203, B = 141460533010, arrivals 191/191. -/
theorem cell17_arrivals :
    iter 191 141460533010 = 1 ∧ iter 191 1273144797089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141460533010 ↔ P 1273144797089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 131, value 182. -/
theorem cell17_meet : iter 131 141460533010 = iter 131 1273144797089 := by
  decide +kernel
/-- Cell 18 at j = 936: u = 93347 + 936*524288 = 490826915, B = 282716303122, arrivals 97/135. -/
theorem cell18_arrivals :
    iter 97 282716303122 = 1 ∧ iter 135 2544446728097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282716303122 ↔ P 2544446728097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 134, value 2. -/
theorem cell18_meet : iter 134 282716303122 = iter 134 2544446728097 := by
  decide +kernel
/-- Cell 28 at j = 936: u = 409824419 + 936*452984832 = 424403627171, B = 244456489250578, arrivals 197/170. -/
theorem cell28_arrivals :
    iter 197 244456489250578 = 1 ∧ iter 170 2200108403255201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244456489250578 ↔ P 2200108403255201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 244456489250578 ≠ iter k 2200108403255201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 936: [1, 6, 9, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2157202 ≠ iter k 19414817 ∧
    iter k 69066514 ≠ iter k 621598625 ∧
    iter k 552464146 ≠ iter k 4972177313 ∧
    iter k 1104244498 ≠ iter k 9938200481 ∧
    iter k 244456489250578 ≠ iter k 2200108403255201 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ936
