set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1871.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1871, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1871 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1871.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1871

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










/-- Cell 0 at j = 1871: u = 0 + 1871*2 = 3742, B = 2155474, arrivals 80/118. -/
theorem cell0_arrivals :
    iter 80 2155474 = 1 ∧ iter 118 19399265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2155474 ↔ P 19399265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2155474 = iter 117 19399265 := by
  decide +kernel
/-- Cell 1 at j = 1871: u = 1 + 1871*4 = 7485, B = 4311442, arrivals 157/138. -/
theorem cell1_arrivals :
    iter 157 4311442 = 1 ∧ iter 138 38802977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4311442 ↔ P 38802977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4311442 ≠ iter k 38802977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1871: u = 7 + 1871*8 = 14975, B = 8625682, arrivals 85/196. -/
theorem cell2_arrivals :
    iter 85 8625682 = 1 ∧ iter 196 77631137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8625682 ↔ P 77631137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8625682 ≠ iter k 77631137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1871: u = 11 + 1871*16 = 29947, B = 17249554, arrivals 83/83. -/
theorem cell3_arrivals :
    iter 83 17249554 = 1 ∧ iter 83 155245985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17249554 ↔ P 155245985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 57629. -/
theorem cell3_meet : iter 32 17249554 = iter 32 155245985 := by
  decide +kernel
/-- Cell 4 at j = 1871: u = 19 + 1871*32 = 59891, B = 34497298, arrivals 114/87. -/
theorem cell4_arrivals :
    iter 114 34497298 = 1 ∧ iter 87 310475681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34497298 ↔ P 310475681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34497298 ≠ iter k 310475681 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1871: u = 3 + 1871*64 = 119747, B = 68974354, arrivals 161/88. -/
theorem cell5_arrivals :
    iter 161 68974354 = 1 ∧ iter 88 620769185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68974354 ↔ P 620769185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68974354 ≠ iter k 620769185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1871: u = 99 + 1871*128 = 239587, B = 138002194, arrivals 138/89. -/
theorem cell6_arrivals :
    iter 138 138002194 = 1 ∧ iter 89 1242019745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138002194 ↔ P 1242019745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 138002194 ≠ iter k 1242019745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1871: u = 35 + 1871*256 = 479011, B = 275910418, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 275910418 = 1 ∧ iter 163 2483193761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275910418 ↔ P 2483193761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 62149943. -/
theorem cell7_meet : iter 18 275910418 = iter 18 2483193761 := by
  decide +kernel
/-- Cell 8 at j = 1871: u = 419 + 1871*512 = 958371, B = 552021778, arrivals 164/91. -/
theorem cell8_arrivals :
    iter 164 552021778 = 1 ∧ iter 91 4968196001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552021778 ↔ P 4968196001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 552021778 ≠ iter k 4968196001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1871: u = 675 + 1871*1024 = 1916579, B = 1103949586, arrivals 203/211. -/
theorem cell9_arrivals :
    iter 203 1103949586 = 1 ∧ iter 211 9935546273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103949586 ↔ P 9935546273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 210, value 2. -/
theorem cell9_meet : iter 210 1103949586 = iter 210 9935546273 := by
  decide +kernel
/-- Cell 10 at j = 1871: u = 163 + 1871*2048 = 3831971, B = 2207215378, arrivals 90/142. -/
theorem cell10_arrivals :
    iter 90 2207215378 = 1 ∧ iter 142 19864938401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2207215378 ↔ P 19864938401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 2207215378 = iter 141 19864938401 := by
  decide +kernel
/-- Cell 11 at j = 1871: u = 1187 + 1871*4096 = 7664803, B = 4414926610, arrivals 94/94. -/
theorem cell11_arrivals :
    iter 94 4414926610 = 1 ∧ iter 94 39734339489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4414926610 ↔ P 39734339489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 63, value 32852. -/
theorem cell11_meet : iter 63 4414926610 = iter 63 39734339489 := by
  decide +kernel
/-- Cell 12 at j = 1871: u = 7331 + 1871*8192 = 15334563, B = 8832708370, arrivals 176/214. -/
theorem cell12_arrivals :
    iter 176 8832708370 = 1 ∧ iter 214 79494375329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8832708370 ↔ P 79494375329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 8832708370 = iter 213 79494375329 := by
  decide +kernel
/-- Cell 13 at j = 1871: u = 3235 + 1871*16384 = 30657699, B = 17658834706, arrivals 161/207. -/
theorem cell13_arrivals :
    iter 161 17658834706 = 1 ∧ iter 207 158929512353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17658834706 ↔ P 158929512353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 17658834706 = iter 206 158929512353 := by
  decide +kernel
/-- Cell 14 at j = 1871: u = 11427 + 1871*32768 = 61320355, B = 35320524562, arrivals 178/189. -/
theorem cell14_arrivals :
    iter 178 35320524562 = 1 ∧ iter 189 317884721057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35320524562 ↔ P 317884721057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35320524562 ≠ iter k 317884721057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1871: u = 27811 + 1871*131072 = 245263523, B = 141271789330, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 141271789330 = 1 ∧ iter 148 1271446103969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141271789330 ↔ P 1271446103969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 117992504. -/
theorem cell16_meet : iter 34 141271789330 = iter 34 1271446103969 := by
  decide +kernel
/-- Cell 17 at j = 1871: u = 224419 + 1871*262144 = 490695843, B = 282640805650, arrivals 219/219. -/
theorem cell17_arrivals :
    iter 219 282640805650 = 1 ∧ iter 219 2543767250849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282640805650 ↔ P 2543767250849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 59, value 100949186. -/
theorem cell17_meet : iter 59 282640805650 = iter 59 2543767250849 := by
  decide +kernel
/-- Cell 18 at j = 1871: u = 93347 + 1871*524288 = 981036195, B = 565076848402, arrivals 182/220. -/
theorem cell18_arrivals :
    iter 182 565076848402 = 1 ∧ iter 220 5085691635617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565076848402 ↔ P 5085691635617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 219, value 2. -/
theorem cell18_meet : iter 219 565076848402 = iter 219 5085691635617 := by
  decide +kernel
/-- Cell 28 at j = 1871: u = 409824419 + 1871*452984832 = 847944445091, B = 488416000372498, arrivals 255/244. -/
theorem cell28_arrivals :
    iter 255 488416000372498 = 1 ∧ iter 244 4395744003352481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488416000372498 ↔ P 4395744003352481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 488416000372498 ≠ iter k 4395744003352481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1871: [1, 2, 4, 5, 6, 8, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4311442 ≠ iter k 38802977 ∧
    iter k 8625682 ≠ iter k 77631137 ∧
    iter k 34497298 ≠ iter k 310475681 ∧
    iter k 68974354 ≠ iter k 620769185 ∧
    iter k 138002194 ≠ iter k 1242019745 ∧
    iter k 552021778 ≠ iter k 4968196001 ∧
    iter k 35320524562 ≠ iter k 317884721057 ∧
    iter k 488416000372498 ≠ iter k 4395744003352481 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1871
