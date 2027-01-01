set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 573.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 573, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 573 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 573.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ573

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










/-- Cell 0 at j = 573: u = 0 + 573*2 = 1146, B = 660178, arrivals 83/67. -/
theorem cell0_arrivals :
    iter 83 660178 = 1 ∧ iter 67 5941601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660178 ↔ P 5941601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 2. -/
theorem cell0_meet : iter 82 660178 = iter 82 5941601 := by
  decide +kernel
/-- Cell 1 at j = 573: u = 1 + 573*4 = 2293, B = 1320850, arrivals 111/114. -/
theorem cell1_arrivals :
    iter 111 1320850 = 1 ∧ iter 114 11887649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1320850 ↔ P 11887649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1320850 ≠ iter k 11887649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 573: u = 7 + 573*8 = 4591, B = 2644498, arrivals 85/169. -/
theorem cell2_arrivals :
    iter 85 2644498 = 1 ∧ iter 169 23800481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2644498 ↔ P 23800481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 2644498 = iter 168 23800481 := by
  decide +kernel
/-- Cell 3 at j = 573: u = 11 + 573*16 = 9179, B = 5287186, arrivals 51/143. -/
theorem cell3_arrivals :
    iter 51 5287186 = 1 ∧ iter 143 47584673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5287186 ↔ P 47584673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 5287186 = iter 142 47584673 := by
  decide +kernel
/-- Cell 4 at j = 573: u = 19 + 573*32 = 18355, B = 10572562, arrivals 114/68. -/
theorem cell4_arrivals :
    iter 114 10572562 = 1 ∧ iter 68 95153057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10572562 ↔ P 95153057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 10572562 = iter 113 95153057 := by
  decide +kernel
/-- Cell 5 at j = 573: u = 3 + 573*64 = 36675, B = 21124882, arrivals 72/88. -/
theorem cell5_arrivals :
    iter 72 21124882 = 1 ∧ iter 88 190123937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21124882 ↔ P 190123937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 87, value 2. -/
theorem cell5_meet : iter 87 21124882 = iter 87 190123937 := by
  decide +kernel
/-- Cell 6 at j = 573: u = 99 + 573*128 = 73443, B = 42303250, arrivals 192/89. -/
theorem cell6_arrivals :
    iter 192 42303250 = 1 ∧ iter 89 380729249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42303250 ↔ P 380729249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 42303250 ≠ iter k 380729249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 573: u = 35 + 573*256 = 146723, B = 84512530, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 84512530 = 1 ∧ iter 155 760612769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84512530 ↔ P 760612769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 62, value 33959. -/
theorem cell7_meet : iter 62 84512530 = iter 62 760612769 := by
  decide +kernel
/-- Cell 8 at j = 573: u = 419 + 573*512 = 293795, B = 169226002, arrivals 102/91. -/
theorem cell8_arrivals :
    iter 102 169226002 = 1 ∧ iter 91 1523034017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169226002 ↔ P 1523034017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 169226002 ≠ iter k 1523034017 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 573: u = 675 + 573*1024 = 587427, B = 338358034, arrivals 119/195. -/
theorem cell9_arrivals :
    iter 119 338358034 = 1 ∧ iter 195 3045222305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338358034 ↔ P 3045222305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 194, value 2. -/
theorem cell9_meet : iter 194 338358034 = iter 194 3045222305 := by
  decide +kernel
/-- Cell 10 at j = 573: u = 163 + 573*2048 = 1173667, B = 676032274, arrivals 112/112. -/
theorem cell10_arrivals :
    iter 112 676032274 = 1 ∧ iter 112 6084290465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676032274 ↔ P 6084290465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 76, value 12089. -/
theorem cell10_meet : iter 76 676032274 = iter 76 6084290465 := by
  decide +kernel
/-- Cell 11 at j = 573: u = 1187 + 573*4096 = 2348195, B = 1352560402, arrivals 132/254. -/
theorem cell11_arrivals :
    iter 132 1352560402 = 1 ∧ iter 254 12173043617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1352560402 ↔ P 12173043617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 253, value 2. -/
theorem cell11_meet : iter 253 1352560402 = iter 253 12173043617 := by
  decide +kernel
/-- Cell 12 at j = 573: u = 7331 + 573*8192 = 4701347, B = 2707975954, arrivals 95/133. -/
theorem cell12_arrivals :
    iter 95 2707975954 = 1 ∧ iter 133 24371783585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2707975954 ↔ P 24371783585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 132, value 2. -/
theorem cell12_meet : iter 132 2707975954 = iter 132 24371783585 := by
  decide +kernel
/-- Cell 13 at j = 573: u = 3235 + 573*16384 = 9391267, B = 5409369874, arrivals 218/237. -/
theorem cell13_arrivals :
    iter 218 5409369874 = 1 ∧ iter 237 48684328865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5409369874 ↔ P 48684328865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5409369874 ≠ iter k 48684328865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 573: u = 11427 + 573*32768 = 18787491, B = 10821594898, arrivals 97/200. -/
theorem cell14_arrivals :
    iter 97 10821594898 = 1 ∧ iter 200 97394354081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10821594898 ↔ P 97394354081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10821594898 ≠ iter k 97394354081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 573: u = 27811 + 573*131072 = 75132067, B = 43276070674, arrivals 137/221. -/
theorem cell16_arrivals :
    iter 137 43276070674 = 1 ∧ iter 221 389484636065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43276070674 ↔ P 389484636065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 220, value 2. -/
theorem cell16_meet : iter 220 43276070674 = iter 220 389484636065 := by
  decide +kernel
/-- Cell 17 at j = 573: u = 224419 + 573*262144 = 150432931, B = 86649368338, arrivals 100/146. -/
theorem cell17_arrivals :
    iter 100 86649368338 = 1 ∧ iter 146 779844315041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86649368338 ↔ P 779844315041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2. -/
theorem cell17_meet : iter 145 86649368338 = iter 145 779844315041 := by
  decide +kernel
/-- Cell 18 at j = 573: u = 93347 + 573*524288 = 300510371, B = 173093973778, arrivals 101/139. -/
theorem cell18_arrivals :
    iter 101 173093973778 = 1 ∧ iter 139 1557845764001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173093973778 ↔ P 1557845764001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 138, value 2. -/
theorem cell18_meet : iter 138 173093973778 = iter 138 1557845764001 := by
  decide +kernel
/-- Cell 28 at j = 573: u = 409824419 + 573*452984832 = 259970133155, B = 149742796697362, arrivals 209/293. -/
theorem cell28_arrivals :
    iter 209 149742796697362 = 1 ∧ iter 293 1347685170276257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149742796697362 ↔ P 1347685170276257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 292, value 2. -/
theorem cell28_meet : iter 292 149742796697362 = iter 292 1347685170276257 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 573: [1, 6, 8, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1320850 ≠ iter k 11887649 ∧
    iter k 42303250 ≠ iter k 380729249 ∧
    iter k 169226002 ≠ iter k 1523034017 ∧
    iter k 5409369874 ≠ iter k 48684328865 ∧
    iter k 10821594898 ≠ iter k 97394354081 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ573
