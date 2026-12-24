set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1358.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1358, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1358 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1358.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1358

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










/-- Cell 0 at j = 1358: u = 0 + 1358*2 = 2716, B = 1564498, arrivals 116/89. -/
theorem cell0_arrivals :
    iter 116 1564498 = 1 ∧ iter 89 14080481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1564498 ↔ P 14080481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1564498 ≠ iter k 14080481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1358: u = 1 + 1358*4 = 5433, B = 3129490, arrivals 90/71. -/
theorem cell1_arrivals :
    iter 90 3129490 = 1 ∧ iter 71 28165409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3129490 ↔ P 28165409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3129490 ≠ iter k 28165409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1358: u = 7 + 1358*8 = 10871, B = 6261778, arrivals 129/194. -/
theorem cell2_arrivals :
    iter 129 6261778 = 1 ∧ iter 194 56356001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6261778 ↔ P 56356001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6261778 ≠ iter k 56356001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1358: u = 11 + 1358*16 = 21739, B = 12521746, arrivals 138/149. -/
theorem cell3_arrivals :
    iter 138 12521746 = 1 ∧ iter 149 112695713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12521746 ↔ P 112695713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12521746 ≠ iter k 112695713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1358: u = 19 + 1358*32 = 43475, B = 25041682, arrivals 131/93. -/
theorem cell4_arrivals :
    iter 131 25041682 = 1 ∧ iter 93 225375137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25041682 ↔ P 225375137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 25041682 = iter 130 225375137 := by
  decide +kernel
/-- Cell 5 at j = 1358: u = 3 + 1358*64 = 86915, B = 50063122, arrivals 94/205. -/
theorem cell5_arrivals :
    iter 94 50063122 = 1 ∧ iter 205 450568097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50063122 ↔ P 450568097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50063122 ≠ iter k 450568097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1358: u = 99 + 1358*128 = 173923, B = 100179730, arrivals 141/217. -/
theorem cell6_arrivals :
    iter 141 100179730 = 1 ∧ iter 217 901617569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100179730 ↔ P 901617569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 216, value 2. -/
theorem cell6_meet : iter 216 100179730 = iter 216 901617569 := by
  decide +kernel
/-- Cell 7 at j = 1358: u = 35 + 1358*256 = 347683, B = 200265490, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 200265490 = 1 ∧ iter 96 1802389409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200265490 ↔ P 1802389409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 2819414. -/
theorem cell7_meet : iter 22 200265490 = iter 22 1802389409 := by
  decide +kernel
/-- Cell 8 at j = 1358: u = 419 + 1358*512 = 695715, B = 400731922, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 400731922 = 1 ∧ iter 143 3606587297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400731922 ↔ P 3606587297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 45133247. -/
theorem cell8_meet : iter 19 400731922 = iter 19 3606587297 := by
  decide +kernel
/-- Cell 9 at j = 1358: u = 675 + 1358*1024 = 1391267, B = 801369874, arrivals 163/163. -/
theorem cell9_arrivals :
    iter 163 801369874 = 1 ∧ iter 163 7212328865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801369874 ↔ P 7212328865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 91, value 77456. -/
theorem cell9_meet : iter 91 801369874 = iter 91 7212328865 := by
  decide +kernel
/-- Cell 10 at j = 1358: u = 163 + 1358*2048 = 2781347, B = 1602055954, arrivals 99/99. -/
theorem cell10_arrivals :
    iter 99 1602055954 = 1 ∧ iter 99 14418503585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1602055954 ↔ P 14418503585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 11. -/
theorem cell10_meet : iter 89 1602055954 = iter 89 14418503585 := by
  decide +kernel
/-- Cell 11 at j = 1358: u = 1187 + 1358*4096 = 5563555, B = 3204607762, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 3204607762 = 1 ∧ iter 146 28841469857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3204607762 ↔ P 28841469857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 4014812. -/
theorem cell11_meet : iter 35 3204607762 = iter 35 28841469857 := by
  decide +kernel
/-- Cell 12 at j = 1358: u = 7331 + 1358*8192 = 11132067, B = 6412070674, arrivals 139/139. -/
theorem cell12_arrivals :
    iter 139 6412070674 = 1 ∧ iter 139 57708636065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6412070674 ↔ P 57708636065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 59573. -/
theorem cell12_meet : iter 50 6412070674 = iter 50 57708636065 := by
  decide +kernel
/-- Cell 13 at j = 1358: u = 3235 + 1358*16384 = 22252707, B = 12817559314, arrivals 205/178. -/
theorem cell13_arrivals :
    iter 205 12817559314 = 1 ∧ iter 178 115358033825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12817559314 ↔ P 115358033825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12817559314 ≠ iter k 115358033825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1358: u = 11427 + 1358*32768 = 44510371, B = 25637973778, arrivals 84/168. -/
theorem cell14_arrivals :
    iter 84 25637973778 = 1 ∧ iter 168 230741764001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25637973778 ↔ P 230741764001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 25637973778 = iter 167 230741764001 := by
  decide +kernel
/-- Cell 16 at j = 1358: u = 27811 + 1358*131072 = 178023587, B = 102541586194, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 102541586194 = 1 ∧ iter 208 922874275745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102541586194 ↔ P 922874275745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 289049870. -/
theorem cell16_meet : iter 37 102541586194 = iter 37 922874275745 := by
  decide +kernel
/-- Cell 17 at j = 1358: u = 224419 + 1358*262144 = 356215971, B = 205180399378, arrivals 152/228. -/
theorem cell17_arrivals :
    iter 152 205180399378 = 1 ∧ iter 228 1846623594401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205180399378 ↔ P 1846623594401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 205180399378 = iter 227 1846623594401 := by
  decide +kernel
/-- Cell 18 at j = 1358: u = 93347 + 1358*524288 = 712076451, B = 410156035858, arrivals 153/183. -/
theorem cell18_arrivals :
    iter 153 410156035858 = 1 ∧ iter 183 3691404322721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410156035858 ↔ P 3691404322721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 410156035858 = iter 182 3691404322721 := by
  decide +kernel
/-- Cell 28 at j = 1358: u = 409824419 + 1358*452984832 = 615563226275, B = 354564418334482, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 354564418334482 = 1 ∧ iter 196 3191079765010337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354564418334482 ↔ P 3191079765010337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 1878232637. -/
theorem cell28_meet : iter 73 354564418334482 = iter 73 3191079765010337 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1358: [0, 1, 2, 3, 5, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1564498 ≠ iter k 14080481 ∧
    iter k 3129490 ≠ iter k 28165409 ∧
    iter k 6261778 ≠ iter k 56356001 ∧
    iter k 12521746 ≠ iter k 112695713 ∧
    iter k 50063122 ≠ iter k 450568097 ∧
    iter k 12817559314 ≠ iter k 115358033825 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1358
