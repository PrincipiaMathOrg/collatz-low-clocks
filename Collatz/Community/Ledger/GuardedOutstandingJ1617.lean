set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1617.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1617, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1617 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1617.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1617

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










/-- Cell 0 at j = 1617: u = 0 + 1617*2 = 3234, B = 1862866, arrivals 151/243. -/
theorem cell0_arrivals :
    iter 151 1862866 = 1 ∧ iter 243 16765793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1862866 ↔ P 16765793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 242, value 2. -/
theorem cell0_meet : iter 242 1862866 = iter 242 16765793 := by
  decide +kernel
/-- Cell 1 at j = 1617: u = 1 + 1617*4 = 6469, B = 3726226, arrivals 95/179. -/
theorem cell1_arrivals :
    iter 95 3726226 = 1 ∧ iter 179 33536033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3726226 ↔ P 33536033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 178, value 2. -/
theorem cell1_meet : iter 178 3726226 = iter 178 33536033 := by
  decide +kernel
/-- Cell 2 at j = 1617: u = 7 + 1617*8 = 12943, B = 7455250, arrivals 153/61. -/
theorem cell2_arrivals :
    iter 153 7455250 = 1 ∧ iter 61 67097249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7455250 ↔ P 67097249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 2. -/
theorem cell2_meet : iter 152 7455250 = iter 152 67097249 := by
  decide +kernel
/-- Cell 3 at j = 1617: u = 11 + 1617*16 = 25883, B = 14908690, arrivals 124/162. -/
theorem cell3_arrivals :
    iter 124 14908690 = 1 ∧ iter 162 134178209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14908690 ↔ P 134178209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 14908690 = iter 161 134178209 := by
  decide +kernel
/-- Cell 4 at j = 1617: u = 19 + 1617*32 = 51763, B = 29815570, arrivals 182/182. -/
theorem cell4_arrivals :
    iter 182 29815570 = 1 ∧ iter 182 268340129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29815570 ↔ P 268340129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 1008551. -/
theorem cell4_meet : iter 35 29815570 = iter 35 268340129 := by
  decide +kernel
/-- Cell 5 at j = 1617: u = 3 + 1617*64 = 103491, B = 59610898, arrivals 194/61. -/
theorem cell5_arrivals :
    iter 194 59610898 = 1 ∧ iter 61 536498081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59610898 ↔ P 536498081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 59610898 ≠ iter k 536498081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1617: u = 99 + 1617*128 = 207075, B = 119275282, arrivals 157/100. -/
theorem cell6_arrivals :
    iter 157 119275282 = 1 ∧ iter 100 1073477537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119275282 ↔ P 1073477537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 119275282 ≠ iter k 1073477537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1617: u = 35 + 1617*256 = 413987, B = 238456594, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 238456594 = 1 ∧ iter 185 2146109345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238456594 ↔ P 2146109345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 35808878. -/
theorem cell7_meet : iter 17 238456594 = iter 17 2146109345 := by
  decide +kernel
/-- Cell 8 at j = 1617: u = 419 + 1617*512 = 828323, B = 477114130, arrivals 129/159. -/
theorem cell8_arrivals :
    iter 129 477114130 = 1 ∧ iter 159 4294027169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477114130 ↔ P 4294027169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 158, value 2. -/
theorem cell8_meet : iter 158 477114130 = iter 158 4294027169 := by
  decide +kernel
/-- Cell 9 at j = 1617: u = 675 + 1617*1024 = 1656483, B = 954134290, arrivals 141/141. -/
theorem cell9_arrivals :
    iter 141 954134290 = 1 ∧ iter 141 8587208609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954134290 ↔ P 8587208609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 126074. -/
theorem cell9_meet : iter 43 954134290 = iter 43 8587208609 := by
  decide +kernel
/-- Cell 10 at j = 1617: u = 163 + 1617*2048 = 3311779, B = 1907584786, arrivals 188/131. -/
theorem cell10_arrivals :
    iter 188 1907584786 = 1 ∧ iter 131 17168263073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1907584786 ↔ P 17168263073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1907584786 ≠ iter k 17168263073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1617: u = 1187 + 1617*4096 = 6624419, B = 3815665426, arrivals 170/105. -/
theorem cell11_arrivals :
    iter 170 3815665426 = 1 ∧ iter 105 34340988833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3815665426 ↔ P 34340988833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3815665426 ≠ iter k 34340988833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1617: u = 7331 + 1617*8192 = 13253795, B = 7634186002, arrivals 144/190. -/
theorem cell12_arrivals :
    iter 144 7634186002 = 1 ∧ iter 190 68707674017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7634186002 ↔ P 68707674017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 7634186002 = iter 189 68707674017 := by
  decide +kernel
/-- Cell 13 at j = 1617: u = 3235 + 1617*16384 = 26496163, B = 15261789970, arrivals 118/202. -/
theorem cell13_arrivals :
    iter 118 15261789970 = 1 ∧ iter 202 137356109729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15261789970 ↔ P 137356109729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 15261789970 = iter 201 137356109729 := by
  decide +kernel
/-- Cell 14 at j = 1617: u = 11427 + 1617*32768 = 52997283, B = 30526435090, arrivals 192/257. -/
theorem cell14_arrivals :
    iter 192 30526435090 = 1 ∧ iter 257 274737915809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30526435090 ↔ P 274737915809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30526435090 ≠ iter k 274737915809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1617: u = 27811 + 1617*131072 = 211971235, B = 122095431442, arrivals 194/167. -/
theorem cell16_arrivals :
    iter 194 122095431442 = 1 ∧ iter 167 1098858882977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122095431442 ↔ P 1098858882977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 122095431442 ≠ iter k 1098858882977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1617: u = 224419 + 1617*262144 = 424111267, B = 244288089874, arrivals 141/138. -/
theorem cell17_arrivals :
    iter 141 244288089874 = 1 ∧ iter 138 2198592808865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244288089874 ↔ P 2198592808865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 244288089874 ≠ iter k 2198592808865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1617: u = 93347 + 1617*524288 = 847867043, B = 488371416850, arrivals 169/131. -/
theorem cell18_arrivals :
    iter 169 488371416850 = 1 ∧ iter 131 4395342751649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488371416850 ↔ P 4395342751649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 488371416850 = iter 168 4395342751649 := by
  decide +kernel
/-- Cell 28 at j = 1617: u = 409824419 + 1617*452984832 = 732886297763, B = 422142507511570, arrivals 212/212. -/
theorem cell28_arrivals :
    iter 212 422142507511570 = 1 ∧ iter 212 3799282567604129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422142507511570 ↔ P 3799282567604129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 31375859996. -/
theorem cell28_meet : iter 47 422142507511570 = iter 47 3799282567604129 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1617: [5, 6, 10, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 59610898 ≠ iter k 536498081 ∧
    iter k 119275282 ≠ iter k 1073477537 ∧
    iter k 1907584786 ≠ iter k 17168263073 ∧
    iter k 3815665426 ≠ iter k 34340988833 ∧
    iter k 30526435090 ≠ iter k 274737915809 ∧
    iter k 122095431442 ≠ iter k 1098858882977 ∧
    iter k 244288089874 ≠ iter k 2198592808865 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1617
