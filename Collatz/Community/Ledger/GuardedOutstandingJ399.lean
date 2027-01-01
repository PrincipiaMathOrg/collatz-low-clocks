set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 399.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 399, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 399 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 399.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ399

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










/-- Cell 0 at j = 399: u = 0 + 399*2 = 798, B = 459730, arrivals 41/130. -/
theorem cell0_arrivals :
    iter 41 459730 = 1 ∧ iter 130 4137569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459730 ↔ P 4137569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 459730 ≠ iter k 4137569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 399: u = 1 + 399*4 = 1597, B = 919954, arrivals 131/93. -/
theorem cell1_arrivals :
    iter 131 919954 = 1 ∧ iter 93 8279585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919954 ↔ P 8279585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 919954 = iter 130 8279585 := by
  decide +kernel
/-- Cell 2 at j = 399: u = 7 + 399*8 = 3199, B = 1842706, arrivals 86/216. -/
theorem cell2_arrivals :
    iter 86 1842706 = 1 ∧ iter 216 16584353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1842706 ↔ P 16584353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 215, value 2. -/
theorem cell2_meet : iter 215 1842706 = iter 215 16584353 := by
  decide +kernel
/-- Cell 3 at j = 399: u = 11 + 399*16 = 6395, B = 3683602, arrivals 87/95. -/
theorem cell3_arrivals :
    iter 87 3683602 = 1 ∧ iter 95 33152417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3683602 ↔ P 33152417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 2. -/
theorem cell3_meet : iter 94 3683602 = iter 94 33152417 := by
  decide +kernel
/-- Cell 4 at j = 399: u = 19 + 399*32 = 12787, B = 7365394, arrivals 134/172. -/
theorem cell4_arrivals :
    iter 134 7365394 = 1 ∧ iter 172 66288545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7365394 ↔ P 66288545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 7365394 = iter 171 66288545 := by
  decide +kernel
/-- Cell 5 at j = 399: u = 3 + 399*64 = 25539, B = 14710546, arrivals 135/154. -/
theorem cell5_arrivals :
    iter 135 14710546 = 1 ∧ iter 154 132394913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14710546 ↔ P 132394913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14710546 ≠ iter k 132394913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 399: u = 99 + 399*128 = 51171, B = 29474578, arrivals 79/98. -/
theorem cell6_arrivals :
    iter 79 29474578 = 1 ∧ iter 98 265271201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29474578 ↔ P 265271201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 29474578 ≠ iter k 265271201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 399: u = 35 + 399*256 = 102179, B = 58855186, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 58855186 = 1 ∧ iter 175 529696673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58855186 ↔ P 529696673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 13257371. -/
theorem cell7_meet : iter 18 58855186 = iter 18 529696673 := by
  decide +kernel
/-- Cell 8 at j = 399: u = 419 + 399*512 = 204707, B = 117911314, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 117911314 = 1 ∧ iter 100 1061201825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117911314 ↔ P 1061201825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 1575704. -/
theorem cell8_meet : iter 30 117911314 = iter 30 1061201825 := by
  decide +kernel
/-- Cell 9 at j = 399: u = 675 + 399*1024 = 409251, B = 235728658, arrivals 185/177. -/
theorem cell9_arrivals :
    iter 185 235728658 = 1 ∧ iter 177 2121557921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235728658 ↔ P 2121557921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 235728658 = iter 184 2121557921 := by
  decide +kernel
/-- Cell 10 at j = 399: u = 163 + 399*2048 = 817315, B = 470773522, arrivals 140/148. -/
theorem cell10_arrivals :
    iter 140 470773522 = 1 ∧ iter 148 4236961697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470773522 ↔ P 4236961697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 470773522 = iter 147 4236961697 := by
  decide +kernel
/-- Cell 11 at j = 399: u = 1187 + 399*4096 = 1635491, B = 942042898, arrivals 122/141. -/
theorem cell11_arrivals :
    iter 122 942042898 = 1 ∧ iter 141 8478386081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942042898 ↔ P 8478386081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 942042898 ≠ iter k 8478386081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 399: u = 7331 + 399*8192 = 3275939, B = 1886940946, arrivals 96/118. -/
theorem cell12_arrivals :
    iter 96 1886940946 = 1 ∧ iter 118 16982468513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1886940946 ↔ P 16982468513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 2. -/
theorem cell12_meet : iter 117 1886940946 = iter 117 16982468513 := by
  decide +kernel
/-- Cell 13 at j = 399: u = 3235 + 399*16384 = 6540451, B = 3767299858, arrivals 227/227. -/
theorem cell13_arrivals :
    iter 227 3767299858 = 1 ∧ iter 227 33905698721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3767299858 ↔ P 33905698721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 7560155. -/
theorem cell13_meet : iter 47 3767299858 = iter 47 33905698721 := by
  decide +kernel
/-- Cell 14 at j = 399: u = 11427 + 399*32768 = 13085859, B = 7537454866, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 7537454866 = 1 ∧ iter 144 67837093793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7537454866 ↔ P 67837093793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 58, value 598247. -/
theorem cell14_meet : iter 58 7537454866 = iter 58 67837093793 := by
  decide +kernel
/-- Cell 16 at j = 399: u = 27811 + 399*131072 = 52325539, B = 30139510546, arrivals 92/211. -/
theorem cell16_arrivals :
    iter 92 30139510546 = 1 ∧ iter 211 271255594913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30139510546 ↔ P 271255594913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 30139510546 ≠ iter k 271255594913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 399: u = 224419 + 399*262144 = 104819875, B = 60376248082, arrivals 123/139. -/
theorem cell17_arrivals :
    iter 123 60376248082 = 1 ∧ iter 139 543386232737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60376248082 ↔ P 543386232737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 60376248082 = iter 138 543386232737 := by
  decide +kernel
/-- Cell 18 at j = 399: u = 93347 + 399*524288 = 209284259, B = 120547733266, arrivals 110/213. -/
theorem cell18_arrivals :
    iter 110 120547733266 = 1 ∧ iter 213 1084929599393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120547733266 ↔ P 1084929599393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 120547733266 ≠ iter k 1084929599393 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 399: u = 409824419 + 399*452984832 = 181150772387, B = 104342844894994, arrivals 229/218. -/
theorem cell28_arrivals :
    iter 229 104342844894994 = 1 ∧ iter 218 939085604054945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104342844894994 ↔ P 939085604054945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 104342844894994 ≠ iter k 939085604054945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 399: [0, 5, 6, 11, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 459730 ≠ iter k 4137569 ∧
    iter k 14710546 ≠ iter k 132394913 ∧
    iter k 29474578 ≠ iter k 265271201 ∧
    iter k 942042898 ≠ iter k 8478386081 ∧
    iter k 30139510546 ≠ iter k 271255594913 ∧
    iter k 120547733266 ≠ iter k 1084929599393 ∧
    iter k 104342844894994 ≠ iter k 939085604054945 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ399
