set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2766.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2766, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2766 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2766.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2766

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










/-- Cell 0 at j = 2766: u = 0 + 2766*2 = 5532, B = 3186514, arrivals 71/109. -/
theorem cell0_arrivals :
    iter 71 3186514 = 1 ∧ iter 109 28678625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3186514 ↔ P 28678625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3186514 = iter 108 28678625 := by
  decide +kernel
/-- Cell 1 at j = 2766: u = 1 + 2766*4 = 11065, B = 6373522, arrivals 156/156. -/
theorem cell1_arrivals :
    iter 156 6373522 = 1 ∧ iter 156 57361697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6373522 ↔ P 57361697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 69, value 1622. -/
theorem cell1_meet : iter 69 6373522 = iter 69 57361697 := by
  decide +kernel
/-- Cell 2 at j = 2766: u = 7 + 2766*8 = 22135, B = 12749842, arrivals 157/138. -/
theorem cell2_arrivals :
    iter 157 12749842 = 1 ∧ iter 138 114748577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12749842 ↔ P 114748577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12749842 ≠ iter k 114748577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2766: u = 11 + 2766*16 = 44267, B = 25497874, arrivals 139/177. -/
theorem cell3_arrivals :
    iter 139 25497874 = 1 ∧ iter 177 229480865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25497874 ↔ P 229480865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 25497874 = iter 176 229480865 := by
  decide +kernel
/-- Cell 4 at j = 2766: u = 19 + 2766*32 = 88531, B = 50993938, arrivals 75/159. -/
theorem cell4_arrivals :
    iter 75 50993938 = 1 ∧ iter 159 458945441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50993938 ↔ P 458945441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 50993938 = iter 158 458945441 := by
  decide +kernel
/-- Cell 5 at j = 2766: u = 3 + 2766*64 = 177027, B = 101967634, arrivals 160/155. -/
theorem cell5_arrivals :
    iter 160 101967634 = 1 ∧ iter 155 917708705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101967634 ↔ P 917708705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101967634 ≠ iter k 917708705 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2766: u = 99 + 2766*128 = 354147, B = 203988754, arrivals 77/134. -/
theorem cell6_arrivals :
    iter 77 203988754 = 1 ∧ iter 134 1835898785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203988754 ↔ P 1835898785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 203988754 ≠ iter k 1835898785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2766: u = 35 + 2766*256 = 708131, B = 407883538, arrivals 78/135. -/
theorem cell7_arrivals :
    iter 78 407883538 = 1 ∧ iter 135 3670951841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407883538 ↔ P 3670951841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 407883538 ≠ iter k 3670951841 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2766: u = 419 + 2766*512 = 1416611, B = 815968018, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 815968018 = 1 ∧ iter 79 7343712161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815968018 ↔ P 7343712161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 91900055. -/
theorem cell8_meet : iter 19 815968018 = iter 19 7343712161 := by
  decide +kernel
/-- Cell 9 at j = 2766: u = 675 + 2766*1024 = 2833059, B = 1631842066, arrivals 164/137. -/
theorem cell9_arrivals :
    iter 164 1631842066 = 1 ∧ iter 137 14686578593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1631842066 ↔ P 14686578593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1631842066 ≠ iter k 14686578593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2766: u = 163 + 2766*2048 = 5664931, B = 3263000338, arrivals 165/119. -/
theorem cell10_arrivals :
    iter 165 3263000338 = 1 ∧ iter 119 29367003041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3263000338 ↔ P 29367003041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3263000338 = iter 164 29367003041 := by
  decide +kernel
/-- Cell 11 at j = 2766: u = 1187 + 2766*4096 = 11330723, B = 6526496530, arrivals 185/139. -/
theorem cell11_arrivals :
    iter 185 6526496530 = 1 ∧ iter 139 58738468769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6526496530 ↔ P 58738468769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 6526496530 = iter 184 58738468769 := by
  decide +kernel
/-- Cell 12 at j = 2766: u = 7331 + 2766*8192 = 22666403, B = 13055848210, arrivals 167/186. -/
theorem cell12_arrivals :
    iter 167 13055848210 = 1 ∧ iter 186 117502633889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13055848210 ↔ P 117502633889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13055848210 ≠ iter k 117502633889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2766: u = 3235 + 2766*16384 = 45321379, B = 26105114386, arrivals 168/179. -/
theorem cell13_arrivals :
    iter 168 26105114386 = 1 ∧ iter 179 234946029473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26105114386 ↔ P 234946029473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26105114386 ≠ iter k 234946029473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2766: u = 11427 + 2766*32768 = 90647715, B = 52213083922, arrivals 188/291. -/
theorem cell14_arrivals :
    iter 188 52213083922 = 1 ∧ iter 291 469917755297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52213083922 ↔ P 469917755297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52213083922 ≠ iter k 469917755297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2766: u = 27811 + 2766*131072 = 362572963, B = 208842026770, arrivals 236/182. -/
theorem cell16_arrivals :
    iter 236 208842026770 = 1 ∧ iter 182 1879578240929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208842026770 ↔ P 1879578240929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 235, value 2. -/
theorem cell16_meet : iter 235 208842026770 = iter 235 1879578240929 := by
  decide +kernel
/-- Cell 17 at j = 2766: u = 224419 + 2766*262144 = 725314723, B = 417781280530, arrivals 145/191. -/
theorem cell17_arrivals :
    iter 145 417781280530 = 1 ∧ iter 191 3760031524769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417781280530 ↔ P 3760031524769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 417781280530 = iter 190 3760031524769 := by
  decide +kernel
/-- Cell 18 at j = 2766: u = 93347 + 2766*524288 = 1450273955, B = 835357798162, arrivals 127/249. -/
theorem cell18_arrivals :
    iter 127 835357798162 = 1 ∧ iter 249 7518220183457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835357798162 ↔ P 7518220183457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 248, value 2. -/
theorem cell18_meet : iter 248 835357798162 = iter 248 7518220183457 := by
  decide +kernel
/-- Cell 28 at j = 2766: u = 409824419 + 2766*452984832 = 1253365869731, B = 721938740965138, arrivals 262/197. -/
theorem cell28_arrivals :
    iter 262 721938740965138 = 1 ∧ iter 197 6497448668686241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721938740965138 ↔ P 6497448668686241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 721938740965138 ≠ iter k 6497448668686241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2766: [2, 5, 6, 7, 9, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12749842 ≠ iter k 114748577 ∧
    iter k 101967634 ≠ iter k 917708705 ∧
    iter k 203988754 ≠ iter k 1835898785 ∧
    iter k 407883538 ≠ iter k 3670951841 ∧
    iter k 1631842066 ≠ iter k 14686578593 ∧
    iter k 13055848210 ≠ iter k 117502633889 ∧
    iter k 26105114386 ≠ iter k 234946029473 ∧
    iter k 52213083922 ≠ iter k 469917755297 ∧
    iter k 721938740965138 ≠ iter k 6497448668686241 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2766
