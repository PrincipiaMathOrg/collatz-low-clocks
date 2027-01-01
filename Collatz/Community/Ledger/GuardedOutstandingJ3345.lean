set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3345.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3345, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3345 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3345.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3345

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










/-- Cell 0 at j = 3345: u = 0 + 3345*2 = 6690, B = 3853522, arrivals 179/179. -/
theorem cell0_arrivals :
    iter 179 3853522 = 1 ∧ iter 179 34681697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3853522 ↔ P 34681697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 879866. -/
theorem cell0_meet : iter 37 3853522 = iter 37 34681697 := by
  decide +kernel
/-- Cell 1 at j = 3345: u = 1 + 3345*4 = 13381, B = 7707538, arrivals 142/85. -/
theorem cell1_arrivals :
    iter 142 7707538 = 1 ∧ iter 85 69367841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7707538 ↔ P 69367841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7707538 ≠ iter k 69367841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3345: u = 7 + 3345*8 = 26767, B = 15417874, arrivals 105/105. -/
theorem cell2_arrivals :
    iter 105 15417874 = 1 ∧ iter 105 138760865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15417874 ↔ P 138760865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 463583. -/
theorem cell2_meet : iter 32 15417874 = iter 32 138760865 := by
  decide +kernel
/-- Cell 3 at j = 3345: u = 11 + 3345*16 = 53531, B = 30833938, arrivals 163/106. -/
theorem cell3_arrivals :
    iter 163 30833938 = 1 ∧ iter 106 277505441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30833938 ↔ P 277505441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30833938 ≠ iter k 277505441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3345: u = 19 + 3345*32 = 107059, B = 61666066, arrivals 107/107. -/
theorem cell4_arrivals :
    iter 107 61666066 = 1 ∧ iter 107 554994593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61666066 ↔ P 554994593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 5208950. -/
theorem cell4_meet : iter 21 61666066 = iter 21 554994593 := by
  decide +kernel
/-- Cell 5 at j = 3345: u = 3 + 3345*64 = 214083, B = 123311890, arrivals 184/184. -/
theorem cell5_arrivals :
    iter 184 123311890 = 1 ∧ iter 184 1109807009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123311890 ↔ P 1109807009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 1307. -/
theorem cell5_meet : iter 72 123311890 = iter 72 1109807009 := by
  decide +kernel
/-- Cell 6 at j = 3345: u = 99 + 3345*128 = 428259, B = 246677266, arrivals 185/109. -/
theorem cell6_arrivals :
    iter 185 246677266 = 1 ∧ iter 109 2220095393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246677266 ↔ P 2220095393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 246677266 = iter 184 2220095393 := by
  decide +kernel
/-- Cell 7 at j = 3345: u = 35 + 3345*256 = 856355, B = 493260562, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 493260562 = 1 ∧ iter 175 4439345057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493260562 ↔ P 4439345057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 74072630. -/
theorem cell7_meet : iter 17 493260562 = iter 17 4439345057 := by
  decide +kernel
/-- Cell 8 at j = 3345: u = 419 + 3345*512 = 1713059, B = 986722066, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 986722066 = 1 ∧ iter 149 8880498593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986722066 ↔ P 8880498593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 11720909. -/
theorem cell8_meet : iter 27 986722066 = iter 27 8880498593 := by
  decide +kernel
/-- Cell 9 at j = 3345: u = 675 + 3345*1024 = 3425955, B = 1973350162, arrivals 131/177. -/
theorem cell9_arrivals :
    iter 131 1973350162 = 1 ∧ iter 177 17760151457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1973350162 ↔ P 17760151457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 1973350162 = iter 176 17760151457 := by
  decide +kernel
/-- Cell 10 at j = 3345: u = 163 + 3345*2048 = 6850723, B = 3946016530, arrivals 159/162. -/
theorem cell10_arrivals :
    iter 159 3946016530 = 1 ∧ iter 162 35514148769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3946016530 ↔ P 35514148769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3946016530 ≠ iter k 35514148769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3345: u = 1187 + 3345*4096 = 13702307, B = 7892528914, arrivals 133/236. -/
theorem cell11_arrivals :
    iter 133 7892528914 = 1 ∧ iter 236 71032760225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7892528914 ↔ P 71032760225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7892528914 ≠ iter k 71032760225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3345: u = 7331 + 3345*8192 = 27409571, B = 15787912978, arrivals 191/115. -/
theorem cell12_arrivals :
    iter 191 15787912978 = 1 ∧ iter 115 142091216801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15787912978 ↔ P 142091216801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15787912978 = iter 190 142091216801 := by
  decide +kernel
/-- Cell 13 at j = 3345: u = 3235 + 3345*16384 = 54807715, B = 31569243922, arrivals 116/181. -/
theorem cell13_arrivals :
    iter 116 31569243922 = 1 ∧ iter 181 284123195297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31569243922 ↔ P 284123195297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31569243922 ≠ iter k 284123195297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3345: u = 11427 + 3345*32768 = 109620387, B = 63141342994, arrivals 182/174. -/
theorem cell14_arrivals :
    iter 182 63141342994 = 1 ∧ iter 174 568272086945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63141342994 ↔ P 568272086945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 63141342994 = iter 181 568272086945 := by
  decide +kernel
/-- Cell 16 at j = 3345: u = 27811 + 3345*131072 = 438463651, B = 252555063058, arrivals 184/260. -/
theorem cell16_arrivals :
    iter 184 252555063058 = 1 ∧ iter 260 2272995567521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252555063058 ↔ P 2272995567521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 259, value 2. -/
theorem cell16_meet : iter 259 252555063058 = iter 259 2272995567521 := by
  decide +kernel
/-- Cell 17 at j = 3345: u = 224419 + 3345*262144 = 877096099, B = 505207353106, arrivals 158/139. -/
theorem cell17_arrivals :
    iter 158 505207353106 = 1 ∧ iter 139 4546866177953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505207353106 ↔ P 4546866177953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 505207353106 ≠ iter k 4546866177953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3345: u = 93347 + 3345*524288 = 1753836707, B = 1010209943314, arrivals 262/124. -/
theorem cell18_arrivals :
    iter 262 1010209943314 = 1 ∧ iter 124 9091889489825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010209943314 ↔ P 9091889489825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 1010209943314 = iter 261 9091889489825 := by
  decide +kernel
/-- Cell 28 at j = 3345: u = 409824419 + 3345*452984832 = 1515644087459, B = 873010994376466, arrivals 126/126. -/
theorem cell28_arrivals :
    iter 126 873010994376466 = 1 ∧ iter 126 7857098949388193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873010994376466 ↔ P 7857098949388193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 10705088. -/
theorem cell28_meet : iter 77 873010994376466 = iter 77 7857098949388193 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3345: [1, 3, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7707538 ≠ iter k 69367841 ∧
    iter k 30833938 ≠ iter k 277505441 ∧
    iter k 3946016530 ≠ iter k 35514148769 ∧
    iter k 7892528914 ≠ iter k 71032760225 ∧
    iter k 31569243922 ≠ iter k 284123195297 ∧
    iter k 505207353106 ≠ iter k 4546866177953 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3345
