set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3640.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3640, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3640 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3640.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3640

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










/-- Cell 0 at j = 3640: u = 0 + 3640*2 = 7280, B = 4193362, arrivals 119/92. -/
theorem cell0_arrivals :
    iter 119 4193362 = 1 ∧ iter 92 37740257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4193362 ↔ P 37740257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4193362 ≠ iter k 37740257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3640: u = 1 + 3640*4 = 14561, B = 8387218, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8387218 = 1 ∧ iter 120 75484961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8387218 ↔ P 75484961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 71, value 43193. -/
theorem cell1_meet : iter 71 8387218 = iter 71 75484961 := by
  decide +kernel
/-- Cell 2 at j = 3640: u = 7 + 3640*8 = 29127, B = 16777234, arrivals 113/197. -/
theorem cell2_arrivals :
    iter 113 16777234 = 1 ∧ iter 197 150995105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16777234 ↔ P 150995105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 16777234 = iter 196 150995105 := by
  decide +kernel
/-- Cell 3 at j = 3640: u = 11 + 3640*16 = 58251, B = 33552658, arrivals 114/179. -/
theorem cell3_arrivals :
    iter 114 33552658 = 1 ∧ iter 179 301973921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33552658 ↔ P 301973921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33552658 ≠ iter k 301973921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3640: u = 19 + 3640*32 = 116499, B = 67103506, arrivals 96/123. -/
theorem cell4_arrivals :
    iter 96 67103506 = 1 ∧ iter 123 603931553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67103506 ↔ P 603931553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67103506 ≠ iter k 603931553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3640: u = 3 + 3640*64 = 232963, B = 134186770, arrivals 154/181. -/
theorem cell5_arrivals :
    iter 154 134186770 = 1 ∧ iter 181 1207680929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134186770 ↔ P 1207680929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 134186770 ≠ iter k 1207680929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3640: u = 99 + 3640*128 = 466019, B = 268427026, arrivals 182/117. -/
theorem cell6_arrivals :
    iter 182 268427026 = 1 ∧ iter 117 2415843233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268427026 ↔ P 2415843233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 268427026 ≠ iter k 2415843233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3640: u = 35 + 3640*256 = 931875, B = 536760082, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 536760082 = 1 ∧ iter 126 4830840737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536760082 ↔ P 4830840737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53736617. -/
theorem cell7_meet : iter 16 536760082 = iter 16 4830840737 := by
  decide +kernel
/-- Cell 8 at j = 3640: u = 419 + 3640*512 = 1864099, B = 1073721106, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1073721106 = 1 ∧ iter 184 9663489953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073721106 ↔ P 9663489953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 80620013. -/
theorem cell8_meet : iter 18 1073721106 = iter 18 9663489953 := by
  decide +kernel
/-- Cell 9 at j = 3640: u = 675 + 3640*1024 = 3728035, B = 2147348242, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 2147348242 = 1 ∧ iter 128 19326134177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2147348242 ↔ P 19326134177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 3231947. -/
theorem cell9_meet : iter 49 2147348242 = iter 49 19326134177 := by
  decide +kernel
/-- Cell 10 at j = 3640: u = 163 + 3640*2048 = 7454883, B = 4294012690, arrivals 129/243. -/
theorem cell10_arrivals :
    iter 129 4294012690 = 1 ∧ iter 243 38646114209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4294012690 ↔ P 38646114209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 242, value 2. -/
theorem cell10_meet : iter 242 4294012690 = iter 242 38646114209 := by
  decide +kernel
/-- Cell 11 at j = 3640: u = 1187 + 3640*4096 = 14910627, B = 8588521234, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8588521234 = 1 ∧ iter 130 77296691105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8588521234 ↔ P 77296691105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 36314696. -/
theorem cell11_meet : iter 38 8588521234 = iter 38 77296691105 := by
  decide +kernel
/-- Cell 12 at j = 3640: u = 7331 + 3640*8192 = 29826211, B = 17179897618, arrivals 123/207. -/
theorem cell12_arrivals :
    iter 123 17179897618 = 1 ∧ iter 207 154619078561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17179897618 ↔ P 154619078561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 17179897618 = iter 206 154619078561 := by
  decide +kernel
/-- Cell 13 at j = 3640: u = 3235 + 3640*16384 = 59640995, B = 34353213202, arrivals 162/246. -/
theorem cell13_arrivals :
    iter 162 34353213202 = 1 ∧ iter 246 309178918817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34353213202 ↔ P 309178918817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 245, value 2. -/
theorem cell13_meet : iter 245 34353213202 = iter 245 309178918817 := by
  decide +kernel
/-- Cell 14 at j = 3640: u = 11427 + 3640*32768 = 119286947, B = 68709281554, arrivals 117/152. -/
theorem cell14_arrivals :
    iter 117 68709281554 = 1 ∧ iter 152 618383533985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68709281554 ↔ P 618383533985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68709281554 ≠ iter k 618383533985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3640: u = 27811 + 3640*131072 = 477129891, B = 274826817298, arrivals 135/165. -/
theorem cell16_arrivals :
    iter 135 274826817298 = 1 ∧ iter 165 2473441355681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274826817298 ↔ P 2473441355681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 274826817298 = iter 164 2473441355681 := by
  decide +kernel
/-- Cell 17 at j = 3640: u = 224419 + 3640*262144 = 954428579, B = 549750861586, arrivals 185/139. -/
theorem cell17_arrivals :
    iter 185 549750861586 = 1 ∧ iter 139 4947757754273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549750861586 ↔ P 4947757754273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 549750861586 = iter 184 4947757754273 := by
  decide +kernel
/-- Cell 18 at j = 3640: u = 93347 + 3640*524288 = 1908501667, B = 1099296960274, arrivals 137/189. -/
theorem cell18_arrivals :
    iter 137 1099296960274 = 1 ∧ iter 189 9893672642465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099296960274 ↔ P 9893672642465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 1099296960274 = iter 188 9893672642465 := by
  decide +kernel
/-- Cell 28 at j = 3640: u = 409824419 + 3640*452984832 = 1649274612899, B = 949982177029906, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 949982177029906 = 1 ∧ iter 218 8549839593269153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949982177029906 ↔ P 8549839593269153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 212, value 20. -/
theorem cell28_meet : iter 212 949982177029906 = iter 212 8549839593269153 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3640: [0, 3, 4, 5, 6, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4193362 ≠ iter k 37740257 ∧
    iter k 33552658 ≠ iter k 301973921 ∧
    iter k 67103506 ≠ iter k 603931553 ∧
    iter k 134186770 ≠ iter k 1207680929 ∧
    iter k 268427026 ≠ iter k 2415843233 ∧
    iter k 68709281554 ≠ iter k 618383533985 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3640
