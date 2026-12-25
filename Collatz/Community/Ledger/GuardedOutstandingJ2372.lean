set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2372.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2372, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2372 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2372.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2372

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










/-- Cell 0 at j = 2372: u = 0 + 2372*2 = 4744, B = 2732626, arrivals 77/142. -/
theorem cell0_arrivals :
    iter 77 2732626 = 1 ∧ iter 142 24593633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2732626 ↔ P 24593633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2732626 ≠ iter k 24593633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2372: u = 1 + 2372*4 = 9489, B = 5465746, arrivals 151/170. -/
theorem cell1_arrivals :
    iter 151 5465746 = 1 ∧ iter 170 49191713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5465746 ↔ P 49191713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5465746 ≠ iter k 49191713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2372: u = 7 + 2372*8 = 18983, B = 10934290, arrivals 125/133. -/
theorem cell2_arrivals :
    iter 125 10934290 = 1 ∧ iter 133 98408609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10934290 ↔ P 98408609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 10934290 = iter 132 98408609 := by
  decide +kernel
/-- Cell 3 at j = 2372: u = 11 + 2372*16 = 37963, B = 21866770, arrivals 126/129. -/
theorem cell3_arrivals :
    iter 126 21866770 = 1 ∧ iter 129 196800929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21866770 ↔ P 196800929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21866770 ≠ iter k 196800929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2372: u = 19 + 2372*32 = 75923, B = 43731730, arrivals 78/127. -/
theorem cell4_arrivals :
    iter 78 43731730 = 1 ∧ iter 127 393585569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43731730 ↔ P 393585569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43731730 ≠ iter k 393585569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2372: u = 3 + 2372*64 = 151811, B = 87443218, arrivals 201/117. -/
theorem cell5_arrivals :
    iter 201 87443218 = 1 ∧ iter 117 786988961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87443218 ↔ P 786988961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 200, value 2. -/
theorem cell5_meet : iter 200 87443218 = iter 200 786988961 := by
  decide +kernel
/-- Cell 6 at j = 2372: u = 99 + 2372*128 = 303715, B = 174939922, arrivals 183/129. -/
theorem cell6_arrivals :
    iter 183 174939922 = 1 ∧ iter 129 1574459297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174939922 ↔ P 1574459297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 174939922 = iter 182 1574459297 := by
  decide +kernel
/-- Cell 7 at j = 2372: u = 35 + 2372*256 = 607267, B = 349785874, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 349785874 = 1 ∧ iter 84 3148072865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349785874 ↔ P 3148072865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35018084. -/
theorem cell7_meet : iter 16 349785874 = iter 16 3148072865 := by
  decide +kernel
/-- Cell 8 at j = 2372: u = 419 + 2372*512 = 1214883, B = 699772690, arrivals 150/139. -/
theorem cell8_arrivals :
    iter 150 699772690 = 1 ∧ iter 139 6297954209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699772690 ↔ P 6297954209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 699772690 ≠ iter k 6297954209 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2372: u = 675 + 2372*1024 = 2429603, B = 1399451410, arrivals 159/151. -/
theorem cell9_arrivals :
    iter 159 1399451410 = 1 ∧ iter 151 12595062689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1399451410 ↔ P 12595062689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 1399451410 = iter 158 12595062689 := by
  decide +kernel
/-- Cell 10 at j = 2372: u = 163 + 2372*2048 = 4858019, B = 2798219026, arrivals 141/225. -/
theorem cell10_arrivals :
    iter 141 2798219026 = 1 ∧ iter 225 25183971233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2798219026 ↔ P 25183971233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 224, value 2. -/
theorem cell10_meet : iter 224 2798219026 = iter 224 25183971233 := by
  decide +kernel
/-- Cell 11 at j = 2372: u = 1187 + 2372*4096 = 9716899, B = 5596933906, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 5596933906 = 1 ∧ iter 180 50372405153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5596933906 ↔ P 50372405153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 132967838. -/
theorem cell11_meet : iter 26 5596933906 = iter 26 50372405153 := by
  decide +kernel
/-- Cell 12 at j = 2372: u = 7331 + 2372*8192 = 19438755, B = 11196722962, arrivals 181/154. -/
theorem cell12_arrivals :
    iter 181 11196722962 = 1 ∧ iter 154 100770506657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11196722962 ↔ P 100770506657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11196722962 ≠ iter k 100770506657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2372: u = 3235 + 2372*16384 = 38866083, B = 22386863890, arrivals 209/228. -/
theorem cell13_arrivals :
    iter 209 22386863890 = 1 ∧ iter 228 201481775009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22386863890 ↔ P 201481775009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22386863890 ≠ iter k 201481775009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2372: u = 11427 + 2372*32768 = 77737123, B = 44776582930, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 44776582930 = 1 ∧ iter 164 402989246369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44776582930 ↔ P 402989246369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 2665433. -/
theorem cell14_meet : iter 60 44776582930 = iter 60 402989246369 := by
  decide +kernel
/-- Cell 16 at j = 2372: u = 27811 + 2372*131072 = 310930595, B = 179096022802, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 179096022802 = 1 ∧ iter 142 1611864205217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179096022802 ↔ P 1611864205217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 303249467. -/
theorem cell16_meet : iter 52 179096022802 = iter 52 1611864205217 := by
  decide +kernel
/-- Cell 17 at j = 2372: u = 224419 + 2372*262144 = 622029987, B = 358289272594, arrivals 167/167. -/
theorem cell17_arrivals :
    iter 167 358289272594 = 1 ∧ iter 167 3224603453345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358289272594 ↔ P 3224603453345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 41, value 21040949. -/
theorem cell17_meet : iter 41 358289272594 = iter 41 3224603453345 := by
  decide +kernel
/-- Cell 18 at j = 2372: u = 93347 + 2372*524288 = 1243704483, B = 716373782290, arrivals 233/233. -/
theorem cell18_arrivals :
    iter 233 716373782290 = 1 ∧ iter 233 6447364040609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716373782290 ↔ P 6447364040609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 5059793. -/
theorem cell18_meet : iter 71 716373782290 = iter 71 6447364040609 := by
  decide +kernel
/-- Cell 28 at j = 2372: u = 409824419 + 2372*452984832 = 1074889845923, B = 619136551251730, arrivals 181/257. -/
theorem cell28_arrivals :
    iter 181 619136551251730 = 1 ∧ iter 257 5572228961265569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619136551251730 ↔ P 5572228961265569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 619136551251730 = iter 256 5572228961265569 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2372: [0, 1, 3, 4, 8, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2732626 ≠ iter k 24593633 ∧
    iter k 5465746 ≠ iter k 49191713 ∧
    iter k 21866770 ≠ iter k 196800929 ∧
    iter k 43731730 ≠ iter k 393585569 ∧
    iter k 699772690 ≠ iter k 6297954209 ∧
    iter k 11196722962 ≠ iter k 100770506657 ∧
    iter k 22386863890 ≠ iter k 201481775009 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2372
