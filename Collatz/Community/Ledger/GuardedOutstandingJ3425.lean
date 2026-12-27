set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3425.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3425, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3425 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3425.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3425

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










/-- Cell 0 at j = 3425: u = 0 + 3425*2 = 6850, B = 3945682, arrivals 98/187. -/
theorem cell0_arrivals :
    iter 98 3945682 = 1 ∧ iter 187 35511137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3945682 ↔ P 35511137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3945682 ≠ iter k 35511137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3425: u = 1 + 3425*4 = 13701, B = 7891858, arrivals 96/199. -/
theorem cell1_arrivals :
    iter 96 7891858 = 1 ∧ iter 199 71026721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7891858 ↔ P 71026721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7891858 ≠ iter k 71026721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3425: u = 7 + 3425*8 = 27407, B = 15786514, arrivals 116/189. -/
theorem cell2_arrivals :
    iter 116 15786514 = 1 ∧ iter 189 142078625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15786514 ↔ P 142078625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15786514 ≠ iter k 142078625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3425: u = 11 + 3425*16 = 54811, B = 31571218, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 31571218 = 1 ∧ iter 101 284140961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31571218 ↔ P 284140961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 1694. -/
theorem cell3_meet : iter 76 31571218 = iter 76 284140961 := by
  decide +kernel
/-- Cell 4 at j = 3425: u = 19 + 3425*32 = 109619, B = 63140626, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 63140626 = 1 ∧ iter 126 568265633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63140626 ↔ P 568265633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 3000098. -/
theorem cell4_meet : iter 25 63140626 = iter 25 568265633 := by
  decide +kernel
/-- Cell 5 at j = 3425: u = 3 + 3425*64 = 219203, B = 126261010, arrivals 192/192. -/
theorem cell5_arrivals :
    iter 192 126261010 = 1 ∧ iter 192 1136349089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126261010 ↔ P 1136349089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 7998977. -/
theorem cell5_meet : iter 23 126261010 = iter 23 1136349089 := by
  decide +kernel
/-- Cell 6 at j = 3425: u = 99 + 3425*128 = 438499, B = 252575506, arrivals 193/193. -/
theorem cell6_arrivals :
    iter 193 252575506 = 1 ∧ iter 193 2273179553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252575506 ↔ P 2273179553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 12001007. -/
theorem cell6_meet : iter 25 252575506 = iter 25 2273179553 := by
  decide +kernel
/-- Cell 7 at j = 3425: u = 35 + 3425*256 = 876835, B = 505057042, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 505057042 = 1 ∧ iter 189 4545513377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505057042 ↔ P 4545513377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 75844100. -/
theorem cell7_meet : iter 17 505057042 = iter 17 4545513377 := by
  decide +kernel
/-- Cell 8 at j = 3425: u = 419 + 3425*512 = 1754019, B = 1010315026, arrivals 122/195. -/
theorem cell8_arrivals :
    iter 122 1010315026 = 1 ∧ iter 195 9092835233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010315026 ↔ P 9092835233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1010315026 ≠ iter k 9092835233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3425: u = 675 + 3425*1024 = 3507875, B = 2020536082, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 2020536082 = 1 ∧ iter 107 18184824737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2020536082 ↔ P 18184824737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 128006426. -/
theorem cell9_meet : iter 23 2020536082 = iter 23 18184824737 := by
  decide +kernel
/-- Cell 10 at j = 3425: u = 163 + 3425*2048 = 7014563, B = 4040388370, arrivals 151/124. -/
theorem cell10_arrivals :
    iter 151 4040388370 = 1 ∧ iter 124 36363495329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4040388370 ↔ P 36363495329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4040388370 ≠ iter k 36363495329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3425: u = 1187 + 3425*4096 = 14029987, B = 8081272594, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8081272594 = 1 ∧ iter 198 72731453345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8081272594 ↔ P 72731453345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 68, value 152210. -/
theorem cell11_meet : iter 68 8081272594 = iter 68 72731453345 := by
  decide +kernel
/-- Cell 12 at j = 3425: u = 7331 + 3425*8192 = 28064931, B = 16165400338, arrivals 126/199. -/
theorem cell12_arrivals :
    iter 126 16165400338 = 1 ∧ iter 199 145488603041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16165400338 ↔ P 145488603041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16165400338 ≠ iter k 145488603041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3425: u = 3235 + 3425*16384 = 56118435, B = 32324218642, arrivals 127/146. -/
theorem cell13_arrivals :
    iter 127 32324218642 = 1 ∧ iter 146 290917967777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32324218642 ↔ P 290917967777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32324218642 ≠ iter k 290917967777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3425: u = 11427 + 3425*32768 = 112241827, B = 64651292434, arrivals 112/312. -/
theorem cell14_arrivals :
    iter 112 64651292434 = 1 ∧ iter 312 581861631905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64651292434 ↔ P 581861631905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 311, value 2. -/
theorem cell14_meet : iter 311 64651292434 = iter 311 581861631905 := by
  decide +kernel
/-- Cell 16 at j = 3425: u = 27811 + 3425*131072 = 448949411, B = 258594860818, arrivals 203/230. -/
theorem cell16_arrivals :
    iter 203 258594860818 = 1 ∧ iter 230 2327353747361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258594860818 ↔ P 2327353747361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 258594860818 ≠ iter k 2327353747361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3425: u = 224419 + 3425*262144 = 898067619, B = 517286948626, arrivals 204/231. -/
theorem cell17_arrivals :
    iter 204 517286948626 = 1 ∧ iter 231 4655582537633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517286948626 ↔ P 4655582537633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 517286948626 ≠ iter k 4655582537633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3425: u = 93347 + 3425*524288 = 1795779747, B = 1034369134354, arrivals 205/151. -/
theorem cell18_arrivals :
    iter 205 1034369134354 = 1 ∧ iter 151 9309322209185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034369134354 ↔ P 9309322209185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1034369134354 = iter 204 9309322209185 := by
  decide +kernel
/-- Cell 28 at j = 3425: u = 409824419 + 3425*452984832 = 1551882874019, B = 893884535435026, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 893884535435026 = 1 ∧ iter 191 8044960818915233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893884535435026 ↔ P 8044960818915233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 591896360. -/
theorem cell28_meet : iter 76 893884535435026 = iter 76 8044960818915233 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3425: [0, 1, 2, 8, 10, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3945682 ≠ iter k 35511137 ∧
    iter k 7891858 ≠ iter k 71026721 ∧
    iter k 15786514 ≠ iter k 142078625 ∧
    iter k 1010315026 ≠ iter k 9092835233 ∧
    iter k 4040388370 ≠ iter k 36363495329 ∧
    iter k 16165400338 ≠ iter k 145488603041 ∧
    iter k 32324218642 ≠ iter k 290917967777 ∧
    iter k 258594860818 ≠ iter k 2327353747361 ∧
    iter k 517286948626 ≠ iter k 4655582537633 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3425
