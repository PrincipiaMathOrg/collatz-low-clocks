set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 763.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 763, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 763 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 763.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ763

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










/-- Cell 0 at j = 763: u = 0 + 763*2 = 1526, B = 879058, arrivals 50/96. -/
theorem cell0_arrivals :
    iter 50 879058 = 1 ∧ iter 96 7911521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879058 ↔ P 7911521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 879058 = iter 95 7911521 := by
  decide +kernel
/-- Cell 1 at j = 763: u = 1 + 763*4 = 3053, B = 1758610, arrivals 48/67. -/
theorem cell1_arrivals :
    iter 48 1758610 = 1 ∧ iter 67 15827489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1758610 ↔ P 15827489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1758610 ≠ iter k 15827489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 763: u = 7 + 763*8 = 6111, B = 3520018, arrivals 190/133. -/
theorem cell2_arrivals :
    iter 190 3520018 = 1 ∧ iter 133 31680161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3520018 ↔ P 31680161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3520018 ≠ iter k 31680161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 763: u = 11 + 763*16 = 12219, B = 7038226, arrivals 118/99. -/
theorem cell3_arrivals :
    iter 118 7038226 = 1 ∧ iter 99 63344033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7038226 ↔ P 63344033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7038226 ≠ iter k 63344033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 763: u = 19 + 763*32 = 24435, B = 14074642, arrivals 89/73. -/
theorem cell4_arrivals :
    iter 89 14074642 = 1 ∧ iter 73 126671777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14074642 ↔ P 126671777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 88, value 2. -/
theorem cell4_meet : iter 88 14074642 = iter 88 126671777 := by
  decide +kernel
/-- Cell 5 at j = 763: u = 3 + 763*64 = 48835, B = 28129042, arrivals 90/277. -/
theorem cell5_arrivals :
    iter 90 28129042 = 1 ∧ iter 277 253161377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28129042 ↔ P 253161377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28129042 ≠ iter k 253161377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 763: u = 99 + 763*128 = 97763, B = 56311570, arrivals 213/118. -/
theorem cell6_arrivals :
    iter 213 56311570 = 1 ∧ iter 118 506804129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56311570 ↔ P 506804129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 56311570 ≠ iter k 506804129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 763: u = 35 + 763*256 = 195363, B = 112529170, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 112529170 = 1 ∧ iter 130 1012762529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112529170 ↔ P 1012762529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 85548332. -/
theorem cell7_meet : iter 21 112529170 = iter 21 1012762529 := by
  decide +kernel
/-- Cell 8 at j = 763: u = 419 + 763*512 = 391075, B = 225259282, arrivals 77/131. -/
theorem cell8_arrivals :
    iter 77 225259282 = 1 ∧ iter 131 2027333537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225259282 ↔ P 2027333537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 225259282 = iter 130 2027333537 := by
  decide +kernel
/-- Cell 9 at j = 763: u = 675 + 763*1024 = 781987, B = 450424594, arrivals 78/216. -/
theorem cell9_arrivals :
    iter 78 450424594 = 1 ∧ iter 216 4053821345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450424594 ↔ P 4053821345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 215, value 2. -/
theorem cell9_meet : iter 215 450424594 = iter 215 4053821345 := by
  decide +kernel
/-- Cell 10 at j = 763: u = 163 + 763*2048 = 1562787, B = 900165394, arrivals 125/152. -/
theorem cell10_arrivals :
    iter 125 900165394 = 1 ∧ iter 152 8101488545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900165394 ↔ P 8101488545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 900165394 ≠ iter k 8101488545 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 763: u = 1187 + 763*4096 = 3126435, B = 1800826642, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 1800826642 = 1 ∧ iter 164 16207439777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1800826642 ↔ P 16207439777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 5145527. -/
theorem cell11_meet : iter 56 1800826642 = iter 56 16207439777 := by
  decide +kernel
/-- Cell 12 at j = 763: u = 7331 + 763*8192 = 6257827, B = 3604508434, arrivals 143/173. -/
theorem cell12_arrivals :
    iter 143 3604508434 = 1 ∧ iter 173 32440575905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3604508434 ↔ P 32440575905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 3604508434 = iter 172 32440575905 := by
  decide +kernel
/-- Cell 13 at j = 763: u = 3235 + 763*16384 = 12504227, B = 7202434834, arrivals 247/155. -/
theorem cell13_arrivals :
    iter 247 7202434834 = 1 ∧ iter 155 64821913505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7202434834 ↔ P 64821913505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 246, value 2. -/
theorem cell13_meet : iter 246 7202434834 = iter 246 64821913505 := by
  decide +kernel
/-- Cell 14 at j = 763: u = 11427 + 763*32768 = 25013411, B = 14407724818, arrivals 129/213. -/
theorem cell14_arrivals :
    iter 129 14407724818 = 1 ∧ iter 213 129669523361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14407724818 ↔ P 129669523361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 14407724818 = iter 212 129669523361 := by
  decide +kernel
/-- Cell 16 at j = 763: u = 27811 + 763*131072 = 100035747, B = 57620590354, arrivals 212/212. -/
theorem cell16_arrivals :
    iter 212 57620590354 = 1 ∧ iter 212 518585313185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57620590354 ↔ P 518585313185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 114075632. -/
theorem cell16_meet : iter 28 57620590354 = iter 28 518585313185 := by
  decide +kernel
/-- Cell 17 at j = 763: u = 224419 + 763*262144 = 200240291, B = 115338407698, arrivals 200/224. -/
theorem cell17_arrivals :
    iter 200 115338407698 = 1 ∧ iter 224 1038045669281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115338407698 ↔ P 1038045669281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 115338407698 = iter 223 1038045669281 := by
  decide +kernel
/-- Cell 18 at j = 763: u = 93347 + 763*524288 = 400125091, B = 230472052498, arrivals 225/133. -/
theorem cell18_arrivals :
    iter 225 230472052498 = 1 ∧ iter 133 2074248472481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230472052498 ↔ P 2074248472481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 230472052498 = iter 224 2074248472481 := by
  decide +kernel
/-- Cell 28 at j = 763: u = 409824419 + 763*452984832 = 346037251235, B = 199317456711442, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 199317456711442 = 1 ∧ iter 241 1793857110402977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199317456711442 ↔ P 1793857110402977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 108, value 321437153. -/
theorem cell28_meet : iter 108 199317456711442 = iter 108 1793857110402977 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 763: [1, 2, 3, 5, 6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1758610 ≠ iter k 15827489 ∧
    iter k 3520018 ≠ iter k 31680161 ∧
    iter k 7038226 ≠ iter k 63344033 ∧
    iter k 28129042 ≠ iter k 253161377 ∧
    iter k 56311570 ≠ iter k 506804129 ∧
    iter k 900165394 ≠ iter k 8101488545 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ763
