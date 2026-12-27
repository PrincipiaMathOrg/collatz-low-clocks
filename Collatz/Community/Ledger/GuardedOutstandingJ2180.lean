set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2180.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2180, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2180 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2180.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2180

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










/-- Cell 0 at j = 2180: u = 0 + 2180*2 = 4360, B = 2511442, arrivals 115/77. -/
theorem cell0_arrivals :
    iter 115 2511442 = 1 ∧ iter 77 22602977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2511442 ↔ P 22602977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2511442 = iter 114 22602977 := by
  decide +kernel
/-- Cell 1 at j = 2180: u = 1 + 2180*4 = 8721, B = 5023378, arrivals 89/162. -/
theorem cell1_arrivals :
    iter 89 5023378 = 1 ∧ iter 162 45210401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5023378 ↔ P 45210401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5023378 ≠ iter k 45210401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2180: u = 7 + 2180*8 = 17447, B = 10049554, arrivals 163/106. -/
theorem cell2_arrivals :
    iter 163 10049554 = 1 ∧ iter 106 90445985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10049554 ↔ P 90445985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10049554 ≠ iter k 90445985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2180: u = 11 + 2180*16 = 34891, B = 20097298, arrivals 164/107. -/
theorem cell3_arrivals :
    iter 164 20097298 = 1 ∧ iter 107 180875681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20097298 ↔ P 180875681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20097298 ≠ iter k 180875681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2180: u = 19 + 2180*32 = 69779, B = 40192786, arrivals 81/108. -/
theorem cell4_arrivals :
    iter 81 40192786 = 1 ∧ iter 108 361735073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40192786 ↔ P 361735073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40192786 ≠ iter k 361735073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2180: u = 3 + 2180*64 = 139523, B = 80365330, arrivals 128/131. -/
theorem cell5_arrivals :
    iter 128 80365330 = 1 ∧ iter 131 723287969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80365330 ↔ P 723287969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80365330 ≠ iter k 723287969 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2180: u = 99 + 2180*128 = 279139, B = 160784146, arrivals 110/167. -/
theorem cell6_arrivals :
    iter 110 160784146 = 1 ∧ iter 167 1447057313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160784146 ↔ P 1447057313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 160784146 ≠ iter k 1447057313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2180: u = 35 + 2180*256 = 558115, B = 321474322, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 321474322 = 1 ∧ iter 84 2893268897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321474322 ↔ P 2893268897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32183732. -/
theorem cell7_meet : iter 16 321474322 = iter 16 2893268897 := by
  decide +kernel
/-- Cell 8 at j = 2180: u = 419 + 2180*512 = 1116579, B = 643149586, arrivals 169/131. -/
theorem cell8_arrivals :
    iter 169 643149586 = 1 ∧ iter 131 5788346273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643149586 ↔ P 5788346273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 168, value 2. -/
theorem cell8_meet : iter 168 643149586 = iter 168 5788346273 := by
  decide +kernel
/-- Cell 9 at j = 2180: u = 675 + 2180*1024 = 2232995, B = 1286205202, arrivals 135/170. -/
theorem cell9_arrivals :
    iter 135 1286205202 = 1 ∧ iter 170 11575846817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1286205202 ↔ P 11575846817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1286205202 ≠ iter k 11575846817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2180: u = 163 + 2180*2048 = 4464803, B = 2571726610, arrivals 87/198. -/
theorem cell10_arrivals :
    iter 87 2571726610 = 1 ∧ iter 198 23145539489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2571726610 ↔ P 23145539489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2571726610 ≠ iter k 23145539489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2180: u = 1187 + 2180*4096 = 8930467, B = 5143949074, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 5143949074 = 1 ∧ iter 172 46295541665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5143949074 ↔ P 46295541665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 412445783. -/
theorem cell11_meet : iter 29 5143949074 = iter 29 46295541665 := by
  decide +kernel
/-- Cell 12 at j = 2180: u = 7331 + 2180*8192 = 17865891, B = 10290753298, arrivals 173/276. -/
theorem cell12_arrivals :
    iter 173 10290753298 = 1 ∧ iter 276 92616779681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10290753298 ↔ P 92616779681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10290753298 ≠ iter k 92616779681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2180: u = 3235 + 2180*16384 = 35720355, B = 20574924562, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 20574924562 = 1 ∧ iter 174 185174321057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20574924562 ↔ P 185174321057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 109, value 49772. -/
theorem cell13_meet : iter 109 20574924562 = iter 109 185174321057 := by
  decide +kernel
/-- Cell 14 at j = 2180: u = 11427 + 2180*32768 = 71445667, B = 41152704274, arrivals 175/121. -/
theorem cell14_arrivals :
    iter 175 41152704274 = 1 ∧ iter 121 370374338465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41152704274 ↔ P 370374338465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 41152704274 = iter 174 370374338465 := by
  decide +kernel
/-- Cell 16 at j = 2180: u = 27811 + 2180*131072 = 285764771, B = 164600508178, arrivals 120/120. -/
theorem cell16_arrivals :
    iter 120 164600508178 = 1 ∧ iter 120 1481404573601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164600508178 ↔ P 1481404573601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 618646634. -/
theorem cell16_meet : iter 35 164600508178 = iter 35 1481404573601 := by
  decide +kernel
/-- Cell 17 at j = 2180: u = 224419 + 2180*262144 = 571698339, B = 329298243346, arrivals 140/140. -/
theorem cell17_arrivals :
    iter 140 329298243346 = 1 ∧ iter 140 2963684190113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329298243346 ↔ P 2963684190113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 94, value 16373. -/
theorem cell17_meet : iter 94 329298243346 = iter 94 2963684190113 := by
  decide +kernel
/-- Cell 18 at j = 2180: u = 93347 + 2180*524288 = 1143041187, B = 658391723794, arrivals 198/198. -/
theorem cell18_arrivals :
    iter 198 658391723794 = 1 ∧ iter 198 5925525514145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658391723794 ↔ P 5925525514145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 20644517. -/
theorem cell18_meet : iter 53 658391723794 = iter 53 5925525514145 := by
  decide +kernel
/-- Cell 28 at j = 2180: u = 409824419 + 2180*452984832 = 987916758179, B = 569040052711186, arrivals 241/287. -/
theorem cell28_arrivals :
    iter 241 569040052711186 = 1 ∧ iter 287 5121360474400673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569040052711186 ↔ P 5121360474400673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 569040052711186 = iter 286 5121360474400673 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2180: [1, 2, 3, 4, 5, 6, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5023378 ≠ iter k 45210401 ∧
    iter k 10049554 ≠ iter k 90445985 ∧
    iter k 20097298 ≠ iter k 180875681 ∧
    iter k 40192786 ≠ iter k 361735073 ∧
    iter k 80365330 ≠ iter k 723287969 ∧
    iter k 160784146 ≠ iter k 1447057313 ∧
    iter k 1286205202 ≠ iter k 11575846817 ∧
    iter k 2571726610 ≠ iter k 23145539489 ∧
    iter k 10290753298 ≠ iter k 92616779681 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2180
