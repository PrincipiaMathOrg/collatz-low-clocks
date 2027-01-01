set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 933.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 933, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 933 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 933.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ933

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










/-- Cell 0 at j = 933: u = 0 + 933*2 = 1866, B = 1074898, arrivals 128/128. -/
theorem cell0_arrivals :
    iter 128 1074898 = 1 ∧ iter 128 9674081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074898 ↔ P 9674081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 8201. -/
theorem cell0_meet : iter 53 1074898 = iter 53 9674081 := by
  decide +kernel
/-- Cell 1 at j = 933: u = 1 + 933*4 = 3733, B = 2150290, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 2150290 = 1 ∧ iter 118 19352609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2150290 ↔ P 19352609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 71, value 3692. -/
theorem cell1_meet : iter 71 2150290 = iter 71 19352609 := by
  decide +kernel
/-- Cell 2 at j = 933: u = 7 + 933*8 = 7471, B = 4303378, arrivals 119/103. -/
theorem cell2_arrivals :
    iter 119 4303378 = 1 ∧ iter 103 38730401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4303378 ↔ P 38730401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 4303378 = iter 118 38730401 := by
  decide +kernel
/-- Cell 3 at j = 933: u = 11 + 933*16 = 14939, B = 8604946, arrivals 120/158. -/
theorem cell3_arrivals :
    iter 120 8604946 = 1 ∧ iter 158 77444513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8604946 ↔ P 77444513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 8604946 = iter 157 77444513 := by
  decide +kernel
/-- Cell 4 at j = 933: u = 19 + 933*32 = 29875, B = 17208082, arrivals 132/105. -/
theorem cell4_arrivals :
    iter 132 17208082 = 1 ∧ iter 105 154872737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17208082 ↔ P 154872737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17208082 ≠ iter k 154872737 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 933: u = 3 + 933*64 = 59715, B = 34395922, arrivals 141/160. -/
theorem cell5_arrivals :
    iter 141 34395922 = 1 ∧ iter 160 309563297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34395922 ↔ P 309563297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34395922 ≠ iter k 309563297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 933: u = 99 + 933*128 = 119523, B = 68845330, arrivals 123/226. -/
theorem cell6_arrivals :
    iter 123 68845330 = 1 ∧ iter 226 619607969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68845330 ↔ P 619607969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 68845330 ≠ iter k 619607969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 933: u = 35 + 933*256 = 238883, B = 137596690, arrivals 154/135. -/
theorem cell7_arrivals :
    iter 154 137596690 = 1 ∧ iter 135 1238370209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137596690 ↔ P 1238370209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 137596690 ≠ iter k 1238370209 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 933: u = 419 + 933*512 = 478115, B = 275394322, arrivals 98/201. -/
theorem cell8_arrivals :
    iter 98 275394322 = 1 ∧ iter 201 2478548897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275394322 ↔ P 2478548897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 275394322 ≠ iter k 2478548897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 933: u = 675 + 933*1024 = 956067, B = 550694674, arrivals 88/164. -/
theorem cell9_arrivals :
    iter 88 550694674 = 1 ∧ iter 164 4956252065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550694674 ↔ P 4956252065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 550694674 = iter 163 4956252065 := by
  decide +kernel
/-- Cell 10 at j = 933: u = 163 + 933*2048 = 1910947, B = 1100705554, arrivals 173/108. -/
theorem cell10_arrivals :
    iter 173 1100705554 = 1 ∧ iter 108 9906349985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100705554 ↔ P 9906349985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1100705554 ≠ iter k 9906349985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 933: u = 1187 + 933*4096 = 3822755, B = 2201906962, arrivals 128/101. -/
theorem cell11_arrivals :
    iter 128 2201906962 = 1 ∧ iter 101 19817162657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2201906962 ↔ P 19817162657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2201906962 ≠ iter k 19817162657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 933: u = 7331 + 933*8192 = 7650467, B = 4406669074, arrivals 67/289. -/
theorem cell12_arrivals :
    iter 67 4406669074 = 1 ∧ iter 289 39660021665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4406669074 ↔ P 39660021665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 288, value 2. -/
theorem cell12_meet : iter 288 4406669074 = iter 288 39660021665 := by
  decide +kernel
/-- Cell 13 at j = 933: u = 3235 + 933*16384 = 15289507, B = 8806756114, arrivals 79/179. -/
theorem cell13_arrivals :
    iter 79 8806756114 = 1 ∧ iter 179 79260805025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8806756114 ↔ P 79260805025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 8806756114 = iter 178 79260805025 := by
  decide +kernel
/-- Cell 14 at j = 933: u = 11427 + 933*32768 = 30583971, B = 17616367378, arrivals 131/104. -/
theorem cell14_arrivals :
    iter 131 17616367378 = 1 ∧ iter 104 158547306401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17616367378 ↔ P 158547306401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17616367378 ≠ iter k 158547306401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 933: u = 27811 + 933*131072 = 122317987, B = 70455160594, arrivals 82/171. -/
theorem cell16_arrivals :
    iter 82 70455160594 = 1 ∧ iter 171 634096445345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70455160594 ↔ P 634096445345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 70455160594 ≠ iter k 634096445345 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 933: u = 224419 + 933*262144 = 244804771, B = 141007548178, arrivals 107/134. -/
theorem cell17_arrivals :
    iter 107 141007548178 = 1 ∧ iter 134 1269067933601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141007548178 ↔ P 1269067933601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 141007548178 ≠ iter k 1269067933601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 933: u = 93347 + 933*524288 = 489254051, B = 281810333458, arrivals 192/211. -/
theorem cell18_arrivals :
    iter 192 281810333458 = 1 ∧ iter 211 2536293001121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281810333458 ↔ P 2536293001121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 281810333458 ≠ iter k 2536293001121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 933: u = 409824419 + 933*452984832 = 423044672675, B = 243673731460882, arrivals 159/186. -/
theorem cell28_arrivals :
    iter 159 243673731460882 = 1 ∧ iter 186 2193063583147937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243673731460882 ↔ P 2193063583147937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 243673731460882 ≠ iter k 2193063583147937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 933: [4, 5, 6, 7, 8, 10, 11, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17208082 ≠ iter k 154872737 ∧
    iter k 34395922 ≠ iter k 309563297 ∧
    iter k 68845330 ≠ iter k 619607969 ∧
    iter k 137596690 ≠ iter k 1238370209 ∧
    iter k 275394322 ≠ iter k 2478548897 ∧
    iter k 1100705554 ≠ iter k 9906349985 ∧
    iter k 2201906962 ≠ iter k 19817162657 ∧
    iter k 17616367378 ≠ iter k 158547306401 ∧
    iter k 70455160594 ≠ iter k 634096445345 ∧
    iter k 141007548178 ≠ iter k 1269067933601 ∧
    iter k 281810333458 ≠ iter k 2536293001121 ∧
    iter k 243673731460882 ≠ iter k 2193063583147937 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ933
