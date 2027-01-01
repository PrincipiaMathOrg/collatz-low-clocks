set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3456.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3456, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3456 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3456.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3456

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










/-- Cell 0 at j = 3456: u = 0 + 3456*2 = 6912, B = 3981394, arrivals 103/179. -/
theorem cell0_arrivals :
    iter 103 3981394 = 1 ∧ iter 179 35832545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3981394 ↔ P 35832545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 178, value 2. -/
theorem cell0_meet : iter 178 3981394 = iter 178 35832545 := by
  decide +kernel
/-- Cell 1 at j = 3456: u = 1 + 3456*4 = 13825, B = 7963282, arrivals 123/104. -/
theorem cell1_arrivals :
    iter 123 7963282 = 1 ∧ iter 104 71669537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7963282 ↔ P 71669537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7963282 ≠ iter k 71669537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3456: u = 7 + 3456*8 = 27655, B = 15929362, arrivals 86/67. -/
theorem cell2_arrivals :
    iter 86 15929362 = 1 ∧ iter 67 143364257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15929362 ↔ P 143364257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15929362 ≠ iter k 143364257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3456: u = 11 + 3456*16 = 55307, B = 31856914, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 31856914 = 1 ∧ iter 144 286712225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31856914 ↔ P 286712225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 3232802. -/
theorem cell3_meet : iter 35 31856914 = iter 35 286712225 := by
  decide +kernel
/-- Cell 4 at j = 3456: u = 19 + 3456*32 = 110611, B = 63712018, arrivals 115/118. -/
theorem cell4_arrivals :
    iter 115 63712018 = 1 ∧ iter 118 573408161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63712018 ↔ P 573408161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63712018 ≠ iter k 573408161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3456: u = 3 + 3456*64 = 221187, B = 127403794, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 127403794 = 1 ∧ iter 116 1146634145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127403794 ↔ P 1146634145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 460730. -/
theorem cell5_meet : iter 62 127403794 = iter 62 1146634145 := by
  decide +kernel
/-- Cell 6 at j = 3456: u = 99 + 3456*128 = 442467, B = 254861074, arrivals 147/155. -/
theorem cell6_arrivals :
    iter 147 254861074 = 1 ∧ iter 155 2293749665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254861074 ↔ P 2293749665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 254861074 = iter 154 2293749665 := by
  decide +kernel
/-- Cell 7 at j = 3456: u = 35 + 3456*256 = 884771, B = 509628178, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 509628178 = 1 ∧ iter 110 4586653601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509628178 ↔ P 4586653601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51020363. -/
theorem cell7_meet : iter 16 509628178 = iter 16 4586653601 := by
  decide +kernel
/-- Cell 8 at j = 3456: u = 419 + 3456*512 = 1769891, B = 1019457298, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1019457298 = 1 ∧ iter 111 9175115681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019457298 ↔ P 9175115681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 76545632. -/
theorem cell8_meet : iter 18 1019457298 = iter 18 9175115681 := by
  decide +kernel
/-- Cell 9 at j = 3456: u = 675 + 3456*1024 = 3539619, B = 2038820626, arrivals 112/120. -/
theorem cell9_arrivals :
    iter 112 2038820626 = 1 ∧ iter 120 18349385633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2038820626 ↔ P 18349385633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 119, value 2. -/
theorem cell9_meet : iter 119 2038820626 = iter 119 18349385633 := by
  decide +kernel
/-- Cell 10 at j = 3456: u = 163 + 3456*2048 = 7078051, B = 4076957458, arrivals 151/262. -/
theorem cell10_arrivals :
    iter 151 4076957458 = 1 ∧ iter 262 36692617121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4076957458 ↔ P 36692617121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4076957458 ≠ iter k 36692617121 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3456: u = 1187 + 3456*4096 = 14156963, B = 8154410770, arrivals 152/198. -/
theorem cell11_arrivals :
    iter 152 8154410770 = 1 ∧ iter 198 73389696929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8154410770 ↔ P 73389696929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 8154410770 = iter 197 73389696929 := by
  decide +kernel
/-- Cell 12 at j = 3456: u = 7331 + 3456*8192 = 28318883, B = 16311676690, arrivals 77/302. -/
theorem cell12_arrivals :
    iter 77 16311676690 = 1 ∧ iter 302 146805090209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16311676690 ↔ P 146805090209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16311676690 ≠ iter k 146805090209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3456: u = 3235 + 3456*16384 = 56626339, B = 32616771346, arrivals 192/127. -/
theorem cell13_arrivals :
    iter 192 32616771346 = 1 ∧ iter 127 293550942113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32616771346 ↔ P 293550942113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32616771346 ≠ iter k 293550942113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3456: u = 11427 + 3456*32768 = 113257635, B = 65236397842, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 65236397842 = 1 ∧ iter 128 587127580577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65236397842 ↔ P 587127580577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 94, value 9731. -/
theorem cell14_meet : iter 94 65236397842 = iter 94 587127580577 := by
  decide +kernel
/-- Cell 16 at j = 3456: u = 27811 + 3456*131072 = 453012643, B = 260935282450, arrivals 249/249. -/
theorem cell16_arrivals :
    iter 249 260935282450 = 1 ∧ iter 249 2348417542049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260935282450 ↔ P 2348417542049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 120, value 2022158. -/
theorem cell16_meet : iter 120 260935282450 = iter 120 2348417542049 := by
  decide +kernel
/-- Cell 17 at j = 3456: u = 224419 + 3456*262144 = 906194083, B = 521967791890, arrivals 185/180. -/
theorem cell17_arrivals :
    iter 185 521967791890 = 1 ∧ iter 180 4697710127009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521967791890 ↔ P 4697710127009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 521967791890 ≠ iter k 4697710127009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3456: u = 93347 + 3456*524288 = 1812032675, B = 1043730820882, arrivals 186/132. -/
theorem cell18_arrivals :
    iter 186 1043730820882 = 1 ∧ iter 132 9393577387937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043730820882 ↔ P 9393577387937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 1043730820882 = iter 185 9393577387937 := by
  decide +kernel
/-- Cell 28 at j = 3456: u = 409824419 + 3456*452984832 = 1565925403811, B = 901973032595218, arrivals 313/313. -/
theorem cell28_arrivals :
    iter 313 901973032595218 = 1 ∧ iter 313 8117757293356961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901973032595218 ↔ P 8117757293356961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 190905160817. -/
theorem cell28_meet : iter 55 901973032595218 = iter 55 8117757293356961 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3456: [1, 2, 4, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7963282 ≠ iter k 71669537 ∧
    iter k 15929362 ≠ iter k 143364257 ∧
    iter k 63712018 ≠ iter k 573408161 ∧
    iter k 4076957458 ≠ iter k 36692617121 ∧
    iter k 16311676690 ≠ iter k 146805090209 ∧
    iter k 32616771346 ≠ iter k 293550942113 ∧
    iter k 521967791890 ≠ iter k 4697710127009 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3456
