set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1136.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1136, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1136 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1136.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1136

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










/-- Cell 0 at j = 1136: u = 0 + 1136*2 = 2272, B = 1308754, arrivals 122/130. -/
theorem cell0_arrivals :
    iter 122 1308754 = 1 ∧ iter 130 11778785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1308754 ↔ P 11778785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1308754 = iter 129 11778785 := by
  decide +kernel
/-- Cell 1 at j = 1136: u = 1 + 1136*4 = 4545, B = 2618002, arrivals 123/131. -/
theorem cell1_arrivals :
    iter 123 2618002 = 1 ∧ iter 131 23562017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2618002 ↔ P 23562017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 2618002 = iter 130 23562017 := by
  decide +kernel
/-- Cell 2 at j = 1136: u = 7 + 1136*8 = 9095, B = 5238802, arrivals 59/70. -/
theorem cell2_arrivals :
    iter 59 5238802 = 1 ∧ iter 70 47149217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5238802 ↔ P 47149217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5238802 ≠ iter k 47149217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1136: u = 11 + 1136*16 = 18187, B = 10475794, arrivals 60/87. -/
theorem cell3_arrivals :
    iter 60 10475794 = 1 ∧ iter 87 94282145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10475794 ↔ P 94282145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10475794 ≠ iter k 94282145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1136: u = 19 + 1136*32 = 36371, B = 20949778, arrivals 61/107. -/
theorem cell4_arrivals :
    iter 61 20949778 = 1 ∧ iter 107 188548001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20949778 ↔ P 188548001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 20949778 = iter 106 188548001 := by
  decide +kernel
/-- Cell 5 at j = 1136: u = 3 + 1136*64 = 72707, B = 41879314, arrivals 73/73. -/
theorem cell5_arrivals :
    iter 73 41879314 = 1 ∧ iter 73 376913825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41879314 ↔ P 376913825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 11939258. -/
theorem cell5_meet : iter 24 41879314 = iter 24 376913825 := by
  decide +kernel
/-- Cell 6 at j = 1136: u = 99 + 1136*128 = 145507, B = 83812114, arrivals 212/90. -/
theorem cell6_arrivals :
    iter 212 83812114 = 1 ∧ iter 90 754309025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83812114 ↔ P 754309025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 83812114 = iter 211 754309025 := by
  decide +kernel
/-- Cell 7 at j = 1136: u = 35 + 1136*256 = 290851, B = 167530258, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 167530258 = 1 ∧ iter 137 1507772321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167530258 ↔ P 1507772321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16771943. -/
theorem cell7_meet : iter 16 167530258 = iter 16 1507772321 := by
  decide +kernel
/-- Cell 8 at j = 1136: u = 419 + 1136*512 = 582051, B = 335261458, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 335261458 = 1 ∧ iter 168 3017353121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335261458 ↔ P 3017353121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 25173002. -/
theorem cell8_meet : iter 18 335261458 = iter 18 3017353121 := by
  decide +kernel
/-- Cell 9 at j = 1136: u = 675 + 1136*1024 = 1163939, B = 670428946, arrivals 93/93. -/
theorem cell9_arrivals :
    iter 93 670428946 = 1 ∧ iter 93 6033860513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670428946 ↔ P 6033860513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 3981890. -/
theorem cell9_meet : iter 28 670428946 = iter 28 6033860513 := by
  decide +kernel
/-- Cell 10 at j = 1136: u = 163 + 1136*2048 = 2326691, B = 1340174098, arrivals 113/143. -/
theorem cell10_arrivals :
    iter 113 1340174098 = 1 ∧ iter 143 12061566881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1340174098 ↔ P 12061566881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 1340174098 = iter 142 12061566881 := by
  decide +kernel
/-- Cell 11 at j = 1136: u = 1187 + 1136*4096 = 4654243, B = 2680844050, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 2680844050 = 1 ∧ iter 125 24127596449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2680844050 ↔ P 24127596449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 68, value 16832. -/
theorem cell11_meet : iter 68 2680844050 = iter 68 24127596449 := by
  decide +kernel
/-- Cell 12 at j = 1136: u = 7331 + 1136*8192 = 9313443, B = 5364543250, arrivals 80/218. -/
theorem cell12_arrivals :
    iter 80 5364543250 = 1 ∧ iter 218 48280889249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5364543250 ↔ P 48280889249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 5364543250 = iter 217 48280889249 := by
  decide +kernel
/-- Cell 13 at j = 1136: u = 3235 + 1136*16384 = 18615459, B = 10722504466, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 10722504466 = 1 ∧ iter 154 96502540193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10722504466 ↔ P 96502540193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 76, value 2369. -/
theorem cell13_meet : iter 76 10722504466 = iter 76 96502540193 := by
  decide +kernel
/-- Cell 14 at j = 1136: u = 11427 + 1136*32768 = 37235875, B = 21447864082, arrivals 117/144. -/
theorem cell14_arrivals :
    iter 117 21447864082 = 1 ∧ iter 144 193030776737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21447864082 ↔ P 193030776737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21447864082 ≠ iter k 193030776737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1136: u = 27811 + 1136*131072 = 148925603, B = 85781147410, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 85781147410 = 1 ∧ iter 214 772030326689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85781147410 ↔ P 772030326689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 79, value 575111. -/
theorem cell16_meet : iter 79 85781147410 = iter 79 772030326689 := by
  decide +kernel
/-- Cell 17 at j = 1136: u = 224419 + 1136*262144 = 298020003, B = 171659521810, arrivals 150/120. -/
theorem cell17_arrivals :
    iter 150 171659521810 = 1 ∧ iter 120 1544935696289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171659521810 ↔ P 1544935696289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 2. -/
theorem cell17_meet : iter 149 171659521810 = iter 149 1544935696289 := by
  decide +kernel
/-- Cell 18 at j = 1136: u = 93347 + 1136*524288 = 595684515, B = 343114280722, arrivals 159/148. -/
theorem cell18_arrivals :
    iter 159 343114280722 = 1 ∧ iter 148 3088028526497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343114280722 ↔ P 3088028526497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 343114280722 ≠ iter k 3088028526497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1136: u = 409824419 + 1136*452984832 = 515000593571, B = 296640341896978, arrivals 229/275. -/
theorem cell28_arrivals :
    iter 229 296640341896978 = 1 ∧ iter 275 2669763077072801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296640341896978 ↔ P 2669763077072801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 296640341896978 = iter 274 2669763077072801 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1136: [2, 3, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5238802 ≠ iter k 47149217 ∧
    iter k 10475794 ≠ iter k 94282145 ∧
    iter k 21447864082 ≠ iter k 193030776737 ∧
    iter k 343114280722 ≠ iter k 3088028526497 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1136
