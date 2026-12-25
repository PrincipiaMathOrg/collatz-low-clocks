set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2311.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2311, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2311 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2311.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2311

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










/-- Cell 0 at j = 2311: u = 0 + 2311*2 = 4622, B = 2662354, arrivals 142/131. -/
theorem cell0_arrivals :
    iter 142 2662354 = 1 ∧ iter 131 23961185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2662354 ↔ P 23961185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2662354 ≠ iter k 23961185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2311: u = 1 + 2311*4 = 9245, B = 5325202, arrivals 105/86. -/
theorem cell1_arrivals :
    iter 105 5325202 = 1 ∧ iter 86 47926817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5325202 ↔ P 47926817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5325202 ≠ iter k 47926817 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2311: u = 7 + 2311*8 = 18495, B = 10653202, arrivals 163/163. -/
theorem cell2_arrivals :
    iter 163 10653202 = 1 ∧ iter 163 95878817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10653202 ↔ P 95878817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 1349819. -/
theorem cell2_meet : iter 22 10653202 = iter 22 95878817 := by
  decide +kernel
/-- Cell 3 at j = 2311: u = 11 + 2311*16 = 36987, B = 21304594, arrivals 167/118. -/
theorem cell3_arrivals :
    iter 167 21304594 = 1 ∧ iter 118 191741345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21304594 ↔ P 191741345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21304594 ≠ iter k 191741345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2311: u = 19 + 2311*32 = 73971, B = 42607378, arrivals 165/165. -/
theorem cell4_arrivals :
    iter 165 42607378 = 1 ∧ iter 165 383466401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42607378 ↔ P 383466401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 100, value 1955. -/
theorem cell4_meet : iter 100 42607378 = iter 100 383466401 := by
  decide +kernel
/-- Cell 5 at j = 2311: u = 3 + 2311*64 = 147907, B = 85194514, arrivals 136/155. -/
theorem cell5_arrivals :
    iter 136 85194514 = 1 ∧ iter 155 766750625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85194514 ↔ P 766750625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85194514 ≠ iter k 766750625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2311: u = 99 + 2311*128 = 295907, B = 170442514, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 170442514 = 1 ∧ iter 170 1533982625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170442514 ↔ P 1533982625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 10797995. -/
theorem cell6_meet : iter 23 170442514 = iter 23 1533982625 := by
  decide +kernel
/-- Cell 7 at j = 2311: u = 35 + 2311*256 = 591651, B = 340791058, arrivals 92/111. -/
theorem cell7_arrivals :
    iter 92 340791058 = 1 ∧ iter 111 3067119521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340791058 ↔ P 3067119521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 340791058 ≠ iter k 3067119521 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2311: u = 419 + 2311*512 = 1183651, B = 681783058, arrivals 261/131. -/
theorem cell8_arrivals :
    iter 261 681783058 = 1 ∧ iter 131 6136047521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681783058 ↔ P 6136047521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 260, value 2. -/
theorem cell8_meet : iter 260 681783058 = iter 260 6136047521 := by
  decide +kernel
/-- Cell 9 at j = 2311: u = 675 + 2311*1024 = 2367139, B = 1363472146, arrivals 151/67. -/
theorem cell9_arrivals :
    iter 151 1363472146 = 1 ∧ iter 67 12271249313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1363472146 ↔ P 12271249313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1363472146 = iter 150 12271249313 := by
  decide +kernel
/-- Cell 10 at j = 2311: u = 163 + 2311*2048 = 4733091, B = 2726260498, arrivals 160/190. -/
theorem cell10_arrivals :
    iter 160 2726260498 = 1 ∧ iter 190 24536344481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2726260498 ↔ P 24536344481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 189, value 2. -/
theorem cell10_meet : iter 189 2726260498 = iter 189 24536344481 := by
  decide +kernel
/-- Cell 11 at j = 2311: u = 1187 + 2311*4096 = 9467043, B = 5453016850, arrivals 107/107. -/
theorem cell11_arrivals :
    iter 107 5453016850 = 1 ∧ iter 107 49077151649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5453016850 ↔ P 49077151649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 10247510. -/
theorem cell11_meet : iter 36 5453016850 = iter 36 49077151649 := by
  decide +kernel
/-- Cell 12 at j = 2311: u = 7331 + 2311*8192 = 18939043, B = 10908888850, arrivals 143/124. -/
theorem cell12_arrivals :
    iter 143 10908888850 = 1 ∧ iter 124 98179999649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10908888850 ↔ P 98179999649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10908888850 ≠ iter k 98179999649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2311: u = 3235 + 2311*16384 = 37866659, B = 21811195666, arrivals 98/117. -/
theorem cell13_arrivals :
    iter 98 21811195666 = 1 ∧ iter 117 196300760993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21811195666 ↔ P 196300760993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21811195666 ≠ iter k 196300760993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2311: u = 11427 + 2311*32768 = 75738275, B = 43625246482, arrivals 164/210. -/
theorem cell14_arrivals :
    iter 164 43625246482 = 1 ∧ iter 210 392627218337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43625246482 ↔ P 392627218337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 43625246482 = iter 209 392627218337 := by
  decide +kernel
/-- Cell 16 at j = 2311: u = 27811 + 2311*131072 = 302935203, B = 174490677010, arrivals 296/196. -/
theorem cell16_arrivals :
    iter 296 174490677010 = 1 ∧ iter 196 1570416093089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174490677010 ↔ P 1570416093089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 295, value 2. -/
theorem cell16_meet : iter 295 174490677010 = iter 295 1570416093089 := by
  decide +kernel
/-- Cell 17 at j = 2311: u = 224419 + 2311*262144 = 606039203, B = 349078581010, arrivals 159/140. -/
theorem cell17_arrivals :
    iter 159 349078581010 = 1 ∧ iter 140 3141707229089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349078581010 ↔ P 3141707229089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 349078581010 ≠ iter k 3141707229089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2311: u = 93347 + 2311*524288 = 1211722915, B = 697952399122, arrivals 198/168. -/
theorem cell18_arrivals :
    iter 198 697952399122 = 1 ∧ iter 168 6281571592097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697952399122 ↔ P 6281571592097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 697952399122 = iter 197 6281571592097 := by
  decide +kernel
/-- Cell 28 at j = 2311: u = 409824419 + 2311*452984832 = 1047257771171, B = 603220476194578, arrivals 146/276. -/
theorem cell28_arrivals :
    iter 146 603220476194578 = 1 ∧ iter 276 5428984285751201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603220476194578 ↔ P 5428984285751201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 275, value 2. -/
theorem cell28_meet : iter 275 603220476194578 = iter 275 5428984285751201 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2311: [0, 1, 3, 5, 7, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2662354 ≠ iter k 23961185 ∧
    iter k 5325202 ≠ iter k 47926817 ∧
    iter k 21304594 ≠ iter k 191741345 ∧
    iter k 85194514 ≠ iter k 766750625 ∧
    iter k 340791058 ≠ iter k 3067119521 ∧
    iter k 10908888850 ≠ iter k 98179999649 ∧
    iter k 21811195666 ≠ iter k 196300760993 ∧
    iter k 349078581010 ≠ iter k 3141707229089 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2311
