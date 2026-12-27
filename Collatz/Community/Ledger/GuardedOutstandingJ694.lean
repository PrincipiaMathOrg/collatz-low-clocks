set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 694.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 694, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 694 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 694.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ694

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










/-- Cell 0 at j = 694: u = 0 + 694*2 = 1388, B = 799570, arrivals 145/96. -/
theorem cell0_arrivals :
    iter 145 799570 = 1 ∧ iter 96 7196129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799570 ↔ P 7196129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 799570 ≠ iter k 7196129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 694: u = 1 + 694*4 = 2777, B = 1599634, arrivals 135/149. -/
theorem cell1_arrivals :
    iter 135 1599634 = 1 ∧ iter 149 14396705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1599634 ↔ P 14396705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 1599634 = iter 148 14396705 := by
  decide +kernel
/-- Cell 2 at j = 694: u = 7 + 694*8 = 5559, B = 3202066, arrivals 66/182. -/
theorem cell2_arrivals :
    iter 66 3202066 = 1 ∧ iter 182 28818593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3202066 ↔ P 28818593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 181, value 2. -/
theorem cell2_meet : iter 181 3202066 = iter 181 28818593 := by
  decide +kernel
/-- Cell 3 at j = 694: u = 11 + 694*16 = 11115, B = 6402322, arrivals 102/137. -/
theorem cell3_arrivals :
    iter 102 6402322 = 1 ∧ iter 137 57620897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6402322 ↔ P 57620897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6402322 ≠ iter k 57620897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 694: u = 19 + 694*32 = 22227, B = 12802834, arrivals 130/130. -/
theorem cell4_arrivals :
    iter 130 12802834 = 1 ∧ iter 130 115225505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12802834 ↔ P 115225505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 96239. -/
theorem cell4_meet : iter 34 12802834 = iter 34 115225505 := by
  decide +kernel
/-- Cell 5 at j = 694: u = 3 + 694*64 = 44419, B = 25585426, arrivals 150/280. -/
theorem cell5_arrivals :
    iter 150 25585426 = 1 ∧ iter 280 230268833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25585426 ↔ P 230268833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 279, value 2. -/
theorem cell5_meet : iter 279 25585426 = iter 279 230268833 := by
  decide +kernel
/-- Cell 6 at j = 694: u = 99 + 694*128 = 88931, B = 51224338, arrivals 140/170. -/
theorem cell6_arrivals :
    iter 140 51224338 = 1 ∧ iter 170 461019041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51224338 ↔ P 461019041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 51224338 = iter 169 461019041 := by
  decide +kernel
/-- Cell 7 at j = 694: u = 35 + 694*256 = 177699, B = 102354706, arrivals 122/171. -/
theorem cell7_arrivals :
    iter 122 102354706 = 1 ∧ iter 171 921192353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102354706 ↔ P 921192353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 102354706 ≠ iter k 921192353 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 694: u = 419 + 694*512 = 355747, B = 204910354, arrivals 291/134. -/
theorem cell8_arrivals :
    iter 291 204910354 = 1 ∧ iter 134 1844193185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204910354 ↔ P 1844193185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 204910354 ≠ iter k 1844193185 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 694: u = 675 + 694*1024 = 711331, B = 409726738, arrivals 89/124. -/
theorem cell9_arrivals :
    iter 89 409726738 = 1 ∧ iter 124 3687540641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409726738 ↔ P 3687540641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 409726738 ≠ iter k 3687540641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 694: u = 163 + 694*2048 = 1421475, B = 818769682, arrivals 174/90. -/
theorem cell10_arrivals :
    iter 174 818769682 = 1 ∧ iter 90 7368927137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818769682 ↔ P 7368927137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 818769682 = iter 173 7368927137 := by
  decide +kernel
/-- Cell 11 at j = 694: u = 1187 + 694*4096 = 2843811, B = 1638035218, arrivals 175/175. -/
theorem cell11_arrivals :
    iter 175 1638035218 = 1 ∧ iter 175 14742316961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1638035218 ↔ P 14742316961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 5285. -/
theorem cell11_meet : iter 107 1638035218 = iter 107 14742316961 := by
  decide +kernel
/-- Cell 12 at j = 694: u = 7331 + 694*8192 = 5692579, B = 3278925586, arrivals 92/92. -/
theorem cell12_arrivals :
    iter 92 3278925586 = 1 ∧ iter 92 29510330273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3278925586 ↔ P 29510330273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 822512. -/
theorem cell12_meet : iter 50 3278925586 = iter 50 29510330273 := by
  decide +kernel
/-- Cell 13 at j = 694: u = 3235 + 694*16384 = 11373731, B = 6551269138, arrivals 128/112. -/
theorem cell13_arrivals :
    iter 128 6551269138 = 1 ∧ iter 112 58961422241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6551269138 ↔ P 58961422241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 127, value 2. -/
theorem cell13_meet : iter 127 6551269138 = iter 127 58961422241 := by
  decide +kernel
/-- Cell 14 at j = 694: u = 11427 + 694*32768 = 22752419, B = 13105393426, arrivals 251/251. -/
theorem cell14_arrivals :
    iter 251 13105393426 = 1 ∧ iter 251 117948540833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13105393426 ↔ P 117948540833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 2108729. -/
theorem cell14_meet : iter 76 13105393426 = iter 76 117948540833 := by
  decide +kernel
/-- Cell 16 at j = 694: u = 27811 + 694*131072 = 90991779, B = 52411264786, arrivals 80/80. -/
theorem cell16_arrivals :
    iter 80 52411264786 = 1 ∧ iter 80 471701383073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52411264786 ↔ P 471701383073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 58366325. -/
theorem cell16_meet : iter 32 52411264786 = iter 32 471701383073 := by
  decide +kernel
/-- Cell 17 at j = 694: u = 224419 + 694*262144 = 182152355, B = 104919756562, arrivals 151/132. -/
theorem cell17_arrivals :
    iter 151 104919756562 = 1 ∧ iter 132 944277809057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104919756562 ↔ P 944277809057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 104919756562 ≠ iter k 944277809057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 694: u = 93347 + 694*524288 = 363949219, B = 209634750226, arrivals 182/182. -/
theorem cell18_arrivals :
    iter 182 209634750226 = 1 ∧ iter 182 1886712752033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209634750226 ↔ P 1886712752033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 277625. -/
theorem cell18_meet : iter 75 209634750226 = iter 75 1886712752033 := by
  decide +kernel
/-- Cell 28 at j = 694: u = 409824419 + 694*452984832 = 314781297827, B = 181314027548434, arrivals 203/225. -/
theorem cell28_arrivals :
    iter 203 181314027548434 = 1 ∧ iter 225 1631826247935905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181314027548434 ↔ P 1631826247935905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 2. -/
theorem cell28_meet : iter 224 181314027548434 = iter 224 1631826247935905 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 694: [0, 3, 7, 8, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 799570 ≠ iter k 7196129 ∧
    iter k 6402322 ≠ iter k 57620897 ∧
    iter k 102354706 ≠ iter k 921192353 ∧
    iter k 204910354 ≠ iter k 1844193185 ∧
    iter k 409726738 ≠ iter k 3687540641 ∧
    iter k 104919756562 ≠ iter k 944277809057 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ694
