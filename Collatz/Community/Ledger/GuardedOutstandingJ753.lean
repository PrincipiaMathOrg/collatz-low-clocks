set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 753.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 753, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 753 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 753.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ753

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










/-- Cell 0 at j = 753: u = 0 + 753*2 = 1506, B = 867538, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 867538 = 1 ∧ iter 123 7807841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867538 ↔ P 7807841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 82442. -/
theorem cell0_meet : iter 24 867538 = iter 24 7807841 := by
  decide +kernel
/-- Cell 1 at j = 753: u = 1 + 753*4 = 3013, B = 1735570, arrivals 67/124. -/
theorem cell1_arrivals :
    iter 67 1735570 = 1 ∧ iter 124 15620129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1735570 ↔ P 15620129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1735570 ≠ iter k 15620129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 753: u = 7 + 753*8 = 6031, B = 3473938, arrivals 144/152. -/
theorem cell2_arrivals :
    iter 144 3473938 = 1 ∧ iter 152 31265441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3473938 ↔ P 31265441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 3473938 = iter 151 31265441 := by
  decide +kernel
/-- Cell 3 at j = 753: u = 11 + 753*16 = 12059, B = 6946066, arrivals 164/183. -/
theorem cell3_arrivals :
    iter 164 6946066 = 1 ∧ iter 183 62514593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6946066 ↔ P 62514593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6946066 ≠ iter k 62514593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 753: u = 19 + 753*32 = 24115, B = 13890322, arrivals 92/135. -/
theorem cell4_arrivals :
    iter 92 13890322 = 1 ∧ iter 135 125012897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13890322 ↔ P 125012897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13890322 ≠ iter k 125012897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 753: u = 3 + 753*64 = 48195, B = 27760402, arrivals 193/74. -/
theorem cell5_arrivals :
    iter 193 27760402 = 1 ∧ iter 74 249843617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27760402 ↔ P 249843617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 27760402 ≠ iter k 249843617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 753: u = 99 + 753*128 = 96483, B = 55574290, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 55574290 = 1 ∧ iter 110 500168609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55574290 ↔ P 500168609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 11. -/
theorem cell6_meet : iter 100 55574290 = iter 100 500168609 := by
  decide +kernel
/-- Cell 7 at j = 753: u = 35 + 753*256 = 192803, B = 111054610, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 111054610 = 1 ∧ iter 95 999491489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111054610 ↔ P 999491489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 16677002. -/
theorem cell7_meet : iter 17 111054610 = iter 17 999491489 := by
  decide +kernel
/-- Cell 8 at j = 753: u = 419 + 753*512 = 385955, B = 222310162, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 222310162 = 1 ∧ iter 131 2000791457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222310162 ↔ P 2000791457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 18778601. -/
theorem cell8_meet : iter 21 222310162 = iter 21 2000791457 := by
  decide +kernel
/-- Cell 9 at j = 753: u = 675 + 753*1024 = 771747, B = 444526354, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 444526354 = 1 ∧ iter 132 4000737185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444526354 ↔ P 4000737185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 18774632. -/
theorem cell9_meet : iter 22 444526354 = iter 22 4000737185 := by
  decide +kernel
/-- Cell 10 at j = 753: u = 163 + 753*2048 = 1542307, B = 888368914, arrivals 160/160. -/
theorem cell10_arrivals :
    iter 160 888368914 = 1 ∧ iter 160 7995320225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888368914 ↔ P 7995320225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 138, value 173. -/
theorem cell10_meet : iter 138 888368914 = iter 138 7995320225 := by
  decide +kernel
/-- Cell 11 at j = 753: u = 1187 + 753*4096 = 3085475, B = 1777233682, arrivals 115/199. -/
theorem cell11_arrivals :
    iter 115 1777233682 = 1 ∧ iter 199 15995103137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1777233682 ↔ P 15995103137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 1777233682 = iter 198 15995103137 := by
  decide +kernel
/-- Cell 12 at j = 753: u = 7331 + 753*8192 = 6175907, B = 3557322514, arrivals 116/200. -/
theorem cell12_arrivals :
    iter 116 3557322514 = 1 ∧ iter 200 32015902625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3557322514 ↔ P 32015902625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 3557322514 = iter 199 32015902625 := by
  decide +kernel
/-- Cell 13 at j = 753: u = 3235 + 753*16384 = 12340387, B = 7108062994, arrivals 101/163. -/
theorem cell13_arrivals :
    iter 101 7108062994 = 1 ∧ iter 163 63972566945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7108062994 ↔ P 63972566945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 162, value 2. -/
theorem cell13_meet : iter 162 7108062994 = iter 162 63972566945 := by
  decide +kernel
/-- Cell 14 at j = 753: u = 11427 + 753*32768 = 24685731, B = 14218981138, arrivals 164/148. -/
theorem cell14_arrivals :
    iter 164 14218981138 = 1 ∧ iter 148 127970830241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14218981138 ↔ P 127970830241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 14218981138 = iter 163 127970830241 := by
  decide +kernel
/-- Cell 16 at j = 753: u = 27811 + 753*131072 = 98725027, B = 56865615634, arrivals 166/188. -/
theorem cell16_arrivals :
    iter 166 56865615634 = 1 ∧ iter 188 511790540705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56865615634 ↔ P 511790540705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 187, value 2. -/
theorem cell16_meet : iter 187 56865615634 = iter 187 511790540705 := by
  decide +kernel
/-- Cell 17 at j = 753: u = 224419 + 753*262144 = 197618851, B = 113828458258, arrivals 102/186. -/
theorem cell17_arrivals :
    iter 102 113828458258 = 1 ∧ iter 186 1024456124321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113828458258 ↔ P 1024456124321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 113828458258 = iter 185 1024456124321 := by
  decide +kernel
/-- Cell 18 at j = 753: u = 93347 + 753*524288 = 394882211, B = 227452153618, arrivals 168/168. -/
theorem cell18_arrivals :
    iter 168 227452153618 = 1 ∧ iter 168 2047069382561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227452153618 ↔ P 2047069382561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 381233. -/
theorem cell18_meet : iter 81 227452153618 = iter 81 2047069382561 := by
  decide +kernel
/-- Cell 28 at j = 753: u = 409824419 + 753*452984832 = 341507402915, B = 196708264079122, arrivals 173/249. -/
theorem cell28_arrivals :
    iter 173 196708264079122 = 1 ∧ iter 249 1770374376712097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196708264079122 ↔ P 1770374376712097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 196708264079122 = iter 248 1770374376712097 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 753: [1, 3, 4, 5]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1735570 ≠ iter k 15620129 ∧
    iter k 6946066 ≠ iter k 62514593 ∧
    iter k 13890322 ≠ iter k 125012897 ∧
    iter k 27760402 ≠ iter k 249843617 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k⟩

end GuardedOutstandingJ753
