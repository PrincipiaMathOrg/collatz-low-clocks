set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4087.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4087, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4087 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4087.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4087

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










/-- Cell 0 at j = 4087: u = 0 + 4087*2 = 8174, B = 4708306, arrivals 211/70. -/
theorem cell0_arrivals :
    iter 211 4708306 = 1 ∧ iter 70 42374753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4708306 ↔ P 42374753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4708306 ≠ iter k 42374753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4087: u = 1 + 4087*4 = 16349, B = 9417106, arrivals 71/166. -/
theorem cell1_arrivals :
    iter 71 9417106 = 1 ∧ iter 166 84753953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9417106 ↔ P 84753953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9417106 ≠ iter k 84753953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4087: u = 7 + 4087*8 = 32703, B = 18837010, arrivals 129/148. -/
theorem cell2_arrivals :
    iter 129 18837010 = 1 ∧ iter 148 169533089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18837010 ↔ P 169533089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18837010 ≠ iter k 169533089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4087: u = 11 + 4087*16 = 65403, B = 37672210, arrivals 95/130. -/
theorem cell3_arrivals :
    iter 95 37672210 = 1 ∧ iter 130 339049889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37672210 ↔ P 339049889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37672210 ≠ iter k 339049889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4087: u = 19 + 4087*32 = 130803, B = 75342610, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 75342610 = 1 ∧ iter 96 678083489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75342610 ↔ P 678083489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 861131. -/
theorem cell4_meet : iter 54 75342610 = iter 54 678083489 := by
  decide +kernel
/-- Cell 5 at j = 4087: u = 3 + 4087*64 = 261571, B = 150664978, arrivals 151/94. -/
theorem cell5_arrivals :
    iter 151 150664978 = 1 ∧ iter 94 1355984801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150664978 ↔ P 1355984801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150664978 ≠ iter k 1355984801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4087: u = 99 + 4087*128 = 523235, B = 301383442, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 301383442 = 1 ∧ iter 95 2712450977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301383442 ↔ P 2712450977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 3020645. -/
theorem cell6_meet : iter 32 301383442 = iter 32 2712450977 := by
  decide +kernel
/-- Cell 7 at j = 4087: u = 35 + 4087*256 = 1046307, B = 602672914, arrivals 180/99. -/
theorem cell7_arrivals :
    iter 180 602672914 = 1 ∧ iter 99 5424056225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602672914 ↔ P 5424056225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 602672914 ≠ iter k 5424056225 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4087: u = 419 + 4087*512 = 2092963, B = 1205546770, arrivals 100/135. -/
theorem cell8_arrivals :
    iter 100 1205546770 = 1 ∧ iter 135 10849920929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205546770 ↔ P 10849920929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1205546770 ≠ iter k 10849920929 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4087: u = 675 + 4087*1024 = 4185763, B = 2410999570, arrivals 101/174. -/
theorem cell9_arrivals :
    iter 101 2410999570 = 1 ∧ iter 174 21698996129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2410999570 ↔ P 21698996129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2410999570 ≠ iter k 21698996129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4087: u = 163 + 4087*2048 = 8370339, B = 4821315346, arrivals 183/175. -/
theorem cell10_arrivals :
    iter 183 4821315346 = 1 ∧ iter 175 43391838113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4821315346 ↔ P 43391838113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4821315346 = iter 182 43391838113 := by
  decide +kernel
/-- Cell 11 at j = 4087: u = 1187 + 4087*4096 = 16741539, B = 9643126546, arrivals 176/268. -/
theorem cell11_arrivals :
    iter 176 9643126546 = 1 ∧ iter 268 86788138913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9643126546 ↔ P 86788138913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 267, value 2. -/
theorem cell11_meet : iter 267 9643126546 = iter 267 86788138913 := by
  decide +kernel
/-- Cell 12 at j = 4087: u = 7331 + 4087*8192 = 33488035, B = 19289108242, arrivals 177/264. -/
theorem cell12_arrivals :
    iter 177 19289108242 = 1 ∧ iter 264 173601974177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19289108242 ↔ P 173601974177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19289108242 ≠ iter k 173601974177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4087: u = 3235 + 4087*16384 = 66964643, B = 38571634450, arrivals 116/116. -/
theorem cell13_arrivals :
    iter 116 38571634450 = 1 ∧ iter 116 347144710049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38571634450 ↔ P 347144710049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 654581. -/
theorem cell13_meet : iter 84 38571634450 = iter 84 347144710049 := by
  decide +kernel
/-- Cell 14 at j = 4087: u = 11427 + 4087*32768 = 133934243, B = 77146124050, arrivals 179/187. -/
theorem cell14_arrivals :
    iter 179 77146124050 = 1 ∧ iter 187 694315116449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77146124050 ↔ P 694315116449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 77146124050 = iter 186 694315116449 := by
  decide +kernel
/-- Cell 16 at j = 4087: u = 27811 + 4087*131072 = 535719075, B = 308574187282, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 308574187282 = 1 ∧ iter 181 2777167685537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308574187282 ↔ P 2777167685537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 1304738867. -/
theorem cell16_meet : iter 38 308574187282 = iter 38 2777167685537 := by
  decide +kernel
/-- Cell 17 at j = 4087: u = 224419 + 4087*262144 = 1071606947, B = 617245601554, arrivals 109/220. -/
theorem cell17_arrivals :
    iter 109 617245601554 = 1 ∧ iter 220 5555210413985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617245601554 ↔ P 5555210413985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 617245601554 ≠ iter k 5555210413985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4087: u = 93347 + 4087*524288 = 2142858403, B = 1234286440210, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 1234286440210 = 1 ∧ iter 145 11108577961889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234286440210 ↔ P 11108577961889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 1612595. -/
theorem cell18_meet : iter 56 1234286440210 = iter 56 11108577961889 := by
  decide +kernel
/-- Cell 28 at j = 4087: u = 409824419 + 4087*452984832 = 1851758832803, B = 1066613087694610, arrivals 177/280. -/
theorem cell28_arrivals :
    iter 177 1066613087694610 = 1 ∧ iter 280 9599517789251489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066613087694610 ↔ P 9599517789251489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1066613087694610 ≠ iter k 9599517789251489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 4087: [0, 1, 2, 3, 5, 7, 8, 9, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4708306 ≠ iter k 42374753 ∧
    iter k 9417106 ≠ iter k 84753953 ∧
    iter k 18837010 ≠ iter k 169533089 ∧
    iter k 37672210 ≠ iter k 339049889 ∧
    iter k 150664978 ≠ iter k 1355984801 ∧
    iter k 602672914 ≠ iter k 5424056225 ∧
    iter k 1205546770 ≠ iter k 10849920929 ∧
    iter k 2410999570 ≠ iter k 21698996129 ∧
    iter k 19289108242 ≠ iter k 173601974177 ∧
    iter k 617245601554 ≠ iter k 5555210413985 ∧
    iter k 1066613087694610 ≠ iter k 9599517789251489 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4087
