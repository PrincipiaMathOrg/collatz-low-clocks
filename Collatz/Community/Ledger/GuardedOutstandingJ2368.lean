set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2368.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2368, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2368 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2368.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2368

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










/-- Cell 0 at j = 2368: u = 0 + 2368*2 = 4736, B = 2728018, arrivals 112/150. -/
theorem cell0_arrivals :
    iter 112 2728018 = 1 ∧ iter 150 24552161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2728018 ↔ P 24552161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 2728018 = iter 149 24552161 := by
  decide +kernel
/-- Cell 1 at j = 2368: u = 1 + 2368*4 = 9473, B = 5456530, arrivals 132/75. -/
theorem cell1_arrivals :
    iter 132 5456530 = 1 ∧ iter 75 49108769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5456530 ↔ P 49108769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5456530 ≠ iter k 49108769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2368: u = 7 + 2368*8 = 18951, B = 10915858, arrivals 133/152. -/
theorem cell2_arrivals :
    iter 133 10915858 = 1 ∧ iter 152 98242721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10915858 ↔ P 98242721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10915858 ≠ iter k 98242721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2368: u = 11 + 2368*16 = 37899, B = 21829906, arrivals 129/145. -/
theorem cell3_arrivals :
    iter 129 21829906 = 1 ∧ iter 145 196469153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21829906 ↔ P 196469153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 21829906 = iter 144 196469153 := by
  decide +kernel
/-- Cell 4 at j = 2368: u = 19 + 2368*32 = 75795, B = 43658002, arrivals 154/116. -/
theorem cell4_arrivals :
    iter 154 43658002 = 1 ∧ iter 116 392922017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43658002 ↔ P 392922017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 43658002 = iter 153 392922017 := by
  decide +kernel
/-- Cell 5 at j = 2368: u = 3 + 2368*64 = 151555, B = 87295762, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 87295762 = 1 ∧ iter 155 785661857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87295762 ↔ P 785661857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 9831863. -/
theorem cell5_meet : iter 19 87295762 = iter 19 785661857 := by
  decide +kernel
/-- Cell 6 at j = 2368: u = 99 + 2368*128 = 303203, B = 174645010, arrivals 202/305. -/
theorem cell6_arrivals :
    iter 202 174645010 = 1 ∧ iter 305 1571805089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174645010 ↔ P 1571805089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 174645010 ≠ iter k 1571805089 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2368: u = 35 + 2368*256 = 606243, B = 349196050, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 349196050 = 1 ∧ iter 133 3142764449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349196050 ↔ P 3142764449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34959035. -/
theorem cell7_meet : iter 16 349196050 = iter 16 3142764449 := by
  decide +kernel
/-- Cell 8 at j = 2368: u = 419 + 2368*512 = 1212835, B = 698593042, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 698593042 = 1 ∧ iter 120 6287337377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698593042 ↔ P 6287337377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 52453640. -/
theorem cell8_meet : iter 18 698593042 = iter 18 6287337377 := by
  decide +kernel
/-- Cell 9 at j = 2368: u = 675 + 2368*1024 = 2425507, B = 1397092114, arrivals 86/151. -/
theorem cell9_arrivals :
    iter 86 1397092114 = 1 ∧ iter 151 12573829025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1397092114 ↔ P 12573829025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1397092114 ≠ iter k 12573829025 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2368: u = 163 + 2368*2048 = 4849827, B = 2793500434, arrivals 136/225. -/
theorem cell10_arrivals :
    iter 136 2793500434 = 1 ∧ iter 225 25141503905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2793500434 ↔ P 25141503905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2793500434 ≠ iter k 25141503905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2368: u = 1187 + 2368*4096 = 9700515, B = 5587496722, arrivals 123/161. -/
theorem cell11_arrivals :
    iter 123 5587496722 = 1 ∧ iter 161 50287470497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5587496722 ↔ P 50287470497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 5587496722 = iter 160 50287470497 := by
  decide +kernel
/-- Cell 12 at j = 2368: u = 7331 + 2368*8192 = 19405987, B = 11177848594, arrivals 208/162. -/
theorem cell12_arrivals :
    iter 208 11177848594 = 1 ∧ iter 162 100600637345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11177848594 ↔ P 100600637345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 11177848594 = iter 207 100600637345 := by
  decide +kernel
/-- Cell 13 at j = 2368: u = 3235 + 2368*16384 = 38800547, B = 22349115154, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 22349115154 = 1 ∧ iter 163 201142036385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22349115154 ↔ P 201142036385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 7474970. -/
theorem cell13_meet : iter 48 22349115154 = iter 48 201142036385 := by
  decide +kernel
/-- Cell 14 at j = 2368: u = 11427 + 2368*32768 = 77606051, B = 44701085458, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 44701085458 = 1 ∧ iter 164 402309769121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44701085458 ↔ P 402309769121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 4490336. -/
theorem cell14_meet : iter 64 44701085458 = iter 64 402309769121 := by
  decide +kernel
/-- Cell 16 at j = 2368: u = 27811 + 2368*131072 = 310406307, B = 178794032914, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 178794032914 = 1 ∧ iter 142 1609146296225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178794032914 ↔ P 1609146296225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 23624741. -/
theorem cell16_meet : iter 43 178794032914 = iter 43 1609146296225 := by
  decide +kernel
/-- Cell 17 at j = 2368: u = 224419 + 2368*262144 = 620981411, B = 357685292818, arrivals 129/232. -/
theorem cell17_arrivals :
    iter 129 357685292818 = 1 ∧ iter 232 3219167635361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357685292818 ↔ P 3219167635361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 357685292818 ≠ iter k 3219167635361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2368: u = 93347 + 2368*524288 = 1241607331, B = 715165822738, arrivals 168/144. -/
theorem cell18_arrivals :
    iter 168 715165822738 = 1 ∧ iter 144 6436492404641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715165822738 ↔ P 6436492404641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 715165822738 = iter 167 6436492404641 := by
  decide +kernel
/-- Cell 28 at j = 2368: u = 409824419 + 2368*452984832 = 1073077906595, B = 618092874198802, arrivals 211/233. -/
theorem cell28_arrivals :
    iter 211 618092874198802 = 1 ∧ iter 233 5562835867789217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618092874198802 ↔ P 5562835867789217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 618092874198802 = iter 232 5562835867789217 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2368: [1, 2, 6, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5456530 ≠ iter k 49108769 ∧
    iter k 10915858 ≠ iter k 98242721 ∧
    iter k 174645010 ≠ iter k 1571805089 ∧
    iter k 1397092114 ≠ iter k 12573829025 ∧
    iter k 2793500434 ≠ iter k 25141503905 ∧
    iter k 357685292818 ≠ iter k 3219167635361 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2368
