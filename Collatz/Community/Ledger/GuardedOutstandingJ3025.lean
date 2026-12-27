set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3025.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3025, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3025 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3025.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3025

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










/-- Cell 0 at j = 3025: u = 0 + 3025*2 = 6050, B = 3484882, arrivals 163/136. -/
theorem cell0_arrivals :
    iter 163 3484882 = 1 ∧ iter 136 31363937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3484882 ↔ P 31363937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3484882 ≠ iter k 31363937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3025: u = 1 + 3025*4 = 12101, B = 6970258, arrivals 118/145. -/
theorem cell1_arrivals :
    iter 118 6970258 = 1 ∧ iter 145 62732321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6970258 ↔ P 62732321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6970258 ≠ iter k 62732321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3025: u = 7 + 3025*8 = 24207, B = 13943314, arrivals 173/108. -/
theorem cell2_arrivals :
    iter 173 13943314 = 1 ∧ iter 108 125489825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13943314 ↔ P 125489825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13943314 ≠ iter k 125489825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3025: u = 11 + 3025*16 = 48411, B = 27884818, arrivals 90/109. -/
theorem cell3_arrivals :
    iter 90 27884818 = 1 ∧ iter 109 250963361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27884818 ↔ P 250963361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27884818 ≠ iter k 250963361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3025: u = 19 + 3025*32 = 96819, B = 55767826, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 55767826 = 1 ∧ iter 121 501910433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55767826 ↔ P 501910433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 117902. -/
theorem cell4_meet : iter 39 55767826 = iter 39 501910433 := by
  decide +kernel
/-- Cell 5 at j = 3025: u = 3 + 3025*64 = 193603, B = 111515410, arrivals 298/130. -/
theorem cell5_arrivals :
    iter 298 111515410 = 1 ∧ iter 130 1003638689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111515410 ↔ P 1003638689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 297, value 2. -/
theorem cell5_meet : iter 297 111515410 = iter 297 1003638689 := by
  decide +kernel
/-- Cell 6 at j = 3025: u = 99 + 3025*128 = 387299, B = 223084306, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 223084306 = 1 ∧ iter 77 2007758753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223084306 ↔ P 2007758753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 42398984. -/
theorem cell6_meet : iter 23 223084306 = iter 23 2007758753 := by
  decide +kernel
/-- Cell 7 at j = 3025: u = 35 + 3025*256 = 774435, B = 446074642, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 446074642 = 1 ∧ iter 113 4014671777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446074642 ↔ P 4014671777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 66986750. -/
theorem cell7_meet : iter 17 446074642 = iter 17 4014671777 := by
  decide +kernel
/-- Cell 8 at j = 3025: u = 419 + 3025*512 = 1549219, B = 892350226, arrivals 179/152. -/
theorem cell8_arrivals :
    iter 179 892350226 = 1 ∧ iter 152 8031152033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892350226 ↔ P 8031152033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 892350226 ≠ iter k 8031152033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3025: u = 675 + 3025*1024 = 3098275, B = 1784606482, arrivals 80/118. -/
theorem cell9_arrivals :
    iter 80 1784606482 = 1 ∧ iter 118 16061458337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1784606482 ↔ P 16061458337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 117, value 2. -/
theorem cell9_meet : iter 117 1784606482 = iter 117 16061458337 := by
  decide +kernel
/-- Cell 10 at j = 3025: u = 163 + 3025*2048 = 6195363, B = 3568529170, arrivals 173/146. -/
theorem cell10_arrivals :
    iter 173 3568529170 = 1 ∧ iter 146 32116762529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3568529170 ↔ P 32116762529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3568529170 ≠ iter k 32116762529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3025: u = 1187 + 3025*4096 = 12391587, B = 7137554194, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 7137554194 = 1 ∧ iter 155 64237987745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7137554194 ↔ P 64237987745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 15295673. -/
theorem cell11_meet : iter 58 7137554194 = iter 58 64237987745 := by
  decide +kernel
/-- Cell 12 at j = 3025: u = 7331 + 3025*8192 = 24788131, B = 14277963538, arrivals 118/202. -/
theorem cell12_arrivals :
    iter 118 14277963538 = 1 ∧ iter 202 128501671841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14277963538 ↔ P 128501671841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 14277963538 = iter 201 128501671841 := by
  decide +kernel
/-- Cell 13 at j = 3025: u = 3235 + 3025*16384 = 49564835, B = 28549345042, arrivals 119/176. -/
theorem cell13_arrivals :
    iter 119 28549345042 = 1 ∧ iter 176 256944105377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28549345042 ↔ P 256944105377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28549345042 ≠ iter k 256944105377 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3025: u = 11427 + 3025*32768 = 99134627, B = 57101545234, arrivals 158/204. -/
theorem cell14_arrivals :
    iter 158 57101545234 = 1 ∧ iter 204 513913907105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57101545234 ↔ P 513913907105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 57101545234 = iter 203 513913907105 := by
  decide +kernel
/-- Cell 16 at j = 3025: u = 27811 + 3025*131072 = 396520611, B = 228395872018, arrivals 198/179. -/
theorem cell16_arrivals :
    iter 198 228395872018 = 1 ∧ iter 179 2055562848161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228395872018 ↔ P 2055562848161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 228395872018 ≠ iter k 2055562848161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3025: u = 224419 + 3025*262144 = 793210019, B = 456888971026, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 456888971026 = 1 ∧ iter 188 4112000739233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456888971026 ↔ P 4112000739233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 19101602. -/
theorem cell17_meet : iter 51 456888971026 = iter 51 4112000739233 := by
  decide +kernel
/-- Cell 18 at j = 3025: u = 93347 + 3025*524288 = 1586064547, B = 913573179154, arrivals 154/154. -/
theorem cell18_arrivals :
    iter 154 913573179154 = 1 ∧ iter 154 8222158612385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913573179154 ↔ P 8222158612385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 305557121. -/
theorem cell18_meet : iter 48 913573179154 = iter 48 8222158612385 := by
  decide +kernel
/-- Cell 28 at j = 3025: u = 409824419 + 3025*452984832 = 1370688941219, B = 789516830142226, arrivals 278/167. -/
theorem cell28_arrivals :
    iter 278 789516830142226 = 1 ∧ iter 167 7105651471280033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789516830142226 ↔ P 7105651471280033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 789516830142226 ≠ iter k 7105651471280033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3025: [0, 1, 2, 3, 8, 10, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3484882 ≠ iter k 31363937 ∧
    iter k 6970258 ≠ iter k 62732321 ∧
    iter k 13943314 ≠ iter k 125489825 ∧
    iter k 27884818 ≠ iter k 250963361 ∧
    iter k 892350226 ≠ iter k 8031152033 ∧
    iter k 3568529170 ≠ iter k 32116762529 ∧
    iter k 28549345042 ≠ iter k 256944105377 ∧
    iter k 228395872018 ≠ iter k 2055562848161 ∧
    iter k 789516830142226 ≠ iter k 7105651471280033 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3025
