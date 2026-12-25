set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1563.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1563, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1563 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1563.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1563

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










/-- Cell 0 at j = 1563: u = 0 + 1563*2 = 3126, B = 1800658, arrivals 132/94. -/
theorem cell0_arrivals :
    iter 132 1800658 = 1 ∧ iter 94 16205921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1800658 ↔ P 16205921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 131, value 2. -/
theorem cell0_meet : iter 131 1800658 = iter 131 16205921 := by
  decide +kernel
/-- Cell 1 at j = 1563: u = 1 + 1563*4 = 6253, B = 3601810, arrivals 152/198. -/
theorem cell1_arrivals :
    iter 152 3601810 = 1 ∧ iter 198 32416289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3601810 ↔ P 32416289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 197, value 2. -/
theorem cell1_meet : iter 197 3601810 = iter 197 32416289 := by
  decide +kernel
/-- Cell 2 at j = 1563: u = 7 + 1563*8 = 12511, B = 7206418, arrivals 80/115. -/
theorem cell2_arrivals :
    iter 80 7206418 = 1 ∧ iter 115 64857761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7206418 ↔ P 64857761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7206418 ≠ iter k 64857761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1563: u = 11 + 1563*16 = 25019, B = 14411026, arrivals 173/165. -/
theorem cell3_arrivals :
    iter 173 14411026 = 1 ∧ iter 165 129699233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14411026 ↔ P 129699233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 172, value 2. -/
theorem cell3_meet : iter 172 14411026 = iter 172 129699233 := by
  decide +kernel
/-- Cell 4 at j = 1563: u = 19 + 1563*32 = 50035, B = 28820242, arrivals 174/174. -/
theorem cell4_arrivals :
    iter 174 28820242 = 1 ∧ iter 174 259382177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28820242 ↔ P 259382177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 308459. -/
theorem cell4_meet : iter 43 28820242 = iter 43 259382177 := by
  decide +kernel
/-- Cell 5 at j = 1563: u = 3 + 1563*64 = 100035, B = 57620242, arrivals 67/151. -/
theorem cell5_arrivals :
    iter 67 57620242 = 1 ∧ iter 151 518582177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57620242 ↔ P 518582177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 57620242 = iter 150 518582177 := by
  decide +kernel
/-- Cell 6 at j = 1563: u = 99 + 1563*128 = 200163, B = 115293970, arrivals 103/138. -/
theorem cell6_arrivals :
    iter 103 115293970 = 1 ∧ iter 138 1037645729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115293970 ↔ P 1037645729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 115293970 ≠ iter k 1037645729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1563: u = 35 + 1563*256 = 400163, B = 230493970, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 230493970 = 1 ∧ iter 177 2074445729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230493970 ↔ P 2074445729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 394265252. -/
theorem cell7_meet : iter 23 230493970 = iter 23 2074445729 := by
  decide +kernel
/-- Cell 8 at j = 1563: u = 419 + 1563*512 = 800675, B = 461188882, arrivals 70/186. -/
theorem cell8_arrivals :
    iter 70 461188882 = 1 ∧ iter 186 4150699937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461188882 ↔ P 4150699937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 185, value 2. -/
theorem cell8_meet : iter 185 461188882 = iter 185 4150699937 := by
  decide +kernel
/-- Cell 9 at j = 1563: u = 675 + 1563*1024 = 1601187, B = 922283794, arrivals 103/179. -/
theorem cell9_arrivals :
    iter 103 922283794 = 1 ∧ iter 179 8300554145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922283794 ↔ P 8300554145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 178, value 2. -/
theorem cell9_meet : iter 178 922283794 = iter 178 8300554145 := by
  decide +kernel
/-- Cell 10 at j = 1563: u = 163 + 1563*2048 = 3201187, B = 1843883794, arrivals 104/142. -/
theorem cell10_arrivals :
    iter 104 1843883794 = 1 ∧ iter 142 16594954145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1843883794 ↔ P 16594954145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 1843883794 = iter 141 16594954145 := by
  decide +kernel
/-- Cell 11 at j = 1563: u = 1187 + 1563*4096 = 6403235, B = 3688263442, arrivals 173/89. -/
theorem cell11_arrivals :
    iter 173 3688263442 = 1 ∧ iter 89 33194370977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3688263442 ↔ P 33194370977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 172, value 2. -/
theorem cell11_meet : iter 172 3688263442 = iter 172 33194370977 := by
  decide +kernel
/-- Cell 12 at j = 1563: u = 7331 + 1563*8192 = 12811427, B = 7379382034, arrivals 158/174. -/
theorem cell12_arrivals :
    iter 158 7379382034 = 1 ∧ iter 174 66414438305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7379382034 ↔ P 66414438305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 7379382034 = iter 173 66414438305 := by
  decide +kernel
/-- Cell 13 at j = 1563: u = 3235 + 1563*16384 = 25611427, B = 14752182034, arrivals 145/213. -/
theorem cell13_arrivals :
    iter 145 14752182034 = 1 ∧ iter 213 132769638305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14752182034 ↔ P 132769638305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 14752182034 = iter 212 132769638305 := by
  decide +kernel
/-- Cell 14 at j = 1563: u = 11427 + 1563*32768 = 51227811, B = 29507219218, arrivals 92/184. -/
theorem cell14_arrivals :
    iter 92 29507219218 = 1 ∧ iter 184 265564972961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29507219218 ↔ P 265564972961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 29507219218 = iter 183 265564972961 := by
  decide +kernel
/-- Cell 16 at j = 1563: u = 27811 + 1563*131072 = 204893347, B = 118018567954, arrivals 140/140. -/
theorem cell16_arrivals :
    iter 140 118018567954 = 1 ∧ iter 140 1062167111585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118018567954 ↔ P 1062167111585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 233649857. -/
theorem cell16_meet : iter 28 118018567954 = iter 28 1062167111585 := by
  decide +kernel
/-- Cell 17 at j = 1563: u = 224419 + 1563*262144 = 409955491, B = 236134362898, arrivals 179/163. -/
theorem cell17_arrivals :
    iter 179 236134362898 = 1 ∧ iter 163 2125209266081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236134362898 ↔ P 2125209266081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 236134362898 = iter 178 2125209266081 := by
  decide +kernel
/-- Cell 18 at j = 1563: u = 93347 + 1563*524288 = 819555491, B = 472063962898, arrivals 115/188. -/
theorem cell18_arrivals :
    iter 115 472063962898 = 1 ∧ iter 188 4248575666081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472063962898 ↔ P 4248575666081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 472063962898 ≠ iter k 4248575666081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1563: u = 409824419 + 1563*452984832 = 708425116835, B = 408052867297042, arrivals 304/169. -/
theorem cell28_arrivals :
    iter 304 408052867297042 = 1 ∧ iter 169 3672475805673377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408052867297042 ↔ P 3672475805673377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 408052867297042 ≠ iter k 3672475805673377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1563: [2, 6, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7206418 ≠ iter k 64857761 ∧
    iter k 115293970 ≠ iter k 1037645729 ∧
    iter k 472063962898 ≠ iter k 4248575666081 ∧
    iter k 408052867297042 ≠ iter k 3672475805673377 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1563
