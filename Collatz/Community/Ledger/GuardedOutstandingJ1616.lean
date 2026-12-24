set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1616.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1616, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1616 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1616.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1616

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










/-- Cell 0 at j = 1616: u = 0 + 1616*2 = 3232, B = 1861714, arrivals 59/94. -/
theorem cell0_arrivals :
    iter 59 1861714 = 1 ∧ iter 94 16755425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1861714 ↔ P 16755425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1861714 ≠ iter k 16755425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1616: u = 1 + 1616*4 = 6465, B = 3723922, arrivals 133/122. -/
theorem cell1_arrivals :
    iter 133 3723922 = 1 ∧ iter 122 33515297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3723922 ↔ P 33515297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3723922 ≠ iter k 33515297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1616: u = 7 + 1616*8 = 12935, B = 7450642, arrivals 96/96. -/
theorem cell2_arrivals :
    iter 96 7450642 = 1 ∧ iter 96 67055777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7450642 ↔ P 67055777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 94511. -/
theorem cell2_meet : iter 38 7450642 = iter 38 67055777 := by
  decide +kernel
/-- Cell 3 at j = 1616: u = 11 + 1616*16 = 25867, B = 14899474, arrivals 135/62. -/
theorem cell3_arrivals :
    iter 135 14899474 = 1 ∧ iter 62 134095265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14899474 ↔ P 134095265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14899474 ≠ iter k 134095265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1616: u = 19 + 1616*32 = 51731, B = 29797138, arrivals 101/125. -/
theorem cell4_arrivals :
    iter 101 29797138 = 1 ∧ iter 125 268174241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29797138 ↔ P 268174241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 29797138 = iter 124 268174241 := by
  decide +kernel
/-- Cell 5 at j = 1616: u = 3 + 1616*64 = 103427, B = 59574034, arrivals 99/126. -/
theorem cell5_arrivals :
    iter 99 59574034 = 1 ∧ iter 126 536166305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59574034 ↔ P 536166305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 59574034 ≠ iter k 536166305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1616: u = 99 + 1616*128 = 206947, B = 119201554, arrivals 130/184. -/
theorem cell6_arrivals :
    iter 130 119201554 = 1 ∧ iter 184 1072813985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119201554 ↔ P 1072813985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 183, value 2. -/
theorem cell6_meet : iter 183 119201554 = iter 183 1072813985 := by
  decide +kernel
/-- Cell 7 at j = 1616: u = 35 + 1616*256 = 413731, B = 238309138, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 238309138 = 1 ∧ iter 101 2144782241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238309138 ↔ P 2144782241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23857823. -/
theorem cell7_meet : iter 16 238309138 = iter 16 2144782241 := by
  decide +kernel
/-- Cell 8 at j = 1616: u = 419 + 1616*512 = 827811, B = 476819218, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 476819218 = 1 ∧ iter 132 4291372961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476819218 ↔ P 4291372961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 35801822. -/
theorem cell8_meet : iter 18 476819218 = iter 18 4291372961 := by
  decide +kernel
/-- Cell 9 at j = 1616: u = 675 + 1616*1024 = 1655459, B = 953544466, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 953544466 = 1 ∧ iter 122 8581900193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953544466 ↔ P 8581900193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 4247552. -/
theorem cell9_meet : iter 30 953544466 = iter 30 8581900193 := by
  decide +kernel
/-- Cell 10 at j = 1616: u = 163 + 1616*2048 = 3309731, B = 1906405138, arrivals 69/104. -/
theorem cell10_arrivals :
    iter 69 1906405138 = 1 ∧ iter 104 17157646241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1906405138 ↔ P 17157646241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1906405138 ≠ iter k 17157646241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1616: u = 1187 + 1616*4096 = 6620323, B = 3813306130, arrivals 143/132. -/
theorem cell11_arrivals :
    iter 143 3813306130 = 1 ∧ iter 132 34319755169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3813306130 ↔ P 34319755169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3813306130 ≠ iter k 34319755169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1616: u = 7331 + 1616*8192 = 13245603, B = 7629467410, arrivals 163/133. -/
theorem cell12_arrivals :
    iter 163 7629467410 = 1 ∧ iter 133 68665206689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7629467410 ↔ P 68665206689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7629467410 = iter 162 68665206689 := by
  decide +kernel
/-- Cell 13 at j = 1616: u = 3235 + 1616*16384 = 26479779, B = 15252352786, arrivals 202/191. -/
theorem cell13_arrivals :
    iter 202 15252352786 = 1 ∧ iter 191 137271175073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15252352786 ↔ P 137271175073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15252352786 ≠ iter k 137271175073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1616: u = 11427 + 1616*32768 = 52964515, B = 30507560722, arrivals 295/173. -/
theorem cell14_arrivals :
    iter 295 30507560722 = 1 ∧ iter 173 274568046497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30507560722 ↔ P 274568046497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 294, value 2. -/
theorem cell14_meet : iter 294 30507560722 = iter 294 274568046497 := by
  decide +kernel
/-- Cell 16 at j = 1616: u = 27811 + 1616*131072 = 211840163, B = 122019933970, arrivals 213/113. -/
theorem cell16_arrivals :
    iter 213 122019933970 = 1 ∧ iter 113 1098179405729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122019933970 ↔ P 1098179405729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 212, value 2. -/
theorem cell16_meet : iter 212 122019933970 = iter 212 1098179405729 := by
  decide +kernel
/-- Cell 17 at j = 1616: u = 224419 + 1616*262144 = 423849123, B = 244137094930, arrivals 214/206. -/
theorem cell17_arrivals :
    iter 214 244137094930 = 1 ∧ iter 206 2197233854369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244137094930 ↔ P 2197233854369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 244137094930 = iter 213 2197233854369 := by
  decide +kernel
/-- Cell 18 at j = 1616: u = 93347 + 1616*524288 = 847342755, B = 488069426962, arrivals 177/207. -/
theorem cell18_arrivals :
    iter 177 488069426962 = 1 ∧ iter 207 4392624842657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488069426962 ↔ P 4392624842657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 206, value 2. -/
theorem cell18_meet : iter 206 488069426962 = iter 206 4392624842657 := by
  decide +kernel
/-- Cell 28 at j = 1616: u = 409824419 + 1616*452984832 = 732433312931, B = 421881588248338, arrivals 182/182. -/
theorem cell28_arrivals :
    iter 182 421881588248338 = 1 ∧ iter 182 3796934294235041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421881588248338 ↔ P 3796934294235041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 112, value 42522752. -/
theorem cell28_meet : iter 112 421881588248338 = iter 112 3796934294235041 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1616: [0, 1, 3, 5, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1861714 ≠ iter k 16755425 ∧
    iter k 3723922 ≠ iter k 33515297 ∧
    iter k 14899474 ≠ iter k 134095265 ∧
    iter k 59574034 ≠ iter k 536166305 ∧
    iter k 1906405138 ≠ iter k 17157646241 ∧
    iter k 3813306130 ≠ iter k 34319755169 ∧
    iter k 15252352786 ≠ iter k 137271175073 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1616
