set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2899.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2899, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2899 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2899.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2899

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










/-- Cell 0 at j = 2899: u = 0 + 2899*2 = 5798, B = 3339730, arrivals 125/60. -/
theorem cell0_arrivals :
    iter 125 3339730 = 1 ∧ iter 60 30057569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3339730 ↔ P 30057569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3339730 ≠ iter k 30057569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2899: u = 1 + 2899*4 = 11597, B = 6679954, arrivals 80/110. -/
theorem cell1_arrivals :
    iter 80 6679954 = 1 ∧ iter 110 60119585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6679954 ↔ P 60119585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6679954 = iter 109 60119585 := by
  decide +kernel
/-- Cell 2 at j = 2899: u = 7 + 2899*8 = 23199, B = 13362706, arrivals 127/149. -/
theorem cell2_arrivals :
    iter 127 13362706 = 1 ∧ iter 149 120264353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13362706 ↔ P 120264353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 13362706 = iter 148 120264353 := by
  decide +kernel
/-- Cell 3 at j = 2899: u = 11 + 2899*16 = 46395, B = 26723602, arrivals 93/204. -/
theorem cell3_arrivals :
    iter 93 26723602 = 1 ∧ iter 204 240512417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26723602 ↔ P 240512417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26723602 ≠ iter k 240512417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2899: u = 19 + 2899*32 = 92787, B = 53445394, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 53445394 = 1 ∧ iter 121 481008545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53445394 ↔ P 481008545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 77, value 38699. -/
theorem cell4_meet : iter 77 53445394 = iter 77 481008545 := by
  decide +kernel
/-- Cell 5 at j = 2899: u = 3 + 2899*64 = 185539, B = 106870546, arrivals 141/130. -/
theorem cell5_arrivals :
    iter 141 106870546 = 1 ∧ iter 130 961834913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106870546 ↔ P 961834913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 106870546 ≠ iter k 961834913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2899: u = 99 + 2899*128 = 371171, B = 213794578, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 213794578 = 1 ∧ iter 115 1924151201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213794578 ↔ P 1924151201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 15237524. -/
theorem cell6_meet : iter 26 213794578 = iter 26 1924151201 := by
  decide +kernel
/-- Cell 7 at j = 2899: u = 35 + 2899*256 = 742179, B = 427495186, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 427495186 = 1 ∧ iter 132 3847456673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427495186 ↔ P 3847456673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 144442541. -/
theorem cell7_meet : iter 19 427495186 = iter 19 3847456673 := by
  decide +kernel
/-- Cell 8 at j = 2899: u = 419 + 2899*512 = 1484707, B = 855191314, arrivals 71/228. -/
theorem cell8_arrivals :
    iter 71 855191314 = 1 ∧ iter 228 7696721825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855191314 ↔ P 7696721825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 855191314 ≠ iter k 7696721825 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2899: u = 675 + 2899*1024 = 2969251, B = 1710288658, arrivals 229/202. -/
theorem cell9_arrivals :
    iter 229 1710288658 = 1 ∧ iter 202 15392597921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1710288658 ↔ P 15392597921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1710288658 ≠ iter k 15392597921 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2899: u = 163 + 2899*2048 = 5937315, B = 3419893522, arrivals 127/146. -/
theorem cell10_arrivals :
    iter 127 3419893522 = 1 ∧ iter 146 30779041697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3419893522 ↔ P 30779041697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3419893522 ≠ iter k 30779041697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2899: u = 1187 + 2899*4096 = 11875491, B = 6840282898, arrivals 104/277. -/
theorem cell11_arrivals :
    iter 104 6840282898 = 1 ∧ iter 277 61562546081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6840282898 ↔ P 61562546081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6840282898 ≠ iter k 61562546081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2899: u = 7331 + 2899*8192 = 23755939, B = 13683420946, arrivals 137/121. -/
theorem cell12_arrivals :
    iter 137 13683420946 = 1 ∧ iter 121 123150788513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13683420946 ↔ P 123150788513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 136, value 2. -/
theorem cell12_meet : iter 136 13683420946 = iter 136 123150788513 := by
  decide +kernel
/-- Cell 13 at j = 2899: u = 3235 + 2899*16384 = 47500451, B = 27360259858, arrivals 260/176. -/
theorem cell13_arrivals :
    iter 260 27360259858 = 1 ∧ iter 176 246242338721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27360259858 ↔ P 246242338721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 259, value 2. -/
theorem cell13_meet : iter 259 27360259858 = iter 259 246242338721 := by
  decide +kernel
/-- Cell 14 at j = 2899: u = 11427 + 2899*32768 = 95005859, B = 54723374866, arrivals 131/107. -/
theorem cell14_arrivals :
    iter 131 54723374866 = 1 ∧ iter 107 492510373793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54723374866 ↔ P 492510373793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 130, value 2. -/
theorem cell14_meet : iter 130 54723374866 = iter 130 492510373793 := by
  decide +kernel
/-- Cell 16 at j = 2899: u = 27811 + 2899*131072 = 380005539, B = 218883190546, arrivals 209/209. -/
theorem cell16_arrivals :
    iter 209 218883190546 = 1 ∧ iter 209 1969948714913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218883190546 ↔ P 1969948714913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 975012329. -/
theorem cell16_meet : iter 30 218883190546 = iter 30 1969948714913 := by
  decide +kernel
/-- Cell 17 at j = 2899: u = 224419 + 2899*262144 = 760179875, B = 437863608082, arrivals 302/264. -/
theorem cell17_arrivals :
    iter 302 437863608082 = 1 ∧ iter 264 3940772472737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437863608082 ↔ P 3940772472737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 301, value 2. -/
theorem cell17_meet : iter 301 437863608082 = iter 301 3940772472737 := by
  decide +kernel
/-- Cell 18 at j = 2899: u = 93347 + 2899*524288 = 1520004259, B = 875522453266, arrivals 143/181. -/
theorem cell18_arrivals :
    iter 143 875522453266 = 1 ∧ iter 181 7879702079393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875522453266 ↔ P 7879702079393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 875522453266 = iter 180 7879702079393 := by
  decide +kernel
/-- Cell 28 at j = 2899: u = 409824419 + 2899*452984832 = 1313612852387, B = 756641002974994, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 756641002974994 = 1 ∧ iter 216 6809769026774945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756641002974994 ↔ P 6809769026774945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 136, value 21741941. -/
theorem cell28_meet : iter 136 756641002974994 = iter 136 6809769026774945 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2899: [0, 3, 5, 8, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3339730 ≠ iter k 30057569 ∧
    iter k 26723602 ≠ iter k 240512417 ∧
    iter k 106870546 ≠ iter k 961834913 ∧
    iter k 855191314 ≠ iter k 7696721825 ∧
    iter k 1710288658 ≠ iter k 15392597921 ∧
    iter k 3419893522 ≠ iter k 30779041697 ∧
    iter k 6840282898 ≠ iter k 61562546081 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2899
