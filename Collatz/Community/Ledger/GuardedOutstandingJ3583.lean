set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3583.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3583, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3583 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3583.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3583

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










/-- Cell 0 at j = 3583: u = 0 + 3583*2 = 7166, B = 4127698, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 4127698 = 1 ∧ iter 111 37149281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4127698 ↔ P 37149281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 117809. -/
theorem cell0_meet : iter 40 4127698 = iter 40 37149281 := by
  decide +kernel
/-- Cell 1 at j = 3583: u = 1 + 3583*4 = 14333, B = 8255890, arrivals 158/66. -/
theorem cell1_arrivals :
    iter 158 8255890 = 1 ∧ iter 66 74303009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8255890 ↔ P 74303009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 8255890 = iter 157 74303009 := by
  decide +kernel
/-- Cell 2 at j = 3583: u = 7 + 3583*8 = 28671, B = 16514578, arrivals 132/170. -/
theorem cell2_arrivals :
    iter 132 16514578 = 1 ∧ iter 170 148631201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16514578 ↔ P 148631201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16514578 = iter 169 148631201 := by
  decide +kernel
/-- Cell 3 at j = 3583: u = 11 + 3583*16 = 57339, B = 33027346, arrivals 133/190. -/
theorem cell3_arrivals :
    iter 133 33027346 = 1 ∧ iter 190 297246113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33027346 ↔ P 297246113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33027346 ≠ iter k 297246113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3583: u = 19 + 3583*32 = 114675, B = 66052882, arrivals 153/191. -/
theorem cell4_arrivals :
    iter 153 66052882 = 1 ∧ iter 191 594475937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66052882 ↔ P 594475937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 66052882 = iter 190 594475937 := by
  decide +kernel
/-- Cell 5 at j = 3583: u = 3 + 3583*64 = 229315, B = 132085522, arrivals 116/97. -/
theorem cell5_arrivals :
    iter 116 132085522 = 1 ∧ iter 97 1188769697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132085522 ↔ P 1188769697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132085522 ≠ iter k 1188769697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3583: u = 99 + 3583*128 = 458723, B = 264224530, arrivals 98/136. -/
theorem cell6_arrivals :
    iter 98 264224530 = 1 ∧ iter 136 2378020769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264224530 ↔ P 2378020769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 264224530 = iter 135 2378020769 := by
  decide +kernel
/-- Cell 7 at j = 3583: u = 35 + 3583*256 = 917283, B = 528355090, arrivals 286/286. -/
theorem cell7_arrivals :
    iter 286 528355090 = 1 ∧ iter 286 4755195809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528355090 ↔ P 4755195809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 119014130. -/
theorem cell7_meet : iter 18 528355090 = iter 18 4755195809 := by
  decide +kernel
/-- Cell 8 at j = 3583: u = 419 + 3583*512 = 1834915, B = 1056911122, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1056911122 = 1 ∧ iter 176 9512200097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056911122 ↔ P 9512200097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 7061996. -/
theorem cell8_meet : iter 31 1056911122 = iter 31 9512200097 := by
  decide +kernel
/-- Cell 9 at j = 3583: u = 675 + 3583*1024 = 3669667, B = 2113728274, arrivals 177/196. -/
theorem cell9_arrivals :
    iter 177 2113728274 = 1 ∧ iter 196 19023554465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2113728274 ↔ P 19023554465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2113728274 ≠ iter k 19023554465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3583: u = 163 + 3583*2048 = 7338147, B = 4226772754, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 4226772754 = 1 ∧ iter 167 38040954785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4226772754 ↔ P 38040954785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 40, value 4467998. -/
theorem cell10_meet : iter 40 4226772754 = iter 40 38040954785 := by
  decide +kernel
/-- Cell 11 at j = 3583: u = 1187 + 3583*4096 = 14677155, B = 8454041362, arrivals 141/198. -/
theorem cell11_arrivals :
    iter 141 8454041362 = 1 ∧ iter 198 76086372257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8454041362 ↔ P 76086372257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8454041362 ≠ iter k 76086372257 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3583: u = 7331 + 3583*8192 = 29359267, B = 16910937874, arrivals 142/245. -/
theorem cell12_arrivals :
    iter 142 16910937874 = 1 ∧ iter 245 152198440865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16910937874 ↔ P 152198440865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16910937874 ≠ iter k 152198440865 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3583: u = 3235 + 3583*16384 = 58707107, B = 33815293714, arrivals 200/124. -/
theorem cell13_arrivals :
    iter 200 33815293714 = 1 ∧ iter 124 304337643425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33815293714 ↔ P 304337643425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 33815293714 = iter 199 304337643425 := by
  decide +kernel
/-- Cell 14 at j = 3583: u = 11427 + 3583*32768 = 117419171, B = 67633442578, arrivals 236/201. -/
theorem cell14_arrivals :
    iter 236 67633442578 = 1 ∧ iter 201 608700983201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67633442578 ↔ P 608700983201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67633442578 ≠ iter k 608700983201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3583: u = 27811 + 3583*131072 = 469658787, B = 270523461394, arrivals 127/230. -/
theorem cell16_arrivals :
    iter 127 270523461394 = 1 ∧ iter 230 2434711152545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270523461394 ↔ P 2434711152545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 270523461394 ≠ iter k 2434711152545 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3583: u = 224419 + 3583*262144 = 939486371, B = 541144149778, arrivals 185/223. -/
theorem cell17_arrivals :
    iter 185 541144149778 = 1 ∧ iter 223 4870297348001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541144149778 ↔ P 4870297348001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 541144149778 = iter 222 4870297348001 := by
  decide +kernel
/-- Cell 18 at j = 3583: u = 93347 + 3583*524288 = 1878617251, B = 1082083536658, arrivals 129/232. -/
theorem cell18_arrivals :
    iter 129 1082083536658 = 1 ∧ iter 232 9738751829921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082083536658 ↔ P 9738751829921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1082083536658 ≠ iter k 9738751829921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3583: u = 409824419 + 3583*452984832 = 1623454477475, B = 935109779025682, arrivals 302/302. -/
theorem cell28_arrivals :
    iter 302 935109779025682 = 1 ∧ iter 302 8415988011231137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935109779025682 ↔ P 8415988011231137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 221, value 498638. -/
theorem cell28_meet : iter 221 935109779025682 = iter 221 8415988011231137 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3583: [3, 5, 9, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33027346 ≠ iter k 297246113 ∧
    iter k 132085522 ≠ iter k 1188769697 ∧
    iter k 2113728274 ≠ iter k 19023554465 ∧
    iter k 8454041362 ≠ iter k 76086372257 ∧
    iter k 16910937874 ≠ iter k 152198440865 ∧
    iter k 67633442578 ≠ iter k 608700983201 ∧
    iter k 270523461394 ≠ iter k 2434711152545 ∧
    iter k 1082083536658 ≠ iter k 9738751829921 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3583
