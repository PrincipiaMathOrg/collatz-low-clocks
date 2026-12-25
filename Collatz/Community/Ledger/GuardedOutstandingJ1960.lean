set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1960.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1960, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1960 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1960.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1960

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










/-- Cell 0 at j = 1960: u = 0 + 1960*2 = 3920, B = 2258002, arrivals 164/91. -/
theorem cell0_arrivals :
    iter 164 2258002 = 1 ∧ iter 91 20322017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2258002 ↔ P 20322017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2258002 ≠ iter k 20322017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1960: u = 1 + 1960*4 = 7841, B = 4516498, arrivals 127/165. -/
theorem cell1_arrivals :
    iter 127 4516498 = 1 ∧ iter 165 40648481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4516498 ↔ P 40648481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 164, value 2. -/
theorem cell1_meet : iter 164 4516498 = iter 164 40648481 := by
  decide +kernel
/-- Cell 2 at j = 1960: u = 7 + 1960*8 = 15687, B = 9035794, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 9035794 = 1 ∧ iter 101 81322145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9035794 ↔ P 81322145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 25, value 143111. -/
theorem cell2_meet : iter 25 9035794 = iter 25 81322145 := by
  decide +kernel
/-- Cell 3 at j = 1960: u = 11 + 1960*16 = 31371, B = 18069778, arrivals 110/83. -/
theorem cell3_arrivals :
    iter 110 18069778 = 1 ∧ iter 83 162628001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18069778 ↔ P 162628001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18069778 ≠ iter k 162628001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1960: u = 19 + 1960*32 = 62739, B = 36137746, arrivals 176/130. -/
theorem cell4_arrivals :
    iter 176 36137746 = 1 ∧ iter 130 325239713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36137746 ↔ P 325239713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 175, value 2. -/
theorem cell4_meet : iter 175 36137746 = iter 175 325239713 := by
  decide +kernel
/-- Cell 5 at j = 1960: u = 3 + 1960*64 = 125443, B = 72255250, arrivals 234/161. -/
theorem cell5_arrivals :
    iter 234 72255250 = 1 ∧ iter 161 650297249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72255250 ↔ P 650297249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72255250 ≠ iter k 650297249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1960: u = 99 + 1960*128 = 250979, B = 144563986, arrivals 181/113. -/
theorem cell6_arrivals :
    iter 181 144563986 = 1 ∧ iter 113 1301075873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144563986 ↔ P 1301075873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 144563986 = iter 180 1301075873 := by
  decide +kernel
/-- Cell 7 at j = 1960: u = 35 + 1960*256 = 501795, B = 289034002, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 289034002 = 1 ∧ iter 163 2601306017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289034002 ↔ P 2601306017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28936037. -/
theorem cell7_meet : iter 16 289034002 = iter 16 2601306017 := by
  decide +kernel
/-- Cell 8 at j = 1960: u = 419 + 1960*512 = 1003939, B = 578268946, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 578268946 = 1 ∧ iter 107 5204420513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578268946 ↔ P 5204420513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 43419143. -/
theorem cell8_meet : iter 18 578268946 = iter 18 5204420513 := by
  decide +kernel
/-- Cell 9 at j = 1960: u = 675 + 1960*1024 = 2007715, B = 1156443922, arrivals 181/181. -/
theorem cell9_arrivals :
    iter 181 1156443922 = 1 ∧ iter 181 10407995297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156443922 ↔ P 10407995297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 123632750. -/
theorem cell9_meet : iter 27 1156443922 = iter 27 10407995297 := by
  decide +kernel
/-- Cell 10 at j = 1960: u = 163 + 1960*2048 = 4014243, B = 2312204050, arrivals 174/147. -/
theorem cell10_arrivals :
    iter 174 2312204050 = 1 ∧ iter 147 20809836449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2312204050 ↔ P 20809836449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2312204050 ≠ iter k 20809836449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1960: u = 1187 + 1960*4096 = 8029347, B = 4624903954, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 4624903954 = 1 ∧ iter 118 41624135585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4624903954 ↔ P 41624135585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 27468767. -/
theorem cell11_meet : iter 28 4624903954 = iter 28 41624135585 := by
  decide +kernel
/-- Cell 12 at j = 1960: u = 7331 + 1960*8192 = 16063651, B = 9252663058, arrivals 111/119. -/
theorem cell12_arrivals :
    iter 111 9252663058 = 1 ∧ iter 119 83273967521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9252663058 ↔ P 83273967521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 118, value 2. -/
theorem cell12_meet : iter 118 9252663058 = iter 118 83273967521 := by
  decide +kernel
/-- Cell 13 at j = 1960: u = 3235 + 1960*16384 = 32115875, B = 18498744082, arrivals 196/280. -/
theorem cell13_arrivals :
    iter 196 18498744082 = 1 ∧ iter 280 166488696737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18498744082 ↔ P 166488696737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 279, value 2. -/
theorem cell13_meet : iter 279 18498744082 = iter 279 166488696737 := by
  decide +kernel
/-- Cell 14 at j = 1960: u = 11427 + 1960*32768 = 64236707, B = 37000343314, arrivals 132/170. -/
theorem cell14_arrivals :
    iter 132 37000343314 = 1 ∧ iter 170 333003089825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37000343314 ↔ P 333003089825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 37000343314 = iter 169 333003089825 := by
  decide +kernel
/-- Cell 16 at j = 1960: u = 27811 + 1960*131072 = 256928931, B = 147991064338, arrivals 180/191. -/
theorem cell16_arrivals :
    iter 180 147991064338 = 1 ∧ iter 191 1331919579041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147991064338 ↔ P 1331919579041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 147991064338 ≠ iter k 1331919579041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1960: u = 224419 + 1960*262144 = 514026659, B = 296079355666, arrivals 162/189. -/
theorem cell17_arrivals :
    iter 162 296079355666 = 1 ∧ iter 189 2664714200993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296079355666 ↔ P 2664714200993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 296079355666 ≠ iter k 2664714200993 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1960: u = 93347 + 1960*524288 = 1027697827, B = 591953948434, arrivals 125/201. -/
theorem cell18_arrivals :
    iter 125 591953948434 = 1 ∧ iter 201 5327585535905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591953948434 ↔ P 5327585535905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 591953948434 = iter 200 5327585535905 := by
  decide +kernel
/-- Cell 28 at j = 1960: u = 409824419 + 1960*452984832 = 888260095139, B = 511637814800146, arrivals 214/355. -/
theorem cell28_arrivals :
    iter 214 511637814800146 = 1 ∧ iter 355 4604740333201313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511637814800146 ↔ P 4604740333201313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 511637814800146 ≠ iter k 4604740333201313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1960: [0, 3, 5, 10, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2258002 ≠ iter k 20322017 ∧
    iter k 18069778 ≠ iter k 162628001 ∧
    iter k 72255250 ≠ iter k 650297249 ∧
    iter k 2312204050 ≠ iter k 20809836449 ∧
    iter k 147991064338 ≠ iter k 1331919579041 ∧
    iter k 296079355666 ≠ iter k 2664714200993 ∧
    iter k 511637814800146 ≠ iter k 4604740333201313 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1960
