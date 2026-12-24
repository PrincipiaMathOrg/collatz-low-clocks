set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2445.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2445, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2445 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2445.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2445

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










/-- Cell 0 at j = 2445: u = 0 + 2445*2 = 4890, B = 2816722, arrivals 112/131. -/
theorem cell0_arrivals :
    iter 112 2816722 = 1 ∧ iter 131 25350497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2816722 ↔ P 25350497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2816722 ≠ iter k 25350497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2445: u = 1 + 2445*4 = 9781, B = 5633938, arrivals 121/159. -/
theorem cell1_arrivals :
    iter 121 5633938 = 1 ∧ iter 159 50705441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5633938 ↔ P 50705441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 5633938 = iter 158 50705441 := by
  decide +kernel
/-- Cell 2 at j = 2445: u = 7 + 2445*8 = 19567, B = 11270674, arrivals 122/106. -/
theorem cell2_arrivals :
    iter 122 11270674 = 1 ∧ iter 106 101436065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11270674 ↔ P 101436065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11270674 = iter 121 101436065 := by
  decide +kernel
/-- Cell 3 at j = 2445: u = 11 + 2445*16 = 39131, B = 22539538, arrivals 77/77. -/
theorem cell3_arrivals :
    iter 77 22539538 = 1 ∧ iter 77 202855841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22539538 ↔ P 202855841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 401609. -/
theorem cell3_meet : iter 28 22539538 = iter 28 202855841 := by
  decide +kernel
/-- Cell 4 at j = 2445: u = 19 + 2445*32 = 78259, B = 45077266, arrivals 92/189. -/
theorem cell4_arrivals :
    iter 92 45077266 = 1 ∧ iter 189 405695393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45077266 ↔ P 405695393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45077266 ≠ iter k 405695393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2445: u = 3 + 2445*64 = 156483, B = 90134290, arrivals 163/109. -/
theorem cell5_arrivals :
    iter 163 90134290 = 1 ∧ iter 109 811208609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90134290 ↔ P 811208609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 90134290 = iter 162 811208609 := by
  decide +kernel
/-- Cell 6 at j = 2445: u = 99 + 2445*128 = 313059, B = 180322066, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 180322066 = 1 ∧ iter 126 1622898593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180322066 ↔ P 1622898593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 6425939. -/
theorem cell6_meet : iter 27 180322066 = iter 27 1622898593 := by
  decide +kernel
/-- Cell 7 at j = 2445: u = 35 + 2445*256 = 625955, B = 360550162, arrivals 138/165. -/
theorem cell7_arrivals :
    iter 138 360550162 = 1 ∧ iter 165 3244951457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360550162 ↔ P 3244951457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 360550162 ≠ iter k 3244951457 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2445: u = 419 + 2445*512 = 1252259, B = 721301266, arrivals 120/96. -/
theorem cell8_arrivals :
    iter 120 721301266 = 1 ∧ iter 96 6491711393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721301266 ↔ P 6491711393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 119, value 2. -/
theorem cell8_meet : iter 119 721301266 = iter 119 6491711393 := by
  decide +kernel
/-- Cell 9 at j = 2445: u = 675 + 2445*1024 = 2504355, B = 1442508562, arrivals 97/97. -/
theorem cell9_arrivals :
    iter 97 1442508562 = 1 ∧ iter 97 12982577057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1442508562 ↔ P 12982577057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 171740. -/
theorem cell9_meet : iter 59 1442508562 = iter 59 12982577057 := by
  decide +kernel
/-- Cell 10 at j = 2445: u = 163 + 2445*2048 = 5007523, B = 2884333330, arrivals 98/98. -/
theorem cell10_arrivals :
    iter 98 2884333330 = 1 ∧ iter 98 25958999969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2884333330 ↔ P 25958999969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 76, value 17192. -/
theorem cell10_meet : iter 76 2884333330 = iter 76 25958999969 := by
  decide +kernel
/-- Cell 11 at j = 2445: u = 1187 + 2445*4096 = 10015907, B = 5769162514, arrivals 115/153. -/
theorem cell11_arrivals :
    iter 115 5769162514 = 1 ∧ iter 153 51922462625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5769162514 ↔ P 51922462625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 2. -/
theorem cell11_meet : iter 152 5769162514 = iter 152 51922462625 := by
  decide +kernel
/-- Cell 12 at j = 2445: u = 7331 + 2445*8192 = 20036771, B = 11541180178, arrivals 124/124. -/
theorem cell12_arrivals :
    iter 124 11541180178 = 1 ∧ iter 124 103870621601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11541180178 ↔ P 103870621601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 29018. -/
theorem cell12_meet : iter 82 11541180178 = iter 82 103870621601 := by
  decide +kernel
/-- Cell 13 at j = 2445: u = 3235 + 2445*16384 = 40062115, B = 23075778322, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 23075778322 = 1 ∧ iter 144 207682004897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23075778322 ↔ P 207682004897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 398. -/
theorem cell13_meet : iter 67 23075778322 = iter 67 207682004897 := by
  decide +kernel
/-- Cell 14 at j = 2445: u = 11427 + 2445*32768 = 80129187, B = 46154411794, arrivals 156/191. -/
theorem cell14_arrivals :
    iter 156 46154411794 = 1 ∧ iter 191 415389706145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46154411794 ↔ P 415389706145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46154411794 ≠ iter k 415389706145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2445: u = 27811 + 2445*131072 = 320498851, B = 184607338258, arrivals 204/204. -/
theorem cell16_arrivals :
    iter 204 184607338258 = 1 ∧ iter 204 1661466044321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184607338258 ↔ P 1661466044321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 222531077. -/
theorem cell16_meet : iter 62 184607338258 = iter 62 1661466044321 := by
  decide +kernel
/-- Cell 17 at j = 2445: u = 224419 + 2445*262144 = 641166499, B = 369311903506, arrivals 213/175. -/
theorem cell17_arrivals :
    iter 213 369311903506 = 1 ∧ iter 175 3323807131553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369311903506 ↔ P 3323807131553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 369311903506 = iter 212 3323807131553 := by
  decide +kernel
/-- Cell 18 at j = 2445: u = 93347 + 2445*524288 = 1281977507, B = 738419044114, arrivals 106/203. -/
theorem cell18_arrivals :
    iter 106 738419044114 = 1 ∧ iter 203 6645771397025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738419044114 ↔ P 6645771397025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 738419044114 ≠ iter k 6645771397025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2445: u = 409824419 + 2445*452984832 = 1107957738659, B = 638183657467666, arrivals 135/192. -/
theorem cell28_arrivals :
    iter 135 638183657467666 = 1 ∧ iter 192 5743652917208993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638183657467666 ↔ P 5743652917208993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 638183657467666 ≠ iter k 5743652917208993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2445: [0, 4, 7, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2816722 ≠ iter k 25350497 ∧
    iter k 45077266 ≠ iter k 405695393 ∧
    iter k 360550162 ≠ iter k 3244951457 ∧
    iter k 46154411794 ≠ iter k 415389706145 ∧
    iter k 738419044114 ≠ iter k 6645771397025 ∧
    iter k 638183657467666 ≠ iter k 5743652917208993 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2445
