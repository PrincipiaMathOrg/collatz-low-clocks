set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3405.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3405, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3405 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3405.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3405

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










/-- Cell 0 at j = 3405: u = 0 + 3405*2 = 6810, B = 3922642, arrivals 122/68. -/
theorem cell0_arrivals :
    iter 122 3922642 = 1 ∧ iter 68 35303777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3922642 ↔ P 35303777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3922642 = iter 121 35303777 := by
  decide +kernel
/-- Cell 1 at j = 3405: u = 1 + 3405*4 = 13621, B = 7845778, arrivals 123/169. -/
theorem cell1_arrivals :
    iter 123 7845778 = 1 ∧ iter 169 70612001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7845778 ↔ P 70612001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 7845778 = iter 168 70612001 := by
  decide +kernel
/-- Cell 2 at j = 3405: u = 7 + 3405*8 = 27247, B = 15694354, arrivals 59/105. -/
theorem cell2_arrivals :
    iter 59 15694354 = 1 ∧ iter 105 141249185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15694354 ↔ P 141249185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 15694354 = iter 104 141249185 := by
  decide +kernel
/-- Cell 3 at j = 3405: u = 11 + 3405*16 = 54491, B = 31386898, arrivals 125/133. -/
theorem cell3_arrivals :
    iter 125 31386898 = 1 ∧ iter 133 282482081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31386898 ↔ P 282482081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 31386898 = iter 132 282482081 := by
  decide +kernel
/-- Cell 4 at j = 3405: u = 19 + 3405*32 = 108979, B = 62771986, arrivals 145/172. -/
theorem cell4_arrivals :
    iter 145 62771986 = 1 ∧ iter 172 564947873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62771986 ↔ P 564947873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62771986 ≠ iter k 564947873 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3405: u = 3 + 3405*64 = 217923, B = 125523730, arrivals 135/203. -/
theorem cell5_arrivals :
    iter 135 125523730 = 1 ∧ iter 203 1129713569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125523730 ↔ P 1129713569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 202, value 2. -/
theorem cell5_meet : iter 202 125523730 = iter 202 1129713569 := by
  decide +kernel
/-- Cell 6 at j = 3405: u = 99 + 3405*128 = 435939, B = 251100946, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 251100946 = 1 ∧ iter 136 2259908513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251100946 ↔ P 2259908513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 33975227. -/
theorem cell6_meet : iter 33 251100946 = iter 33 2259908513 := by
  decide +kernel
/-- Cell 7 at j = 3405: u = 35 + 3405*256 = 871715, B = 502107922, arrivals 110/129. -/
theorem cell7_arrivals :
    iter 110 502107922 = 1 ∧ iter 129 4518971297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502107922 ↔ P 4518971297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 502107922 ≠ iter k 4518971297 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3405: u = 419 + 3405*512 = 1743779, B = 1004416786, arrivals 130/111. -/
theorem cell8_arrivals :
    iter 130 1004416786 = 1 ∧ iter 111 9039751073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004416786 ↔ P 9039751073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1004416786 ≠ iter k 9039751073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3405: u = 675 + 3405*1024 = 3487395, B = 2008739602, arrivals 139/150. -/
theorem cell9_arrivals :
    iter 139 2008739602 = 1 ∧ iter 150 18078656417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2008739602 ↔ P 18078656417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2008739602 ≠ iter k 18078656417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3405: u = 163 + 3405*2048 = 6973603, B = 4016795410, arrivals 189/113. -/
theorem cell10_arrivals :
    iter 189 4016795410 = 1 ∧ iter 113 36151158689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4016795410 ↔ P 36151158689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 4016795410 = iter 188 36151158689 := by
  decide +kernel
/-- Cell 11 at j = 3405: u = 1187 + 3405*4096 = 13948067, B = 8034086674, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 8034086674 = 1 ∧ iter 179 72306780065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8034086674 ↔ P 72306780065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 1973. -/
theorem cell11_meet : iter 144 8034086674 = iter 144 72306780065 := by
  decide +kernel
/-- Cell 12 at j = 3405: u = 7331 + 3405*8192 = 27901091, B = 16071028498, arrivals 142/191. -/
theorem cell12_arrivals :
    iter 142 16071028498 = 1 ∧ iter 191 144639256481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16071028498 ↔ P 144639256481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16071028498 ≠ iter k 144639256481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3405: u = 3235 + 3405*16384 = 55790755, B = 32135474962, arrivals 81/211. -/
theorem cell13_arrivals :
    iter 81 32135474962 = 1 ∧ iter 211 289219274657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32135474962 ↔ P 289219274657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 32135474962 = iter 210 289219274657 := by
  decide +kernel
/-- Cell 14 at j = 3405: u = 11427 + 3405*32768 = 111586467, B = 64273805074, arrivals 120/136. -/
theorem cell14_arrivals :
    iter 120 64273805074 = 1 ∧ iter 136 578464245665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64273805074 ↔ P 578464245665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 135, value 2. -/
theorem cell14_meet : iter 135 64273805074 = iter 135 578464245665 := by
  decide +kernel
/-- Cell 16 at j = 3405: u = 27811 + 3405*131072 = 446327971, B = 257084911378, arrivals 146/119. -/
theorem cell16_arrivals :
    iter 146 257084911378 = 1 ∧ iter 119 2313764202401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257084911378 ↔ P 2313764202401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 257084911378 ≠ iter k 2313764202401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3405: u = 224419 + 3405*262144 = 892824739, B = 514267049746, arrivals 123/120. -/
theorem cell17_arrivals :
    iter 123 514267049746 = 1 ∧ iter 120 4628403447713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514267049746 ↔ P 4628403447713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 514267049746 ≠ iter k 4628403447713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3405: u = 93347 + 3405*524288 = 1785293987, B = 1028329336594, arrivals 121/186. -/
theorem cell18_arrivals :
    iter 121 1028329336594 = 1 ∧ iter 186 9254964029345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028329336594 ↔ P 9254964029345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1028329336594 ≠ iter k 9254964029345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3405: u = 409824419 + 3405*452984832 = 1542823177379, B = 888666150170386, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 888666150170386 = 1 ∧ iter 240 7997995351533473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888666150170386 ↔ P 7997995351533473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 99, value 335513927. -/
theorem cell28_meet : iter 99 888666150170386 = iter 99 7997995351533473 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3405: [4, 7, 8, 9, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 62771986 ≠ iter k 564947873 ∧
    iter k 502107922 ≠ iter k 4518971297 ∧
    iter k 1004416786 ≠ iter k 9039751073 ∧
    iter k 2008739602 ≠ iter k 18078656417 ∧
    iter k 16071028498 ≠ iter k 144639256481 ∧
    iter k 257084911378 ≠ iter k 2313764202401 ∧
    iter k 514267049746 ≠ iter k 4628403447713 ∧
    iter k 1028329336594 ≠ iter k 9254964029345 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3405
