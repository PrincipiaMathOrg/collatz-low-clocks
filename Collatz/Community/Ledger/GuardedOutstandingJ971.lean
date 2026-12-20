set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 971.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 971, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 971 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 971.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ971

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










/-- Cell 0 at j = 971: u = 0 + 971*2 = 1942, B = 1118674, arrivals 182/106. -/
theorem cell0_arrivals :
    iter 182 1118674 = 1 ∧ iter 106 10068065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118674 ↔ P 10068065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 181, value 2. -/
theorem cell0_meet : iter 181 1118674 = iter 181 10068065 := by
  decide +kernel
/-- Cell 1 at j = 971: u = 1 + 971*4 = 3885, B = 2237842, arrivals 99/80. -/
theorem cell1_arrivals :
    iter 99 2237842 = 1 ∧ iter 80 20140577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2237842 ↔ P 20140577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2237842 ≠ iter k 20140577 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 971: u = 7 + 971*8 = 7775, B = 4478482, arrivals 100/81. -/
theorem cell2_arrivals :
    iter 100 4478482 = 1 ∧ iter 81 40306337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4478482 ↔ P 40306337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4478482 ≠ iter k 40306337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 971: u = 11 + 971*16 = 15547, B = 8955154, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 8955154 = 1 ∧ iter 109 80596385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8955154 ↔ P 80596385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 86, value 344. -/
theorem cell3_meet : iter 86 8955154 = iter 86 80596385 := by
  decide +kernel
/-- Cell 4 at j = 971: u = 19 + 971*32 = 31091, B = 17908498, arrivals 83/102. -/
theorem cell4_arrivals :
    iter 83 17908498 = 1 ∧ iter 102 161176481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17908498 ↔ P 161176481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17908498 ≠ iter k 161176481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 971: u = 3 + 971*64 = 62147, B = 35796754, arrivals 252/252. -/
theorem cell5_arrivals :
    iter 252 35796754 = 1 ∧ iter 252 322170785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35796754 ↔ P 322170785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 956738. -/
theorem cell5_meet : iter 29 35796754 = iter 29 322170785 := by
  decide +kernel
/-- Cell 6 at j = 971: u = 99 + 971*128 = 124387, B = 71646994, arrivals 142/85. -/
theorem cell6_arrivals :
    iter 142 71646994 = 1 ∧ iter 85 644822945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71646994 ↔ P 644822945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 71646994 ≠ iter k 644822945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 971: u = 35 + 971*256 = 248611, B = 143200018, arrivals 86/189. -/
theorem cell7_arrivals :
    iter 86 143200018 = 1 ∧ iter 189 1288800161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143200018 ↔ P 1288800161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 143200018 ≠ iter k 1288800161 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 971: u = 419 + 971*512 = 497571, B = 286600978, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 286600978 = 1 ∧ iter 144 2579408801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286600978 ↔ P 2579408801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 117, value 5924. -/
theorem cell8_meet : iter 117 286600978 = iter 117 2579408801 := by
  decide +kernel
/-- Cell 9 at j = 971: u = 675 + 971*1024 = 994979, B = 573107986, arrivals 126/134. -/
theorem cell9_arrivals :
    iter 126 573107986 = 1 ∧ iter 134 5157971873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573107986 ↔ P 5157971873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 2. -/
theorem cell9_meet : iter 133 573107986 = iter 133 5157971873 := by
  decide +kernel
/-- Cell 10 at j = 971: u = 163 + 971*2048 = 1988771, B = 1145532178, arrivals 89/116. -/
theorem cell10_arrivals :
    iter 89 1145532178 = 1 ∧ iter 116 10309789601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145532178 ↔ P 10309789601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1145532178 ≠ iter k 10309789601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 971: u = 1187 + 971*4096 = 3978403, B = 2291560210, arrivals 193/155. -/
theorem cell11_arrivals :
    iter 193 2291560210 = 1 ∧ iter 155 20624041889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2291560210 ↔ P 20624041889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 2291560210 = iter 192 20624041889 := by
  decide +kernel
/-- Cell 12 at j = 971: u = 7331 + 971*8192 = 7961763, B = 4585975570, arrivals 175/118. -/
theorem cell12_arrivals :
    iter 175 4585975570 = 1 ∧ iter 118 41273780129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4585975570 ↔ P 41273780129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4585975570 ≠ iter k 41273780129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 971: u = 3235 + 971*16384 = 15912099, B = 9165369106, arrivals 92/122. -/
theorem cell13_arrivals :
    iter 92 9165369106 = 1 ∧ iter 122 82488321953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9165369106 ↔ P 82488321953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 121, value 2. -/
theorem cell13_meet : iter 121 9165369106 = iter 121 82488321953 := by
  decide +kernel
/-- Cell 14 at j = 971: u = 11427 + 971*32768 = 31829155, B = 18333593362, arrivals 196/513. -/
theorem cell14_arrivals :
    iter 196 18333593362 = 1 ∧ iter 513 165002340257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18333593362 ↔ P 165002340257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18333593362 ≠ iter k 165002340257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 971: u = 27811 + 971*131072 = 127298723, B = 73324064530, arrivals 122/198. -/
theorem cell16_arrivals :
    iter 122 73324064530 = 1 ∧ iter 198 659916580769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73324064530 ↔ P 659916580769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 73324064530 = iter 197 659916580769 := by
  decide +kernel
/-- Cell 17 at j = 971: u = 224419 + 971*262144 = 254766243, B = 146745356050, arrivals 115/142. -/
theorem cell17_arrivals :
    iter 115 146745356050 = 1 ∧ iter 142 1320708204449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146745356050 ↔ P 1320708204449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 146745356050 ≠ iter k 1320708204449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 971: u = 93347 + 971*524288 = 509176995, B = 293285949202, arrivals 238/238. -/
theorem cell18_arrivals :
    iter 238 293285949202 = 1 ∧ iter 238 2639573542817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293285949202 ↔ P 2639573542817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 134, value 33716. -/
theorem cell18_meet : iter 134 293285949202 = iter 134 2639573542817 := by
  decide +kernel
/-- Cell 28 at j = 971: u = 409824419 + 971*452984832 = 440258096291, B = 253588663463698, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 253588663463698 = 1 ∧ iter 159 2282297971173281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253588663463698 ↔ P 2282297971173281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 707599901. -/
theorem cell28_meet : iter 66 253588663463698 = iter 66 2282297971173281 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 971: [1, 2, 4, 6, 7, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2237842 ≠ iter k 20140577 ∧
    iter k 4478482 ≠ iter k 40306337 ∧
    iter k 17908498 ≠ iter k 161176481 ∧
    iter k 71646994 ≠ iter k 644822945 ∧
    iter k 143200018 ≠ iter k 1288800161 ∧
    iter k 1145532178 ≠ iter k 10309789601 ∧
    iter k 4585975570 ≠ iter k 41273780129 ∧
    iter k 18333593362 ≠ iter k 165002340257 ∧
    iter k 146745356050 ≠ iter k 1320708204449 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ971
