set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4197.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4197, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4197 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4197.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4197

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










/-- Cell 0 at j = 4197: u = 0 + 4197*2 = 8394, B = 4835026, arrivals 100/81. -/
theorem cell0_arrivals :
    iter 100 4835026 = 1 ∧ iter 81 43515233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4835026 ↔ P 43515233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4835026 ≠ iter k 43515233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4197: u = 1 + 4197*4 = 16789, B = 9670546, arrivals 136/193. -/
theorem cell1_arrivals :
    iter 136 9670546 = 1 ∧ iter 193 87034913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9670546 ↔ P 87034913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9670546 ≠ iter k 87034913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4197: u = 7 + 4197*8 = 33583, B = 19343890, arrivals 137/137. -/
theorem cell2_arrivals :
    iter 137 19343890 = 1 ∧ iter 137 174095009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19343890 ↔ P 174095009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 68, value 88535. -/
theorem cell2_meet : iter 68 19343890 = iter 68 174095009 := by
  decide +kernel
/-- Cell 3 at j = 4197: u = 11 + 4197*16 = 67163, B = 38685970, arrivals 100/157. -/
theorem cell3_arrivals :
    iter 100 38685970 = 1 ∧ iter 157 348173729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38685970 ↔ P 348173729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38685970 ≠ iter k 348173729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4197: u = 19 + 4197*32 = 134323, B = 77370130, arrivals 139/166. -/
theorem cell4_arrivals :
    iter 139 77370130 = 1 ∧ iter 166 696331169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77370130 ↔ P 696331169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77370130 ≠ iter k 696331169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4197: u = 3 + 4197*64 = 268611, B = 154720018, arrivals 105/140. -/
theorem cell5_arrivals :
    iter 105 154720018 = 1 ∧ iter 140 1392480161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154720018 ↔ P 1392480161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 154720018 ≠ iter k 1392480161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4197: u = 99 + 4197*128 = 537315, B = 309493522, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 309493522 = 1 ∧ iter 141 2785441697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309493522 ↔ P 2785441697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 101. -/
theorem cell6_meet : iter 123 309493522 = iter 123 2785441697 := by
  decide +kernel
/-- Cell 7 at j = 4197: u = 35 + 4197*256 = 1074467, B = 618893074, arrivals 142/88. -/
theorem cell7_arrivals :
    iter 142 618893074 = 1 ∧ iter 88 5570037665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618893074 ↔ P 5570037665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 141, value 2. -/
theorem cell7_meet : iter 141 618893074 = iter 141 5570037665 := by
  decide +kernel
/-- Cell 8 at j = 4197: u = 419 + 4197*512 = 2149283, B = 1237987090, arrivals 162/143. -/
theorem cell8_arrivals :
    iter 162 1237987090 = 1 ∧ iter 143 11141883809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237987090 ↔ P 11141883809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1237987090 ≠ iter k 11141883809 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4197: u = 675 + 4197*1024 = 4298403, B = 2475880210, arrivals 228/228. -/
theorem cell9_arrivals :
    iter 228 2475880210 = 1 ∧ iter 228 22282921889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2475880210 ↔ P 22282921889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 58820141. -/
theorem cell9_meet : iter 26 2475880210 = iter 26 22282921889 := by
  decide +kernel
/-- Cell 10 at j = 4197: u = 163 + 4197*2048 = 8595619, B = 4951076626, arrivals 229/110. -/
theorem cell10_arrivals :
    iter 229 4951076626 = 1 ∧ iter 110 44559689633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4951076626 ↔ P 44559689633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4951076626 ≠ iter k 44559689633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4197: u = 1187 + 4197*4096 = 17192099, B = 9902649106, arrivals 146/203. -/
theorem cell11_arrivals :
    iter 146 9902649106 = 1 ∧ iter 203 89123841953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9902649106 ↔ P 89123841953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9902649106 ≠ iter k 89123841953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4197: u = 7331 + 4197*8192 = 34389155, B = 19808153362, arrivals 147/147. -/
theorem cell12_arrivals :
    iter 147 19808153362 = 1 ∧ iter 147 178273380257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19808153362 ↔ P 178273380257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 74702. -/
theorem cell12_meet : iter 83 19808153362 = iter 83 178273380257 := by
  decide +kernel
/-- Cell 13 at j = 4197: u = 3235 + 4197*16384 = 68766883, B = 39609724690, arrivals 148/205. -/
theorem cell13_arrivals :
    iter 148 39609724690 = 1 ∧ iter 205 356487522209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39609724690 ↔ P 356487522209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39609724690 ≠ iter k 356487522209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4197: u = 11427 + 4197*32768 = 137538723, B = 79222304530, arrivals 233/114. -/
theorem cell14_arrivals :
    iter 233 79222304530 = 1 ∧ iter 114 713000740769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79222304530 ↔ P 713000740769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 79222304530 ≠ iter k 713000740769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4197: u = 27811 + 4197*131072 = 550136995, B = 316878909202, arrivals 116/189. -/
theorem cell16_arrivals :
    iter 116 316878909202 = 1 ∧ iter 189 2851910182817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316878909202 ↔ P 2851910182817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 316878909202 ≠ iter k 2851910182817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4197: u = 224419 + 4197*262144 = 1100442787, B = 633855045394, arrivals 152/301. -/
theorem cell17_arrivals :
    iter 152 633855045394 = 1 ∧ iter 301 5704695408545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633855045394 ↔ P 5704695408545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 633855045394 ≠ iter k 5704695408545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4197: u = 93347 + 4197*524288 = 2200530083, B = 1267505327890, arrivals 99/210. -/
theorem cell18_arrivals :
    iter 99 1267505327890 = 1 ∧ iter 210 11407547951009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1267505327890 ↔ P 11407547951009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1267505327890 ≠ iter k 11407547951009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4197: u = 409824419 + 4197*452984832 = 1901587164323, B = 1095314206650130, arrivals 261/223. -/
theorem cell28_arrivals :
    iter 261 1095314206650130 = 1 ∧ iter 223 9857827859851169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095314206650130 ↔ P 9857827859851169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 1095314206650130 = iter 260 9857827859851169 := by
  decide +kernel
/-- The 13 opposite-parity cells at j = 4197: [0, 1, 3, 4, 5, 8, 10, 11, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4835026 ≠ iter k 43515233 ∧
    iter k 9670546 ≠ iter k 87034913 ∧
    iter k 38685970 ≠ iter k 348173729 ∧
    iter k 77370130 ≠ iter k 696331169 ∧
    iter k 154720018 ≠ iter k 1392480161 ∧
    iter k 1237987090 ≠ iter k 11141883809 ∧
    iter k 4951076626 ≠ iter k 44559689633 ∧
    iter k 9902649106 ≠ iter k 89123841953 ∧
    iter k 39609724690 ≠ iter k 356487522209 ∧
    iter k 79222304530 ≠ iter k 713000740769 ∧
    iter k 316878909202 ≠ iter k 2851910182817 ∧
    iter k 633855045394 ≠ iter k 5704695408545 ∧
    iter k 1267505327890 ≠ iter k 11407547951009 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4197
