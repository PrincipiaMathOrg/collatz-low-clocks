set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 873.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 873, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 873 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 873.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ873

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










/-- Cell 0 at j = 873: u = 0 + 873*2 = 1746, B = 1005778, arrivals 147/93. -/
theorem cell0_arrivals :
    iter 147 1005778 = 1 ∧ iter 93 9052001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005778 ↔ P 9052001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 1005778 = iter 146 9052001 := by
  decide +kernel
/-- Cell 1 at j = 873: u = 1 + 873*4 = 3493, B = 2012050, arrivals 91/159. -/
theorem cell1_arrivals :
    iter 91 2012050 = 1 ∧ iter 159 18108449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2012050 ↔ P 18108449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 2012050 = iter 158 18108449 := by
  decide +kernel
/-- Cell 2 at j = 873: u = 7 + 873*8 = 6991, B = 4026898, arrivals 68/65. -/
theorem cell2_arrivals :
    iter 68 4026898 = 1 ∧ iter 65 36242081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4026898 ↔ P 36242081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4026898 ≠ iter k 36242081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 873: u = 11 + 873*16 = 13979, B = 8051986, arrivals 112/112. -/
theorem cell3_arrivals :
    iter 112 8051986 = 1 ∧ iter 112 72467873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8051986 ↔ P 72467873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 55280. -/
theorem cell3_meet : iter 69 8051986 = iter 69 72467873 := by
  decide +kernel
/-- Cell 4 at j = 873: u = 19 + 873*32 = 27955, B = 16102162, arrivals 67/208. -/
theorem cell4_arrivals :
    iter 67 16102162 = 1 ∧ iter 208 144919457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16102162 ↔ P 144919457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16102162 ≠ iter k 144919457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 873: u = 3 + 873*64 = 55875, B = 32184082, arrivals 190/190. -/
theorem cell5_arrivals :
    iter 190 32184082 = 1 ∧ iter 190 289656737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32184082 ↔ P 289656737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 2492. -/
theorem cell5_meet : iter 104 32184082 = iter 104 289656737 := by
  decide +kernel
/-- Cell 6 at j = 873: u = 99 + 873*128 = 111843, B = 64421650, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 64421650 = 1 ∧ iter 115 579794849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64421650 ↔ P 579794849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 36731576. -/
theorem cell6_meet : iter 23 64421650 = iter 23 579794849 := by
  decide +kernel
/-- Cell 7 at j = 873: u = 35 + 873*256 = 223523, B = 128749330, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 128749330 = 1 ∧ iter 119 1158743969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128749330 ↔ P 1158743969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 19334207. -/
theorem cell7_meet : iter 17 128749330 = iter 17 1158743969 := by
  decide +kernel
/-- Cell 8 at j = 873: u = 419 + 873*512 = 447395, B = 257699602, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 257699602 = 1 ∧ iter 128 2319296417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257699602 ↔ P 2319296417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 14511971. -/
theorem cell8_meet : iter 20 257699602 = iter 20 2319296417 := by
  decide +kernel
/-- Cell 9 at j = 873: u = 675 + 873*1024 = 894627, B = 515305234, arrivals 240/240. -/
theorem cell9_arrivals :
    iter 240 515305234 = 1 ∧ iter 240 4637747105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515305234 ↔ P 4637747105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 14509325. -/
theorem cell9_meet : iter 21 515305234 = iter 21 4637747105 := by
  decide +kernel
/-- Cell 10 at j = 873: u = 163 + 873*2048 = 1788067, B = 1029926674, arrivals 100/100. -/
theorem cell10_arrivals :
    iter 100 1029926674 = 1 ∧ iter 100 9269340065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029926674 ↔ P 9269340065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 37, value 322580. -/
theorem cell10_meet : iter 37 1029926674 = iter 37 9269340065 := by
  decide +kernel
/-- Cell 11 at j = 873: u = 1187 + 873*4096 = 3576995, B = 2060349202, arrivals 104/158. -/
theorem cell11_arrivals :
    iter 104 2060349202 = 1 ∧ iter 158 18543142817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2060349202 ↔ P 18543142817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 2. -/
theorem cell11_meet : iter 157 2060349202 = iter 157 18543142817 := by
  decide +kernel
/-- Cell 12 at j = 873: u = 7331 + 873*8192 = 7158947, B = 4123553554, arrivals 89/189. -/
theorem cell12_arrivals :
    iter 89 4123553554 = 1 ∧ iter 189 37111981985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4123553554 ↔ P 37111981985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 4123553554 = iter 188 37111981985 := by
  decide +kernel
/-- Cell 13 at j = 873: u = 3235 + 873*16384 = 14306467, B = 8240525074, arrivals 125/187. -/
theorem cell13_arrivals :
    iter 125 8240525074 = 1 ∧ iter 187 74164725665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8240525074 ↔ P 74164725665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 8240525074 = iter 186 74164725665 := by
  decide +kernel
/-- Cell 14 at j = 873: u = 11427 + 873*32768 = 28617891, B = 16483905298, arrivals 107/161. -/
theorem cell14_arrivals :
    iter 107 16483905298 = 1 ∧ iter 161 148355147681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16483905298 ↔ P 148355147681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 160, value 2. -/
theorem cell14_meet : iter 160 16483905298 = iter 160 148355147681 := by
  decide +kernel
/-- Cell 16 at j = 873: u = 27811 + 873*131072 = 114453667, B = 65925312274, arrivals 106/163. -/
theorem cell16_arrivals :
    iter 106 65925312274 = 1 ∧ iter 163 593327810465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65925312274 ↔ P 593327810465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 65925312274 ≠ iter k 593327810465 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 873: u = 224419 + 873*262144 = 229076131, B = 131947851538, arrivals 156/191. -/
theorem cell17_arrivals :
    iter 156 131947851538 = 1 ∧ iter 191 1187530663841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131947851538 ↔ P 1187530663841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 131947851538 ≠ iter k 1187530663841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 873: u = 93347 + 873*524288 = 457796771, B = 263690940178, arrivals 108/127. -/
theorem cell18_arrivals :
    iter 108 263690940178 = 1 ∧ iter 127 2373218461601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263690940178 ↔ P 2373218461601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 263690940178 ≠ iter k 2373218461601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 873: u = 409824419 + 873*452984832 = 395865582755, B = 228018575666962, arrivals 273/227. -/
theorem cell28_arrivals :
    iter 273 228018575666962 = 1 ∧ iter 227 2052167181002657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228018575666962 ↔ P 2052167181002657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 2. -/
theorem cell28_meet : iter 272 228018575666962 = iter 272 2052167181002657 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 873: [2, 4, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4026898 ≠ iter k 36242081 ∧
    iter k 16102162 ≠ iter k 144919457 ∧
    iter k 65925312274 ≠ iter k 593327810465 ∧
    iter k 131947851538 ≠ iter k 1187530663841 ∧
    iter k 263690940178 ≠ iter k 2373218461601 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ873
