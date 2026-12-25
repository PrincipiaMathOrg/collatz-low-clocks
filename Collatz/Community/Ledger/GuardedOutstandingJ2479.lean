set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2479.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2479, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2479 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2479.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2479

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










/-- Cell 0 at j = 2479: u = 0 + 2479*2 = 4958, B = 2855890, arrivals 158/101. -/
theorem cell0_arrivals :
    iter 158 2855890 = 1 ∧ iter 101 25703009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2855890 ↔ P 25703009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2855890 ≠ iter k 25703009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2479: u = 1 + 2479*4 = 9917, B = 5712274, arrivals 102/124. -/
theorem cell1_arrivals :
    iter 102 5712274 = 1 ∧ iter 124 51410465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5712274 ↔ P 51410465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 5712274 = iter 123 51410465 := by
  decide +kernel
/-- Cell 2 at j = 2479: u = 7 + 2479*8 = 19839, B = 11427346, arrivals 95/87. -/
theorem cell2_arrivals :
    iter 95 11427346 = 1 ∧ iter 87 102846113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11427346 ↔ P 102846113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 94, value 2. -/
theorem cell2_meet : iter 94 11427346 = iter 94 102846113 := by
  decide +kernel
/-- Cell 3 at j = 2479: u = 11 + 2479*16 = 39675, B = 22852882, arrivals 142/199. -/
theorem cell3_arrivals :
    iter 142 22852882 = 1 ∧ iter 199 205675937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22852882 ↔ P 205675937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22852882 ≠ iter k 205675937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2479: u = 19 + 2479*32 = 79347, B = 45703954, arrivals 200/89. -/
theorem cell4_arrivals :
    iter 200 45703954 = 1 ∧ iter 89 411335585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45703954 ↔ P 411335585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45703954 ≠ iter k 411335585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2479: u = 3 + 2479*64 = 158659, B = 91387666, arrivals 247/106. -/
theorem cell5_arrivals :
    iter 247 91387666 = 1 ∧ iter 106 822488993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91387666 ↔ P 822488993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 91387666 ≠ iter k 822488993 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2479: u = 99 + 2479*128 = 317411, B = 182828818, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 182828818 = 1 ∧ iter 145 1645459361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182828818 ↔ P 1645459361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 1832420. -/
theorem cell6_meet : iter 32 182828818 = iter 32 1645459361 := by
  decide +kernel
/-- Cell 7 at j = 2479: u = 35 + 2479*256 = 634659, B = 365563666, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 365563666 = 1 ∧ iter 130 3290072993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365563666 ↔ P 3290072993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 82344701. -/
theorem cell7_meet : iter 18 365563666 = iter 18 3290072993 := by
  decide +kernel
/-- Cell 8 at j = 2479: u = 419 + 2479*512 = 1269667, B = 731328274, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 731328274 = 1 ∧ iter 147 6581954465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731328274 ↔ P 6581954465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 687170. -/
theorem cell8_meet : iter 37 731328274 = iter 37 6581954465 := by
  decide +kernel
/-- Cell 9 at j = 2479: u = 675 + 2479*1024 = 2539171, B = 1462562578, arrivals 102/94. -/
theorem cell9_arrivals :
    iter 102 1462562578 = 1 ∧ iter 94 13163063201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1462562578 ↔ P 13163063201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 101, value 2. -/
theorem cell9_meet : iter 101 1462562578 = iter 101 13163063201 := by
  decide +kernel
/-- Cell 10 at j = 2479: u = 163 + 2479*2048 = 5077155, B = 2924441362, arrivals 111/111. -/
theorem cell10_arrivals :
    iter 111 2924441362 = 1 ∧ iter 111 26319972257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2924441362 ↔ P 26319972257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 692. -/
theorem cell10_meet : iter 87 2924441362 = iter 87 26319972257 := by
  decide +kernel
/-- Cell 11 at j = 2479: u = 1187 + 2479*4096 = 10155171, B = 5849378578, arrivals 104/150. -/
theorem cell11_arrivals :
    iter 104 5849378578 = 1 ∧ iter 150 52644407201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5849378578 ↔ P 52644407201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 5849378578 = iter 149 52644407201 := by
  decide +kernel
/-- Cell 12 at j = 2479: u = 7331 + 2479*8192 = 20315299, B = 11701612306, arrivals 151/208. -/
theorem cell12_arrivals :
    iter 151 11701612306 = 1 ∧ iter 208 105314510753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11701612306 ↔ P 105314510753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11701612306 ≠ iter k 105314510753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2479: u = 3235 + 2479*16384 = 40619171, B = 23396642578, arrivals 182/114. -/
theorem cell13_arrivals :
    iter 182 23396642578 = 1 ∧ iter 114 210569783201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23396642578 ↔ P 210569783201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 23396642578 = iter 181 210569783201 := by
  decide +kernel
/-- Cell 14 at j = 2479: u = 11427 + 2479*32768 = 81243299, B = 46796140306, arrivals 183/191. -/
theorem cell14_arrivals :
    iter 183 46796140306 = 1 ∧ iter 191 421165262753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46796140306 ↔ P 421165262753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 46796140306 = iter 190 421165262753 := by
  decide +kernel
/-- Cell 16 at j = 2479: u = 27811 + 2479*131072 = 324955299, B = 187174252306, arrivals 166/193. -/
theorem cell16_arrivals :
    iter 166 187174252306 = 1 ∧ iter 193 1684568270753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187174252306 ↔ P 1684568270753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 187174252306 ≠ iter k 1684568270753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2479: u = 224419 + 2479*262144 = 650079395, B = 374445731602, arrivals 86/259. -/
theorem cell17_arrivals :
    iter 86 374445731602 = 1 ∧ iter 259 3370011584417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374445731602 ↔ P 3370011584417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 374445731602 ≠ iter k 3370011584417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2479: u = 93347 + 2479*524288 = 1299803299, B = 748686700306, arrivals 141/141. -/
theorem cell18_arrivals :
    iter 141 748686700306 = 1 ∧ iter 141 6738180302753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748686700306 ↔ P 6738180302753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 121, value 3980. -/
theorem cell18_meet : iter 121 748686700306 = iter 121 6738180302753 := by
  decide +kernel
/-- Cell 28 at j = 2479: u = 409824419 + 2479*452984832 = 1123359222947, B = 647054912417554, arrivals 181/246. -/
theorem cell28_arrivals :
    iter 181 647054912417554 = 1 ∧ iter 246 5823494211757985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647054912417554 ↔ P 5823494211757985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 647054912417554 ≠ iter k 5823494211757985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2479: [0, 3, 4, 5, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2855890 ≠ iter k 25703009 ∧
    iter k 22852882 ≠ iter k 205675937 ∧
    iter k 45703954 ≠ iter k 411335585 ∧
    iter k 91387666 ≠ iter k 822488993 ∧
    iter k 11701612306 ≠ iter k 105314510753 ∧
    iter k 187174252306 ≠ iter k 1684568270753 ∧
    iter k 374445731602 ≠ iter k 3370011584417 ∧
    iter k 647054912417554 ≠ iter k 5823494211757985 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2479
