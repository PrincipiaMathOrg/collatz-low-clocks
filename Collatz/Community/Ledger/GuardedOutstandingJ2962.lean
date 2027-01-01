set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2962.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2962, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2962 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2962.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2962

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










/-- Cell 0 at j = 2962: u = 0 + 2962*2 = 5924, B = 3412306, arrivals 71/90. -/
theorem cell0_arrivals :
    iter 71 3412306 = 1 ∧ iter 90 30710753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3412306 ↔ P 30710753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3412306 ≠ iter k 30710753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2962: u = 1 + 2962*4 = 11849, B = 6825106, arrivals 145/137. -/
theorem cell1_arrivals :
    iter 145 6825106 = 1 ∧ iter 137 61425953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6825106 ↔ P 61425953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 6825106 = iter 144 61425953 := by
  decide +kernel
/-- Cell 2 at j = 2962: u = 7 + 2962*8 = 23703, B = 13653010, arrivals 89/192. -/
theorem cell2_arrivals :
    iter 89 13653010 = 1 ∧ iter 192 122877089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13653010 ↔ P 122877089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13653010 ≠ iter k 122877089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2962: u = 11 + 2962*16 = 47403, B = 27304210, arrivals 90/90. -/
theorem cell3_arrivals :
    iter 90 27304210 = 1 ∧ iter 90 245737889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27304210 ↔ P 245737889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 8757092. -/
theorem cell3_meet : iter 27 27304210 = iter 27 245737889 := by
  decide +kernel
/-- Cell 4 at j = 2962: u = 19 + 2962*32 = 94803, B = 54606610, arrivals 140/175. -/
theorem cell4_arrivals :
    iter 140 54606610 = 1 ∧ iter 175 491459489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54606610 ↔ P 491459489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54606610 ≠ iter k 491459489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2962: u = 3 + 2962*64 = 189571, B = 109192978, arrivals 141/187. -/
theorem cell5_arrivals :
    iter 141 109192978 = 1 ∧ iter 187 982736801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109192978 ↔ P 982736801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 109192978 = iter 186 982736801 := by
  decide +kernel
/-- Cell 6 at j = 2962: u = 99 + 2962*128 = 379235, B = 218439442, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 218439442 = 1 ∧ iter 169 1965954977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218439442 ↔ P 1965954977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 9851987. -/
theorem cell6_meet : iter 33 218439442 = iter 33 1965954977 := by
  decide +kernel
/-- Cell 7 at j = 2962: u = 35 + 2962*256 = 758307, B = 436784914, arrivals 189/86. -/
theorem cell7_arrivals :
    iter 189 436784914 = 1 ∧ iter 86 3931064225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436784914 ↔ P 3931064225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 436784914 ≠ iter k 3931064225 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2962: u = 419 + 2962*512 = 1516963, B = 873770770, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 873770770 = 1 ∧ iter 171 7863936929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873770770 ↔ P 7863936929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 147615311. -/
theorem cell8_meet : iter 20 873770770 = iter 20 7863936929 := by
  decide +kernel
/-- Cell 9 at j = 2962: u = 675 + 2962*1024 = 3033763, B = 1747447570, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 1747447570 = 1 ∧ iter 164 15727028129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1747447570 ↔ P 15727028129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 55352765. -/
theorem cell9_meet : iter 24 1747447570 = iter 24 15727028129 := by
  decide +kernel
/-- Cell 10 at j = 2962: u = 163 + 2962*2048 = 6066339, B = 3494211346, arrivals 146/173. -/
theorem cell10_arrivals :
    iter 146 3494211346 = 1 ∧ iter 173 31447902113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3494211346 ↔ P 31447902113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3494211346 ≠ iter k 31447902113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2962: u = 1187 + 2962*4096 = 12133539, B = 6988918546, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 6988918546 = 1 ∧ iter 147 62900266913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6988918546 ↔ P 62900266913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 68, value 14627. -/
theorem cell11_meet : iter 68 6988918546 = iter 68 62900266913 := by
  decide +kernel
/-- Cell 12 at j = 2962: u = 7331 + 2962*8192 = 24272035, B = 13980692242, arrivals 99/235. -/
theorem cell12_arrivals :
    iter 99 13980692242 = 1 ∧ iter 235 125826230177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13980692242 ↔ P 125826230177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 234, value 2. -/
theorem cell12_meet : iter 234 13980692242 = iter 234 125826230177 := by
  decide +kernel
/-- Cell 13 at j = 2962: u = 3235 + 2962*16384 = 48532643, B = 27954802450, arrivals 195/195. -/
theorem cell13_arrivals :
    iter 195 27954802450 = 1 ∧ iter 195 251593222049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27954802450 ↔ P 251593222049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 1479179. -/
theorem cell13_meet : iter 57 27954802450 = iter 57 251593222049 := by
  decide +kernel
/-- Cell 14 at j = 2962: u = 11427 + 2962*32768 = 97070243, B = 55912460050, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 55912460050 = 1 ∧ iter 169 503212140449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55912460050 ↔ P 503212140449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 109, value 15029. -/
theorem cell14_meet : iter 109 55912460050 = iter 109 503212140449 := by
  decide +kernel
/-- Cell 16 at j = 2962: u = 27811 + 2962*131072 = 388263075, B = 223639531282, arrivals 198/198. -/
theorem cell16_arrivals :
    iter 198 223639531282 = 1 ∧ iter 198 2012755781537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223639531282 ↔ P 2012755781537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 249049847. -/
theorem cell16_meet : iter 32 223639531282 = iter 32 2012755781537 := by
  decide +kernel
/-- Cell 17 at j = 2962: u = 224419 + 2962*262144 = 776694947, B = 447376289554, arrivals 104/172. -/
theorem cell17_arrivals :
    iter 104 447376289554 = 1 ∧ iter 172 4026386605985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447376289554 ↔ P 4026386605985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 447376289554 = iter 171 4026386605985 := by
  decide +kernel
/-- Cell 18 at j = 2962: u = 93347 + 2962*524288 = 1553034403, B = 894547816210, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 894547816210 = 1 ∧ iter 189 8050930345889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894547816210 ↔ P 8050930345889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 119, value 171173. -/
theorem cell18_meet : iter 119 894547816210 = iter 119 8050930345889 := by
  decide +kernel
/-- Cell 28 at j = 2962: u = 409824419 + 2962*452984832 = 1342150896803, B = 773078916558610, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 773078916558610 = 1 ∧ iter 251 6957710249027489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773078916558610 ↔ P 6957710249027489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 117, value 270560. -/
theorem cell28_meet : iter 117 773078916558610 = iter 117 6957710249027489 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2962: [0, 2, 4, 7, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3412306 ≠ iter k 30710753 ∧
    iter k 13653010 ≠ iter k 122877089 ∧
    iter k 54606610 ≠ iter k 491459489 ∧
    iter k 436784914 ≠ iter k 3931064225 ∧
    iter k 3494211346 ≠ iter k 31447902113 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ2962
