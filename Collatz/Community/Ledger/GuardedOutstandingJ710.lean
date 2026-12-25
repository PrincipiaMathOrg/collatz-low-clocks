set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 710.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 710, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 710 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 710.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ710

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










/-- Cell 0 at j = 710: u = 0 + 710*2 = 1420, B = 818002, arrivals 107/96. -/
theorem cell0_arrivals :
    iter 107 818002 = 1 ∧ iter 96 7362017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818002 ↔ P 7362017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 818002 ≠ iter k 7362017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 710: u = 1 + 710*4 = 2841, B = 1636498, arrivals 173/127. -/
theorem cell1_arrivals :
    iter 173 1636498 = 1 ∧ iter 127 14728481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1636498 ↔ P 14728481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 172, value 2. -/
theorem cell1_meet : iter 172 1636498 = iter 172 14728481 := by
  decide +kernel
/-- Cell 2 at j = 710: u = 7 + 710*8 = 5687, B = 3275794, arrivals 109/182. -/
theorem cell2_arrivals :
    iter 109 3275794 = 1 ∧ iter 182 29482145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3275794 ↔ P 29482145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3275794 ≠ iter k 29482145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 710: u = 11 + 710*16 = 11371, B = 6549778, arrivals 137/118. -/
theorem cell3_arrivals :
    iter 137 6549778 = 1 ∧ iter 118 58948001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6549778 ↔ P 58948001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6549778 ≠ iter k 58948001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 710: u = 19 + 710*32 = 22739, B = 13097746, arrivals 138/184. -/
theorem cell4_arrivals :
    iter 138 13097746 = 1 ∧ iter 184 117879713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13097746 ↔ P 117879713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 13097746 = iter 183 117879713 := by
  decide +kernel
/-- Cell 5 at j = 710: u = 3 + 710*64 = 45443, B = 26175250, arrivals 112/261. -/
theorem cell5_arrivals :
    iter 112 26175250 = 1 ∧ iter 261 235577249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26175250 ↔ P 235577249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 26175250 ≠ iter k 235577249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 710: u = 99 + 710*128 = 90979, B = 52403986, arrivals 94/83. -/
theorem cell6_arrivals :
    iter 94 52403986 = 1 ∧ iter 83 471635873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52403986 ↔ P 471635873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 52403986 ≠ iter k 471635873 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 710: u = 35 + 710*256 = 181795, B = 104714002, arrivals 133/114. -/
theorem cell7_arrivals :
    iter 133 104714002 = 1 ∧ iter 114 942426017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104714002 ↔ P 942426017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 104714002 ≠ iter k 942426017 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 710: u = 419 + 710*512 = 363939, B = 209628946, arrivals 104/96. -/
theorem cell8_arrivals :
    iter 104 209628946 = 1 ∧ iter 96 1886660513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209628946 ↔ P 1886660513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 103, value 2. -/
theorem cell8_meet : iter 103 209628946 = iter 103 1886660513 := by
  decide +kernel
/-- Cell 9 at j = 710: u = 675 + 710*1024 = 727715, B = 419163922, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 419163922 = 1 ∧ iter 143 3772475297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419163922 ↔ P 3772475297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 560783. -/
theorem cell9_meet : iter 46 419163922 = iter 46 3772475297 := by
  decide +kernel
/-- Cell 10 at j = 710: u = 163 + 710*2048 = 1454243, B = 837644050, arrivals 136/155. -/
theorem cell10_arrivals :
    iter 136 837644050 = 1 ∧ iter 155 7538796449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837644050 ↔ P 7538796449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 837644050 ≠ iter k 7538796449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 710: u = 1187 + 710*4096 = 2909347, B = 1675783954, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 1675783954 = 1 ∧ iter 137 15082055585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1675783954 ↔ P 15082055585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 72, value 53264. -/
theorem cell11_meet : iter 72 1675783954 = iter 72 15082055585 := by
  decide +kernel
/-- Cell 12 at j = 710: u = 7331 + 710*8192 = 5823651, B = 3354423058, arrivals 100/127. -/
theorem cell12_arrivals :
    iter 100 3354423058 = 1 ∧ iter 127 30189807521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3354423058 ↔ P 30189807521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3354423058 ≠ iter k 30189807521 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 710: u = 3235 + 710*16384 = 11635875, B = 6702264082, arrivals 109/166. -/
theorem cell13_arrivals :
    iter 109 6702264082 = 1 ∧ iter 166 60320376737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6702264082 ↔ P 60320376737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6702264082 ≠ iter k 60320376737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 710: u = 11427 + 710*32768 = 23276707, B = 13407383314, arrivals 213/251. -/
theorem cell14_arrivals :
    iter 213 13407383314 = 1 ∧ iter 251 120666449825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13407383314 ↔ P 120666449825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 250, value 2. -/
theorem cell14_meet : iter 250 13407383314 = iter 250 120666449825 := by
  decide +kernel
/-- Cell 16 at j = 710: u = 27811 + 710*131072 = 93088931, B = 53619224338, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 53619224338 = 1 ∧ iter 169 482573019041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53619224338 ↔ P 482573019041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 5751749. -/
theorem cell16_meet : iter 75 53619224338 = iter 75 482573019041 := by
  decide +kernel
/-- Cell 17 at j = 710: u = 224419 + 710*262144 = 186346659, B = 107335675666, arrivals 105/143. -/
theorem cell17_arrivals :
    iter 105 107335675666 = 1 ∧ iter 143 966021080993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107335675666 ↔ P 966021080993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 107335675666 = iter 142 966021080993 := by
  decide +kernel
/-- Cell 18 at j = 710: u = 93347 + 710*524288 = 372337827, B = 214466588434, arrivals 217/217. -/
theorem cell18_arrivals :
    iter 217 214466588434 = 1 ∧ iter 217 1930199295905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214466588434 ↔ P 1930199295905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 10626860. -/
theorem cell18_meet : iter 46 214466588434 = iter 46 1930199295905 := by
  decide +kernel
/-- Cell 28 at j = 710: u = 409824419 + 710*452984832 = 322029055139, B = 185488735760146, arrivals 222/203. -/
theorem cell28_arrivals :
    iter 222 185488735760146 = 1 ∧ iter 203 1669398621841313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185488735760146 ↔ P 1669398621841313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 185488735760146 ≠ iter k 1669398621841313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 710: [0, 2, 3, 5, 6, 7, 10, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 818002 ≠ iter k 7362017 ∧
    iter k 3275794 ≠ iter k 29482145 ∧
    iter k 6549778 ≠ iter k 58948001 ∧
    iter k 26175250 ≠ iter k 235577249 ∧
    iter k 52403986 ≠ iter k 471635873 ∧
    iter k 104714002 ≠ iter k 942426017 ∧
    iter k 837644050 ≠ iter k 7538796449 ∧
    iter k 3354423058 ≠ iter k 30189807521 ∧
    iter k 6702264082 ≠ iter k 60320376737 ∧
    iter k 185488735760146 ≠ iter k 1669398621841313 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ710
