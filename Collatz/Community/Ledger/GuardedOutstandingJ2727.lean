set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2727.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2727, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2727 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2727.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2727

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










/-- Cell 0 at j = 2727: u = 0 + 2727*2 = 5454, B = 3141586, arrivals 101/90. -/
theorem cell0_arrivals :
    iter 101 3141586 = 1 ∧ iter 90 28274273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3141586 ↔ P 28274273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3141586 ≠ iter k 28274273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2727: u = 1 + 2727*4 = 10909, B = 6283666, arrivals 110/94. -/
theorem cell1_arrivals :
    iter 110 6283666 = 1 ∧ iter 94 56552993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6283666 ↔ P 56552993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6283666 = iter 109 56552993 := by
  decide +kernel
/-- Cell 2 at j = 2727: u = 7 + 2727*8 = 21823, B = 12570130, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 12570130 = 1 ∧ iter 92 113131169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12570130 ↔ P 113131169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 77, value 38. -/
theorem cell2_meet : iter 77 12570130 = iter 77 113131169 := by
  decide +kernel
/-- Cell 3 at j = 2727: u = 11 + 2727*16 = 43643, B = 25138450, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 25138450 = 1 ∧ iter 93 226246049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25138450 ↔ P 226246049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 70, value 119. -/
theorem cell3_meet : iter 70 25138450 = iter 70 226246049 := by
  decide +kernel
/-- Cell 4 at j = 2727: u = 19 + 2727*32 = 87283, B = 50275090, arrivals 59/121. -/
theorem cell4_arrivals :
    iter 59 50275090 = 1 ∧ iter 121 452475809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50275090 ↔ P 452475809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 50275090 = iter 120 452475809 := by
  decide +kernel
/-- Cell 5 at j = 2727: u = 3 + 2727*64 = 174531, B = 100529938, arrivals 160/95. -/
theorem cell5_arrivals :
    iter 160 100529938 = 1 ∧ iter 95 904769441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100529938 ↔ P 904769441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100529938 ≠ iter k 904769441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2727: u = 99 + 2727*128 = 349155, B = 201113362, arrivals 96/134. -/
theorem cell6_arrivals :
    iter 96 201113362 = 1 ∧ iter 134 1810020257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201113362 ↔ P 1810020257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 201113362 = iter 133 1810020257 := by
  decide +kernel
/-- Cell 7 at j = 2727: u = 35 + 2727*256 = 698147, B = 402132754, arrivals 124/116. -/
theorem cell7_arrivals :
    iter 124 402132754 = 1 ∧ iter 116 3619194785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402132754 ↔ P 3619194785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 123, value 2. -/
theorem cell7_meet : iter 123 402132754 = iter 123 3619194785 := by
  decide +kernel
/-- Cell 8 at j = 2727: u = 419 + 2727*512 = 1396643, B = 804466450, arrivals 155/136. -/
theorem cell8_arrivals :
    iter 155 804466450 = 1 ∧ iter 136 7240198049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804466450 ↔ P 7240198049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 804466450 ≠ iter k 7240198049 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2727: u = 675 + 2727*1024 = 2793123, B = 1608838930, arrivals 102/99. -/
theorem cell9_arrivals :
    iter 102 1608838930 = 1 ∧ iter 99 14479550369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1608838930 ↔ P 14479550369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1608838930 ≠ iter k 14479550369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2727: u = 163 + 2727*2048 = 5585059, B = 3216994066, arrivals 127/268. -/
theorem cell10_arrivals :
    iter 127 3216994066 = 1 ∧ iter 268 28952946593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3216994066 ↔ P 28952946593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3216994066 ≠ iter k 28952946593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2727: u = 1187 + 2727*4096 = 11170979, B = 6434483986, arrivals 212/185. -/
theorem cell11_arrivals :
    iter 212 6434483986 = 1 ∧ iter 185 57910355873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6434483986 ↔ P 57910355873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6434483986 ≠ iter k 57910355873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2727: u = 7331 + 2727*8192 = 22346915, B = 12871823122, arrivals 102/167. -/
theorem cell12_arrivals :
    iter 102 12871823122 = 1 ∧ iter 167 115846408097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12871823122 ↔ P 115846408097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12871823122 ≠ iter k 115846408097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2727: u = 3235 + 2727*16384 = 44682403, B = 25737064210, arrivals 106/179. -/
theorem cell13_arrivals :
    iter 106 25737064210 = 1 ∧ iter 179 231633577889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25737064210 ↔ P 231633577889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25737064210 ≠ iter k 231633577889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2727: u = 11427 + 2727*32768 = 89369763, B = 51476983570, arrivals 107/169. -/
theorem cell14_arrivals :
    iter 107 51476983570 = 1 ∧ iter 169 463292852129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51476983570 ↔ P 463292852129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 51476983570 = iter 168 463292852129 := by
  decide +kernel
/-- Cell 16 at j = 2727: u = 27811 + 2727*131072 = 357461155, B = 205897625362, arrivals 106/106. -/
theorem cell16_arrivals :
    iter 106 205897625362 = 1 ∧ iter 106 1853078628257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205897625362 ↔ P 1853078628257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 305722766. -/
theorem cell16_meet : iter 30 205897625362 = iter 30 1853078628257 := by
  decide +kernel
/-- Cell 17 at j = 2727: u = 224419 + 2727*262144 = 715091107, B = 411892477714, arrivals 164/202. -/
theorem cell17_arrivals :
    iter 164 411892477714 = 1 ∧ iter 202 3707032299425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411892477714 ↔ P 3707032299425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 411892477714 = iter 201 3707032299425 := by
  decide +kernel
/-- Cell 18 at j = 2727: u = 93347 + 2727*524288 = 1429826723, B = 823580192530, arrivals 108/203. -/
theorem cell18_arrivals :
    iter 108 823580192530 = 1 ∧ iter 203 7412221732769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823580192530 ↔ P 7412221732769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 823580192530 ≠ iter k 7412221732769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2727: u = 409824419 + 2727*452984832 = 1235699461283, B = 711762889699090, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 711762889699090 = 1 ∧ iter 208 6405866007291809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711762889699090 ↔ P 6405866007291809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 31349319077. -/
theorem cell28_meet : iter 43 711762889699090 = iter 43 6405866007291809 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2727: [0, 5, 8, 9, 10, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3141586 ≠ iter k 28274273 ∧
    iter k 100529938 ≠ iter k 904769441 ∧
    iter k 804466450 ≠ iter k 7240198049 ∧
    iter k 1608838930 ≠ iter k 14479550369 ∧
    iter k 3216994066 ≠ iter k 28952946593 ∧
    iter k 6434483986 ≠ iter k 57910355873 ∧
    iter k 12871823122 ≠ iter k 115846408097 ∧
    iter k 25737064210 ≠ iter k 231633577889 ∧
    iter k 823580192530 ≠ iter k 7412221732769 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2727
