set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1415.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1415, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1415 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1415.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1415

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










/-- Cell 0 at j = 1415: u = 0 + 1415*2 = 2830, B = 1630162, arrivals 78/78. -/
theorem cell0_arrivals :
    iter 78 1630162 = 1 ∧ iter 78 14671457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1630162 ↔ P 14671457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 9191. -/
theorem cell0_meet : iter 36 1630162 = iter 36 14671457 := by
  decide +kernel
/-- Cell 1 at j = 1415: u = 1 + 1415*4 = 5661, B = 3260818, arrivals 79/155. -/
theorem cell1_arrivals :
    iter 79 3260818 = 1 ∧ iter 155 29347361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3260818 ↔ P 29347361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 3260818 = iter 154 29347361 := by
  decide +kernel
/-- Cell 2 at j = 1415: u = 7 + 1415*8 = 11327, B = 6524434, arrivals 118/118. -/
theorem cell2_arrivals :
    iter 118 6524434 = 1 ∧ iter 118 58719905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6524434 ↔ P 58719905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 51, value 596558. -/
theorem cell2_meet : iter 51 6524434 = iter 51 58719905 := by
  decide +kernel
/-- Cell 3 at j = 1415: u = 11 + 1415*16 = 22651, B = 13047058, arrivals 119/149. -/
theorem cell3_arrivals :
    iter 119 13047058 = 1 ∧ iter 149 117423521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13047058 ↔ P 117423521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 13047058 = iter 148 117423521 := by
  decide +kernel
/-- Cell 4 at j = 1415: u = 19 + 1415*32 = 45299, B = 26092306, arrivals 82/120. -/
theorem cell4_arrivals :
    iter 82 26092306 = 1 ∧ iter 120 234830753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26092306 ↔ P 234830753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 26092306 = iter 119 234830753 := by
  decide +kernel
/-- Cell 5 at j = 1415: u = 3 + 1415*64 = 90563, B = 52164370, arrivals 140/121. -/
theorem cell5_arrivals :
    iter 140 52164370 = 1 ∧ iter 121 469479329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52164370 ↔ P 469479329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 52164370 ≠ iter k 469479329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1415: u = 99 + 1415*128 = 181219, B = 104382226, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 104382226 = 1 ∧ iter 141 939440033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104382226 ↔ P 939440033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 523091. -/
theorem cell6_meet : iter 33 104382226 = iter 33 939440033 := by
  decide +kernel
/-- Cell 7 at j = 1415: u = 35 + 1415*256 = 362275, B = 208670482, arrivals 104/123. -/
theorem cell7_arrivals :
    iter 104 208670482 = 1 ∧ iter 123 1878034337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208670482 ↔ P 1878034337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 208670482 ≠ iter k 1878034337 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1415: u = 419 + 1415*512 = 724899, B = 417541906, arrivals 154/105. -/
theorem cell8_arrivals :
    iter 154 417541906 = 1 ∧ iter 105 3757877153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417541906 ↔ P 3757877153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 417541906 ≠ iter k 3757877153 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1415: u = 675 + 1415*1024 = 1449635, B = 834989842, arrivals 163/125. -/
theorem cell9_arrivals :
    iter 163 834989842 = 1 ∧ iter 125 7514908577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834989842 ↔ P 7514908577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 834989842 = iter 162 7514908577 := by
  decide +kernel
/-- Cell 10 at j = 1415: u = 163 + 1415*2048 = 2898083, B = 1669295890, arrivals 88/164. -/
theorem cell10_arrivals :
    iter 88 1669295890 = 1 ∧ iter 164 15023663009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1669295890 ↔ P 15023663009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 1669295890 = iter 163 15023663009 := by
  decide +kernel
/-- Cell 11 at j = 1415: u = 1187 + 1415*4096 = 5797027, B = 3339087634, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 3339087634 = 1 ∧ iter 127 30051788705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3339087634 ↔ P 30051788705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 99, value 1262. -/
theorem cell11_meet : iter 99 3339087634 = iter 99 30051788705 := by
  decide +kernel
/-- Cell 12 at j = 1415: u = 7331 + 1415*8192 = 11599011, B = 6681030418, arrivals 128/109. -/
theorem cell12_arrivals :
    iter 128 6681030418 = 1 ∧ iter 109 60129273761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6681030418 ↔ P 60129273761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6681030418 ≠ iter k 60129273761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1415: u = 3235 + 1415*16384 = 23186595, B = 13355478802, arrivals 129/167. -/
theorem cell13_arrivals :
    iter 129 13355478802 = 1 ∧ iter 167 120199309217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13355478802 ↔ P 120199309217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 13355478802 = iter 166 120199309217 := by
  decide +kernel
/-- Cell 14 at j = 1415: u = 11427 + 1415*32768 = 46378147, B = 26713812754, arrivals 160/179. -/
theorem cell14_arrivals :
    iter 160 26713812754 = 1 ∧ iter 179 240424314785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26713812754 ↔ P 240424314785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26713812754 ≠ iter k 240424314785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1415: u = 27811 + 1415*131072 = 185494691, B = 106844942098, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 106844942098 = 1 ∧ iter 170 961604478881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106844942098 ↔ P 961604478881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 237969704. -/
theorem cell16_meet : iter 31 106844942098 = iter 31 961604478881 := by
  decide +kernel
/-- Cell 17 at j = 1415: u = 224419 + 1415*262144 = 371158179, B = 213787111186, arrivals 190/114. -/
theorem cell17_arrivals :
    iter 190 213787111186 = 1 ∧ iter 114 1924084000673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213787111186 ↔ P 1924084000673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 213787111186 = iter 189 1924084000673 := by
  decide +kernel
/-- Cell 18 at j = 1415: u = 93347 + 1415*524288 = 741960867, B = 427369459474, arrivals 96/161. -/
theorem cell18_arrivals :
    iter 96 427369459474 = 1 ∧ iter 161 3846325135265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427369459474 ↔ P 3846325135265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 427369459474 ≠ iter k 3846325135265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1415: u = 409824419 + 1415*452984832 = 641383361699, B = 369436816338706, arrivals 120/242. -/
theorem cell28_arrivals :
    iter 120 369436816338706 = 1 ∧ iter 242 3324931347048353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369436816338706 ↔ P 3324931347048353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 369436816338706 = iter 241 3324931347048353 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1415: [5, 7, 8, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 52164370 ≠ iter k 469479329 ∧
    iter k 208670482 ≠ iter k 1878034337 ∧
    iter k 417541906 ≠ iter k 3757877153 ∧
    iter k 6681030418 ≠ iter k 60129273761 ∧
    iter k 26713812754 ≠ iter k 240424314785 ∧
    iter k 427369459474 ≠ iter k 3846325135265 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1415
