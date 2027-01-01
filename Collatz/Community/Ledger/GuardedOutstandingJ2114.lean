set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2114.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2114, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2114 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2114.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2114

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










/-- Cell 0 at j = 2114: u = 0 + 2114*2 = 4228, B = 2435410, arrivals 134/77. -/
theorem cell0_arrivals :
    iter 134 2435410 = 1 ∧ iter 77 21918689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2435410 ↔ P 21918689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2435410 ≠ iter k 21918689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2114: u = 1 + 2114*4 = 8457, B = 4871314, arrivals 135/135. -/
theorem cell1_arrivals :
    iter 135 4871314 = 1 ∧ iter 135 43841825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4871314 ↔ P 43841825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 365762. -/
theorem cell1_meet : iter 18 4871314 = iter 18 43841825 := by
  decide +kernel
/-- Cell 2 at j = 2114: u = 7 + 2114*8 = 16919, B = 9745426, arrivals 109/109. -/
theorem cell2_arrivals :
    iter 109 9745426 = 1 ∧ iter 109 87708833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9745426 ↔ P 87708833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 13736. -/
theorem cell2_meet : iter 38 9745426 = iter 38 87708833 := by
  decide +kernel
/-- Cell 3 at j = 2114: u = 11 + 2114*16 = 33835, B = 19489042, arrivals 99/132. -/
theorem cell3_arrivals :
    iter 99 19489042 = 1 ∧ iter 132 175401377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19489042 ↔ P 175401377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19489042 ≠ iter k 175401377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2114: u = 19 + 2114*32 = 67667, B = 38976274, arrivals 149/138. -/
theorem cell4_arrivals :
    iter 149 38976274 = 1 ∧ iter 138 350786465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38976274 ↔ P 350786465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38976274 ≠ iter k 350786465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2114: u = 3 + 2114*64 = 135299, B = 77932306, arrivals 166/150. -/
theorem cell5_arrivals :
    iter 166 77932306 = 1 ∧ iter 150 701390753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77932306 ↔ P 701390753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 77932306 = iter 165 701390753 := by
  decide +kernel
/-- Cell 6 at j = 2114: u = 99 + 2114*128 = 270691, B = 155918098, arrivals 135/86. -/
theorem cell6_arrivals :
    iter 135 155918098 = 1 ∧ iter 86 1403262881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155918098 ↔ P 1403262881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 155918098 ≠ iter k 1403262881 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2114: u = 35 + 2114*256 = 541219, B = 311742226, arrivals 122/168. -/
theorem cell7_arrivals :
    iter 122 311742226 = 1 ∧ iter 168 2805680033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311742226 ↔ P 2805680033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 311742226 = iter 167 2805680033 := by
  decide +kernel
/-- Cell 8 at j = 2114: u = 419 + 2114*512 = 1082787, B = 623685394, arrivals 153/180. -/
theorem cell8_arrivals :
    iter 153 623685394 = 1 ∧ iter 180 5613168545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623685394 ↔ P 5613168545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 623685394 ≠ iter k 5613168545 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2114: u = 675 + 2114*1024 = 2165411, B = 1247276818, arrivals 154/135. -/
theorem cell9_arrivals :
    iter 154 1247276818 = 1 ∧ iter 135 11225491361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1247276818 ↔ P 11225491361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1247276818 ≠ iter k 11225491361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2114: u = 163 + 2114*2048 = 4329635, B = 2493869842, arrivals 144/125. -/
theorem cell10_arrivals :
    iter 144 2493869842 = 1 ∧ iter 125 22444828577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2493869842 ↔ P 22444828577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2493869842 ≠ iter k 22444828577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2114: u = 1187 + 2114*4096 = 8660131, B = 4988235538, arrivals 145/156. -/
theorem cell11_arrivals :
    iter 145 4988235538 = 1 ∧ iter 156 44894119841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4988235538 ↔ P 44894119841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4988235538 ≠ iter k 44894119841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2114: u = 7331 + 2114*8192 = 17325219, B = 9979326226, arrivals 241/141. -/
theorem cell12_arrivals :
    iter 241 9979326226 = 1 ∧ iter 141 89813936033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9979326226 ↔ P 89813936033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 240, value 2. -/
theorem cell12_meet : iter 240 9979326226 = iter 240 89813936033 := by
  decide +kernel
/-- Cell 13 at j = 2114: u = 3235 + 2114*16384 = 34639011, B = 19952070418, arrivals 158/128. -/
theorem cell13_arrivals :
    iter 158 19952070418 = 1 ∧ iter 128 179568633761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19952070418 ↔ P 179568633761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 19952070418 = iter 157 179568633761 := by
  decide +kernel
/-- Cell 14 at j = 2114: u = 11427 + 2114*32768 = 69282979, B = 39906995986, arrivals 91/175. -/
theorem cell14_arrivals :
    iter 91 39906995986 = 1 ∧ iter 175 359162963873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39906995986 ↔ P 359162963873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 39906995986 = iter 174 359162963873 := by
  decide +kernel
/-- Cell 16 at j = 2114: u = 27811 + 2114*131072 = 277114019, B = 159617675026, arrivals 150/169. -/
theorem cell16_arrivals :
    iter 150 159617675026 = 1 ∧ iter 169 1436559075233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159617675026 ↔ P 1436559075233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 159617675026 ≠ iter k 1436559075233 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2114: u = 224419 + 2114*262144 = 554396835, B = 319332577042, arrivals 262/146. -/
theorem cell17_arrivals :
    iter 262 319332577042 = 1 ∧ iter 146 2873993193377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319332577042 ↔ P 2873993193377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 319332577042 = iter 261 2873993193377 := by
  decide +kernel
/-- Cell 18 at j = 2114: u = 93347 + 2114*524288 = 1108438179, B = 638460391186, arrivals 152/152. -/
theorem cell18_arrivals :
    iter 152 638460391186 = 1 ∧ iter 152 5746143520673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638460391186 ↔ P 5746143520673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 93, value 5142386. -/
theorem cell18_meet : iter 93 638460391186 = iter 93 5746143520673 := by
  decide +kernel
/-- Cell 28 at j = 2114: u = 409824419 + 2114*452984832 = 958019759267, B = 551819381337874, arrivals 152/187. -/
theorem cell28_arrivals :
    iter 152 551819381337874 = 1 ∧ iter 187 4966374432040865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551819381337874 ↔ P 4966374432040865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 551819381337874 ≠ iter k 4966374432040865 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2114: [0, 3, 4, 6, 8, 9, 10, 11, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2435410 ≠ iter k 21918689 ∧
    iter k 19489042 ≠ iter k 175401377 ∧
    iter k 38976274 ≠ iter k 350786465 ∧
    iter k 155918098 ≠ iter k 1403262881 ∧
    iter k 623685394 ≠ iter k 5613168545 ∧
    iter k 1247276818 ≠ iter k 11225491361 ∧
    iter k 2493869842 ≠ iter k 22444828577 ∧
    iter k 4988235538 ≠ iter k 44894119841 ∧
    iter k 159617675026 ≠ iter k 1436559075233 ∧
    iter k 551819381337874 ≠ iter k 4966374432040865 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2114
