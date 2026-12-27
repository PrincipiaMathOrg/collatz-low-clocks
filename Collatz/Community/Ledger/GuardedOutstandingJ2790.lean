set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2790.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2790, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2790 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2790.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2790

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










/-- Cell 0 at j = 2790: u = 0 + 2790*2 = 5580, B = 3214162, arrivals 90/90. -/
theorem cell0_arrivals :
    iter 90 3214162 = 1 ∧ iter 90 28927457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3214162 ↔ P 28927457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 68, value 1640. -/
theorem cell0_meet : iter 68 3214162 = iter 68 28927457 := by
  decide +kernel
/-- Cell 1 at j = 2790: u = 1 + 2790*4 = 11161, B = 6428818, arrivals 156/248. -/
theorem cell1_arrivals :
    iter 156 6428818 = 1 ∧ iter 248 57859361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6428818 ↔ P 57859361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 247, value 2. -/
theorem cell1_meet : iter 247 6428818 = iter 247 57859361 := by
  decide +kernel
/-- Cell 2 at j = 2790: u = 7 + 2790*8 = 22327, B = 12860434, arrivals 149/176. -/
theorem cell2_arrivals :
    iter 149 12860434 = 1 ∧ iter 176 115743905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12860434 ↔ P 115743905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12860434 ≠ iter k 115743905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2790: u = 11 + 2790*16 = 44651, B = 25719058, arrivals 131/166. -/
theorem cell3_arrivals :
    iter 131 25719058 = 1 ∧ iter 166 231471521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25719058 ↔ P 231471521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25719058 ≠ iter k 231471521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2790: u = 19 + 2790*32 = 89299, B = 51436306, arrivals 140/178. -/
theorem cell4_arrivals :
    iter 140 51436306 = 1 ∧ iter 178 462926753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51436306 ↔ P 462926753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 51436306 = iter 177 462926753 := by
  decide +kernel
/-- Cell 5 at j = 2790: u = 3 + 2790*64 = 178563, B = 102852370, arrivals 198/198. -/
theorem cell5_arrivals :
    iter 198 102852370 = 1 ∧ iter 198 925671329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102852370 ↔ P 925671329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 5791979. -/
theorem cell5_meet : iter 20 102852370 = iter 20 925671329 := by
  decide +kernel
/-- Cell 6 at j = 2790: u = 99 + 2790*128 = 357219, B = 205758226, arrivals 134/142. -/
theorem cell6_arrivals :
    iter 134 205758226 = 1 ∧ iter 142 1851824033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205758226 ↔ P 1851824033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 2. -/
theorem cell6_meet : iter 141 205758226 = iter 141 1851824033 := by
  decide +kernel
/-- Cell 7 at j = 2790: u = 35 + 2790*256 = 714275, B = 411422482, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 411422482 = 1 ∧ iter 105 3702802337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411422482 ↔ P 3702802337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 83, value 173. -/
theorem cell7_meet : iter 83 411422482 = iter 83 3702802337 := by
  decide +kernel
/-- Cell 8 at j = 2790: u = 419 + 2790*512 = 1428899, B = 823045906, arrivals 182/136. -/
theorem cell8_arrivals :
    iter 182 823045906 = 1 ∧ iter 136 7407413153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823045906 ↔ P 7407413153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 823045906 = iter 181 7407413153 := by
  decide +kernel
/-- Cell 9 at j = 2790: u = 675 + 2790*1024 = 2857635, B = 1645997842, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 1645997842 = 1 ∧ iter 145 14813980577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1645997842 ↔ P 14813980577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 25083371. -/
theorem cell9_meet : iter 52 1645997842 = iter 52 14813980577 := by
  decide +kernel
/-- Cell 10 at j = 2790: u = 163 + 2790*2048 = 5714083, B = 3291311890, arrivals 184/184. -/
theorem cell10_arrivals :
    iter 184 3291311890 = 1 ∧ iter 184 29621807009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3291311890 ↔ P 29621807009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 54, value 464411. -/
theorem cell10_meet : iter 54 3291311890 = iter 54 29621807009 := by
  decide +kernel
/-- Cell 11 at j = 2790: u = 1187 + 2790*4096 = 11429027, B = 6583119634, arrivals 258/185. -/
theorem cell11_arrivals :
    iter 258 6583119634 = 1 ∧ iter 185 59248076705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6583119634 ↔ P 59248076705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6583119634 ≠ iter k 59248076705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2790: u = 7331 + 2790*8192 = 22863011, B = 13169094418, arrivals 186/251. -/
theorem cell12_arrivals :
    iter 186 13169094418 = 1 ∧ iter 251 118521849761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13169094418 ↔ P 118521849761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13169094418 ≠ iter k 118521849761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2790: u = 3235 + 2790*16384 = 45714595, B = 26331606802, arrivals 149/133. -/
theorem cell13_arrivals :
    iter 149 26331606802 = 1 ∧ iter 133 236984461217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26331606802 ↔ P 236984461217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 26331606802 = iter 148 236984461217 := by
  decide +kernel
/-- Cell 14 at j = 2790: u = 11427 + 2790*32768 = 91434147, B = 52666068754, arrivals 164/150. -/
theorem cell14_arrivals :
    iter 164 52666068754 = 1 ∧ iter 150 473994618785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52666068754 ↔ P 473994618785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 52666068754 = iter 163 473994618785 := by
  decide +kernel
/-- Cell 16 at j = 2790: u = 27811 + 2790*131072 = 365718691, B = 210653966098, arrivals 201/201. -/
theorem cell16_arrivals :
    iter 201 210653966098 = 1 ∧ iter 201 1895885694881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210653966098 ↔ P 1895885694881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 86, value 8043527. -/
theorem cell16_meet : iter 86 210653966098 = iter 86 1895885694881 := by
  decide +kernel
/-- Cell 17 at j = 2790: u = 224419 + 2790*262144 = 731606179, B = 421405159186, arrivals 145/275. -/
theorem cell17_arrivals :
    iter 145 421405159186 = 1 ∧ iter 275 3792646432673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421405159186 ↔ P 3792646432673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 274, value 2. -/
theorem cell17_meet : iter 274 421405159186 = iter 274 3792646432673 := by
  decide +kernel
/-- Cell 18 at j = 2790: u = 93347 + 2790*524288 = 1462856867, B = 842605555474, arrivals 116/154. -/
theorem cell18_arrivals :
    iter 116 842605555474 = 1 ∧ iter 154 7583449999265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842605555474 ↔ P 7583449999265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 2. -/
theorem cell18_meet : iter 153 842605555474 = iter 153 7583449999265 := by
  decide +kernel
/-- Cell 28 at j = 2790: u = 409824419 + 2790*452984832 = 1264237505699, B = 728200803282706, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 728200803282706 = 1 ∧ iter 197 6553807229544353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728200803282706 ↔ P 6553807229544353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 195065432273. -/
theorem cell28_meet : iter 61 728200803282706 = iter 61 6553807229544353 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2790: [2, 3, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12860434 ≠ iter k 115743905 ∧
    iter k 25719058 ≠ iter k 231471521 ∧
    iter k 6583119634 ≠ iter k 59248076705 ∧
    iter k 13169094418 ≠ iter k 118521849761 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2790
