set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2413.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2413, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2413 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2413.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2413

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










/-- Cell 0 at j = 2413: u = 0 + 2413*2 = 4826, B = 2779858, arrivals 74/131. -/
theorem cell0_arrivals :
    iter 74 2779858 = 1 ∧ iter 131 25018721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2779858 ↔ P 25018721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2779858 ≠ iter k 25018721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2413: u = 1 + 2413*4 = 9653, B = 5560210, arrivals 124/140. -/
theorem cell1_arrivals :
    iter 124 5560210 = 1 ∧ iter 140 50041889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5560210 ↔ P 50041889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5560210 = iter 139 50041889 := by
  decide +kernel
/-- Cell 2 at j = 2413: u = 7 + 2413*8 = 19311, B = 11123218, arrivals 152/125. -/
theorem cell2_arrivals :
    iter 152 11123218 = 1 ∧ iter 125 100108961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11123218 ↔ P 100108961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11123218 ≠ iter k 100108961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2413: u = 11 + 2413*16 = 38619, B = 22244626, arrivals 142/96. -/
theorem cell3_arrivals :
    iter 142 22244626 = 1 ∧ iter 96 200201633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22244626 ↔ P 200201633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 22244626 = iter 141 200201633 := by
  decide +kernel
/-- Cell 4 at j = 2413: u = 19 + 2413*32 = 77235, B = 44487442, arrivals 154/97. -/
theorem cell4_arrivals :
    iter 154 44487442 = 1 ∧ iter 97 400386977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44487442 ↔ P 400386977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44487442 ≠ iter k 400386977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2413: u = 3 + 2413*64 = 154435, B = 88954642, arrivals 144/212. -/
theorem cell5_arrivals :
    iter 144 88954642 = 1 ∧ iter 212 800591777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88954642 ↔ P 800591777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 88954642 = iter 211 800591777 := by
  decide +kernel
/-- Cell 6 at j = 2413: u = 99 + 2413*128 = 308963, B = 177962770, arrivals 126/113. -/
theorem cell6_arrivals :
    iter 126 177962770 = 1 ∧ iter 113 1601664929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177962770 ↔ P 1601664929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 177962770 ≠ iter k 1601664929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2413: u = 35 + 2413*256 = 617763, B = 355831570, arrivals 157/84. -/
theorem cell7_arrivals :
    iter 157 355831570 = 1 ∧ iter 84 3202484129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355831570 ↔ P 3202484129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 355831570 ≠ iter k 3202484129 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2413: u = 419 + 2413*512 = 1235875, B = 711864082, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 711864082 = 1 ∧ iter 115 6406776737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711864082 ↔ P 6406776737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 61, value 572069. -/
theorem cell8_meet : iter 61 711864082 = iter 61 6406776737 := by
  decide +kernel
/-- Cell 9 at j = 2413: u = 675 + 2413*1024 = 2471587, B = 1423634194, arrivals 140/102. -/
theorem cell9_arrivals :
    iter 140 1423634194 = 1 ∧ iter 102 12812707745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1423634194 ↔ P 12812707745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 139, value 2. -/
theorem cell9_meet : iter 139 1423634194 = iter 139 12812707745 := by
  decide +kernel
/-- Cell 10 at j = 2413: u = 163 + 2413*2048 = 4941987, B = 2846584594, arrivals 217/133. -/
theorem cell10_arrivals :
    iter 217 2846584594 = 1 ∧ iter 133 25619261345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2846584594 ↔ P 25619261345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 216, value 2. -/
theorem cell10_meet : iter 216 2846584594 = iter 216 25619261345 := by
  decide +kernel
/-- Cell 11 at j = 2413: u = 1187 + 2413*4096 = 9884835, B = 5693665042, arrivals 161/218. -/
theorem cell11_arrivals :
    iter 161 5693665042 = 1 ∧ iter 218 51242985377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5693665042 ↔ P 51242985377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5693665042 ≠ iter k 51242985377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2413: u = 7331 + 2413*8192 = 19774627, B = 11390185234, arrivals 119/189. -/
theorem cell12_arrivals :
    iter 119 11390185234 = 1 ∧ iter 189 102511667105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11390185234 ↔ P 102511667105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11390185234 = iter 188 102511667105 := by
  decide +kernel
/-- Cell 13 at j = 2413: u = 3235 + 2413*16384 = 39537827, B = 22773788434, arrivals 144/163. -/
theorem cell13_arrivals :
    iter 144 22773788434 = 1 ∧ iter 163 204964095905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22773788434 ↔ P 204964095905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22773788434 ≠ iter k 204964095905 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2413: u = 11427 + 2413*32768 = 79080611, B = 45550432018, arrivals 191/191. -/
theorem cell14_arrivals :
    iter 191 45550432018 = 1 ∧ iter 191 409953888161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45550432018 ↔ P 409953888161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 107, value 146918. -/
theorem cell14_meet : iter 107 45550432018 = iter 107 409953888161 := by
  decide +kernel
/-- Cell 16 at j = 2413: u = 27811 + 2413*131072 = 316304547, B = 182191419154, arrivals 93/147. -/
theorem cell16_arrivals :
    iter 93 182191419154 = 1 ∧ iter 147 1639722772385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182191419154 ↔ P 1639722772385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 2. -/
theorem cell16_meet : iter 146 182191419154 = iter 146 1639722772385 := by
  decide +kernel
/-- Cell 17 at j = 2413: u = 224419 + 2413*262144 = 632777891, B = 364480065298, arrivals 140/232. -/
theorem cell17_arrivals :
    iter 140 364480065298 = 1 ∧ iter 232 3280320587681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364480065298 ↔ P 3280320587681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 231, value 2. -/
theorem cell17_meet : iter 231 364480065298 = iter 231 3280320587681 := by
  decide +kernel
/-- Cell 18 at j = 2413: u = 93347 + 2413*524288 = 1265200291, B = 728755367698, arrivals 168/195. -/
theorem cell18_arrivals :
    iter 168 728755367698 = 1 ∧ iter 195 6558798309281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728755367698 ↔ P 6558798309281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 728755367698 ≠ iter k 6558798309281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2413: u = 409824419 + 2413*452984832 = 1093462224035, B = 629834241044242, arrivals 322/230. -/
theorem cell28_arrivals :
    iter 322 629834241044242 = 1 ∧ iter 230 5668508169398177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629834241044242 ↔ P 5668508169398177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 321, value 2. -/
theorem cell28_meet : iter 321 629834241044242 = iter 321 5668508169398177 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2413: [0, 2, 4, 6, 7, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2779858 ≠ iter k 25018721 ∧
    iter k 11123218 ≠ iter k 100108961 ∧
    iter k 44487442 ≠ iter k 400386977 ∧
    iter k 177962770 ≠ iter k 1601664929 ∧
    iter k 355831570 ≠ iter k 3202484129 ∧
    iter k 5693665042 ≠ iter k 51242985377 ∧
    iter k 22773788434 ≠ iter k 204964095905 ∧
    iter k 728755367698 ≠ iter k 6558798309281 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2413
