set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3338.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3338, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3338 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3338.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3338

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










/-- Cell 0 at j = 3338: u = 0 + 3338*2 = 6676, B = 3845458, arrivals 160/160. -/
theorem cell0_arrivals :
    iter 160 3845458 = 1 ∧ iter 160 34609121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3845458 ↔ P 34609121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 115625. -/
theorem cell0_meet : iter 32 3845458 = iter 32 34609121 := by
  decide +kernel
/-- Cell 1 at j = 3338: u = 1 + 3338*4 = 13353, B = 7691410, arrivals 123/153. -/
theorem cell1_arrivals :
    iter 123 7691410 = 1 ∧ iter 153 69222689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7691410 ↔ P 69222689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7691410 = iter 152 69222689 := by
  decide +kernel
/-- Cell 2 at j = 3338: u = 7 + 3338*8 = 26711, B = 15385618, arrivals 59/162. -/
theorem cell2_arrivals :
    iter 59 15385618 = 1 ∧ iter 162 138470561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15385618 ↔ P 138470561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15385618 ≠ iter k 138470561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3338: u = 11 + 3338*16 = 53419, B = 30769426, arrivals 125/90. -/
theorem cell3_arrivals :
    iter 125 30769426 = 1 ∧ iter 90 276924833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30769426 ↔ P 276924833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30769426 ≠ iter k 276924833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3338: u = 19 + 3338*32 = 106835, B = 61537042, arrivals 118/91. -/
theorem cell4_arrivals :
    iter 118 61537042 = 1 ∧ iter 91 553833377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61537042 ↔ P 553833377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61537042 ≠ iter k 553833377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3338: u = 3 + 3338*64 = 213635, B = 123053842, arrivals 92/130. -/
theorem cell5_arrivals :
    iter 92 123053842 = 1 ∧ iter 130 1107484577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123053842 ↔ P 1107484577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 123053842 = iter 129 1107484577 := by
  decide +kernel
/-- Cell 6 at j = 3338: u = 99 + 3338*128 = 427363, B = 246161170, arrivals 128/74. -/
theorem cell6_arrivals :
    iter 128 246161170 = 1 ∧ iter 74 2215450529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246161170 ↔ P 2215450529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 246161170 = iter 127 2215450529 := by
  decide +kernel
/-- Cell 7 at j = 3338: u = 35 + 3338*256 = 854563, B = 492228370, arrivals 175/129. -/
theorem cell7_arrivals :
    iter 175 492228370 = 1 ∧ iter 129 4430055329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492228370 ↔ P 4430055329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 492228370 = iter 174 4430055329 := by
  decide +kernel
/-- Cell 8 at j = 3338: u = 419 + 3338*512 = 1709475, B = 984657682, arrivals 130/160. -/
theorem cell8_arrivals :
    iter 130 984657682 = 1 ∧ iter 160 8861919137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984657682 ↔ P 8861919137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 984657682 = iter 159 8861919137 := by
  decide +kernel
/-- Cell 9 at j = 3338: u = 675 + 3338*1024 = 3418787, B = 1969221394, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 1969221394 = 1 ∧ iter 112 17722992545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1969221394 ↔ P 17722992545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 3512711. -/
theorem cell9_meet : iter 44 1969221394 = iter 44 17722992545 := by
  decide +kernel
/-- Cell 10 at j = 3338: u = 163 + 3338*2048 = 6836387, B = 3937758994, arrivals 235/146. -/
theorem cell10_arrivals :
    iter 235 3937758994 = 1 ∧ iter 146 35439830945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3937758994 ↔ P 35439830945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3937758994 ≠ iter k 35439830945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3338: u = 1187 + 3338*4096 = 13673635, B = 7876013842, arrivals 133/136. -/
theorem cell11_arrivals :
    iter 133 7876013842 = 1 ∧ iter 136 70884124577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7876013842 ↔ P 70884124577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7876013842 ≠ iter k 70884124577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3338: u = 7331 + 3338*8192 = 27352227, B = 15754882834, arrivals 283/172. -/
theorem cell12_arrivals :
    iter 283 15754882834 = 1 ∧ iter 172 141793945505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15754882834 ↔ P 141793945505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15754882834 ≠ iter k 141793945505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3338: u = 3235 + 3338*16384 = 54693027, B = 31503183634, arrivals 181/173. -/
theorem cell13_arrivals :
    iter 181 31503183634 = 1 ∧ iter 173 283528652705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31503183634 ↔ P 283528652705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 31503183634 = iter 180 283528652705 := by
  decide +kernel
/-- Cell 14 at j = 3338: u = 11427 + 3338*32768 = 109391011, B = 63009222418, arrivals 182/201. -/
theorem cell14_arrivals :
    iter 182 63009222418 = 1 ∧ iter 201 567083001761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63009222418 ↔ P 567083001761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63009222418 ≠ iter k 567083001761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3338: u = 27811 + 3338*131072 = 437546147, B = 252026580754, arrivals 138/203. -/
theorem cell16_arrivals :
    iter 138 252026580754 = 1 ∧ iter 203 2268239226785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252026580754 ↔ P 2268239226785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 252026580754 ≠ iter k 2268239226785 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3338: u = 224419 + 3338*262144 = 875261091, B = 504150388498, arrivals 85/204. -/
theorem cell17_arrivals :
    iter 85 504150388498 = 1 ∧ iter 204 4537353496481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504150388498 ↔ P 4537353496481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 504150388498 ≠ iter k 4537353496481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3338: u = 93347 + 3338*524288 = 1750166691, B = 1008096014098, arrivals 243/251. -/
theorem cell18_arrivals :
    iter 243 1008096014098 = 1 ∧ iter 251 9072864126881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008096014098 ↔ P 9072864126881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1008096014098 = iter 250 9072864126881 := by
  decide +kernel
/-- Cell 28 at j = 3338: u = 409824419 + 3338*452984832 = 1512473193635, B = 871184559533842, arrivals 191/248. -/
theorem cell28_arrivals :
    iter 191 871184559533842 = 1 ∧ iter 248 7840661035804577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871184559533842 ↔ P 7840661035804577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 871184559533842 ≠ iter k 7840661035804577 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3338: [2, 3, 4, 10, 11, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15385618 ≠ iter k 138470561 ∧
    iter k 30769426 ≠ iter k 276924833 ∧
    iter k 61537042 ≠ iter k 553833377 ∧
    iter k 3937758994 ≠ iter k 35439830945 ∧
    iter k 7876013842 ≠ iter k 70884124577 ∧
    iter k 15754882834 ≠ iter k 141793945505 ∧
    iter k 63009222418 ≠ iter k 567083001761 ∧
    iter k 252026580754 ≠ iter k 2268239226785 ∧
    iter k 504150388498 ≠ iter k 4537353496481 ∧
    iter k 871184559533842 ≠ iter k 7840661035804577 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3338
