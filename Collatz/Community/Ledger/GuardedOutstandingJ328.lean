set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 328.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 328, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 328 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 328.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ328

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










/-- Cell 0 at j = 328: u = 0 + 328*2 = 656, B = 377938, arrivals 60/87. -/
theorem cell0_arrivals :
    iter 60 377938 = 1 ∧ iter 87 3401441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377938 ↔ P 3401441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 377938 ≠ iter k 3401441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 328: u = 1 + 328*4 = 1313, B = 756370, arrivals 61/61. -/
theorem cell1_arrivals :
    iter 61 756370 = 1 ∧ iter 61 6807329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756370 ↔ P 6807329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 10649. -/
theorem cell1_meet : iter 22 756370 = iter 22 6807329 := by
  decide +kernel
/-- Cell 2 at j = 328: u = 7 + 328*8 = 2631, B = 1515538, arrivals 62/138. -/
theorem cell2_arrivals :
    iter 62 1515538 = 1 ∧ iter 138 13639841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1515538 ↔ P 13639841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 1515538 = iter 137 13639841 := by
  decide +kernel
/-- Cell 3 at j = 328: u = 11 + 328*16 = 5259, B = 3029266, arrivals 147/128. -/
theorem cell3_arrivals :
    iter 147 3029266 = 1 ∧ iter 128 27263393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3029266 ↔ P 27263393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3029266 ≠ iter k 27263393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 328: u = 19 + 328*32 = 10515, B = 6056722, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 6056722 = 1 ∧ iter 148 54510497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6056722 ↔ P 54510497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 40, value 172865. -/
theorem cell4_meet : iter 40 6056722 = iter 40 54510497 := by
  decide +kernel
/-- Cell 5 at j = 328: u = 3 + 328*64 = 20995, B = 12093202, arrivals 92/130. -/
theorem cell5_arrivals :
    iter 92 12093202 = 1 ∧ iter 130 108838817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12093202 ↔ P 108838817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 12093202 = iter 129 108838817 := by
  decide +kernel
/-- Cell 6 at j = 328: u = 99 + 328*128 = 42083, B = 24239890, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 24239890 = 1 ∧ iter 150 218159009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24239890 ↔ P 218159009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 3422. -/
theorem cell6_meet : iter 54 24239890 = iter 54 218159009 := by
  decide +kernel
/-- Cell 7 at j = 328: u = 35 + 328*256 = 84003, B = 48385810, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 48385810 = 1 ∧ iter 94 435472289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48385810 ↔ P 435472289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4844045. -/
theorem cell7_meet : iter 16 48385810 = iter 16 435472289 := by
  decide +kernel
/-- Cell 8 at j = 328: u = 419 + 328*512 = 168355, B = 96972562, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 96972562 = 1 ∧ iter 95 872753057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96972562 ↔ P 872753057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 7281155. -/
theorem cell8_meet : iter 18 96972562 = iter 18 872753057 := by
  decide +kernel
/-- Cell 9 at j = 328: u = 675 + 328*1024 = 336547, B = 193851154, arrivals 153/88. -/
theorem cell9_arrivals :
    iter 153 193851154 = 1 ∧ iter 88 1744660385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193851154 ↔ P 1744660385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 193851154 ≠ iter k 1744660385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 328: u = 163 + 328*2048 = 671907, B = 387018514, arrivals 173/173. -/
theorem cell10_arrivals :
    iter 173 387018514 = 1 ∧ iter 173 3483166625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387018514 ↔ P 3483166625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 1298. -/
theorem cell10_meet : iter 80 387018514 = iter 80 3483166625 := by
  decide +kernel
/-- Cell 11 at j = 328: u = 1187 + 328*4096 = 1344675, B = 774532882, arrivals 117/174. -/
theorem cell11_arrivals :
    iter 117 774532882 = 1 ∧ iter 174 6970795937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774532882 ↔ P 6970795937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 774532882 ≠ iter k 6970795937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 328: u = 7331 + 328*8192 = 2694307, B = 1551920914, arrivals 148/175. -/
theorem cell12_arrivals :
    iter 148 1551920914 = 1 ∧ iter 175 13967288225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1551920914 ↔ P 13967288225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1551920914 ≠ iter k 13967288225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 328: u = 3235 + 328*16384 = 5377187, B = 3097259794, arrivals 100/176. -/
theorem cell13_arrivals :
    iter 100 3097259794 = 1 ∧ iter 176 27875338145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3097259794 ↔ P 27875338145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 3097259794 = iter 175 27875338145 := by
  decide +kernel
/-- Cell 14 at j = 328: u = 11427 + 328*32768 = 10759331, B = 6197374738, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 6197374738 = 1 ∧ iter 169 55776372641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6197374738 ↔ P 55776372641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 18404084. -/
theorem cell14_meet : iter 29 6197374738 = iter 29 55776372641 := by
  decide +kernel
/-- Cell 16 at j = 328: u = 27811 + 328*131072 = 43019427, B = 24779190034, arrivals 160/171. -/
theorem cell16_arrivals :
    iter 160 24779190034 = 1 ∧ iter 171 223012710305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24779190034 ↔ P 223012710305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 24779190034 ≠ iter k 223012710305 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 328: u = 224419 + 328*262144 = 86207651, B = 49655607058, arrivals 107/199. -/
theorem cell17_arrivals :
    iter 107 49655607058 = 1 ∧ iter 199 446900463521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49655607058 ↔ P 446900463521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 49655607058 = iter 198 446900463521 := by
  decide +kernel
/-- Cell 18 at j = 328: u = 93347 + 328*524288 = 172059811, B = 99106451218, arrivals 143/227. -/
theorem cell18_arrivals :
    iter 143 99106451218 = 1 ∧ iter 227 891958060961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99106451218 ↔ P 891958060961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 99106451218 = iter 226 891958060961 := by
  decide +kernel
/-- Cell 28 at j = 328: u = 409824419 + 328*452984832 = 148988849315, B = 85817577205522, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 85817577205522 = 1 ∧ iter 186 772358194849697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85817577205522 ↔ P 772358194849697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 26878590164. -/
theorem cell28_meet : iter 37 85817577205522 = iter 37 772358194849697 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 328: [0, 3, 9, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 377938 ≠ iter k 3401441 ∧
    iter k 3029266 ≠ iter k 27263393 ∧
    iter k 193851154 ≠ iter k 1744660385 ∧
    iter k 774532882 ≠ iter k 6970795937 ∧
    iter k 1551920914 ≠ iter k 13967288225 ∧
    iter k 24779190034 ≠ iter k 223012710305 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ328
