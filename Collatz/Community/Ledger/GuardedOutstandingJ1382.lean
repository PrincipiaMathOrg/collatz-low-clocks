set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1382.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1382, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1382 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1382.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1382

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










/-- Cell 0 at j = 1382: u = 0 + 1382*2 = 2764, B = 1592146, arrivals 70/97. -/
theorem cell0_arrivals :
    iter 70 1592146 = 1 ∧ iter 97 14329313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1592146 ↔ P 14329313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1592146 ≠ iter k 14329313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1382: u = 1 + 1382*4 = 5529, B = 3184786, arrivals 174/174. -/
theorem cell1_arrivals :
    iter 174 3184786 = 1 ∧ iter 174 28663073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3184786 ↔ P 28663073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 56747. -/
theorem cell1_meet : iter 28 3184786 = iter 28 28663073 := by
  decide +kernel
/-- Cell 2 at j = 1382: u = 7 + 1382*8 = 11063, B = 6372370, arrivals 91/91. -/
theorem cell2_arrivals :
    iter 91 6372370 = 1 ∧ iter 91 57351329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6372370 ↔ P 57351329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 78, value 29. -/
theorem cell2_meet : iter 78 6372370 = iter 78 57351329 := by
  decide +kernel
/-- Cell 3 at j = 1382: u = 11 + 1382*16 = 22123, B = 12742930, arrivals 100/222. -/
theorem cell3_arrivals :
    iter 100 12742930 = 1 ∧ iter 222 114686369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12742930 ↔ P 114686369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 221, value 2. -/
theorem cell3_meet : iter 221 12742930 = iter 221 114686369 := by
  decide +kernel
/-- Cell 4 at j = 1382: u = 19 + 1382*32 = 44243, B = 25484050, arrivals 242/101. -/
theorem cell4_arrivals :
    iter 242 25484050 = 1 ∧ iter 101 229356449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25484050 ↔ P 229356449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25484050 ≠ iter k 229356449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1382: u = 3 + 1382*64 = 88451, B = 50947858, arrivals 75/140. -/
theorem cell5_arrivals :
    iter 75 50947858 = 1 ∧ iter 140 458530721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50947858 ↔ P 458530721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50947858 ≠ iter k 458530721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1382: u = 99 + 1382*128 = 176995, B = 101949202, arrivals 160/217. -/
theorem cell6_arrivals :
    iter 160 101949202 = 1 ∧ iter 217 917542817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101949202 ↔ P 917542817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 101949202 ≠ iter k 917542817 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1382: u = 35 + 1382*256 = 353827, B = 203804434, arrivals 104/77. -/
theorem cell7_arrivals :
    iter 104 203804434 = 1 ∧ iter 77 1834239905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203804434 ↔ P 1834239905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 203804434 ≠ iter k 1834239905 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1382: u = 419 + 1382*512 = 708003, B = 407809810, arrivals 219/181. -/
theorem cell8_arrivals :
    iter 219 407809810 = 1 ∧ iter 181 3670288289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407809810 ↔ P 3670288289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 218, value 2. -/
theorem cell8_meet : iter 218 407809810 = iter 218 3670288289 := by
  decide +kernel
/-- Cell 9 at j = 1382: u = 675 + 1382*1024 = 1415843, B = 815525650, arrivals 182/228. -/
theorem cell9_arrivals :
    iter 182 815525650 = 1 ∧ iter 228 7339730849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815525650 ↔ P 7339730849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 227, value 2. -/
theorem cell9_meet : iter 227 815525650 = iter 227 7339730849 := by
  decide +kernel
/-- Cell 10 at j = 1382: u = 163 + 1382*2048 = 2830499, B = 1630367506, arrivals 107/118. -/
theorem cell10_arrivals :
    iter 107 1630367506 = 1 ∧ iter 118 14673307553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1630367506 ↔ P 14673307553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1630367506 ≠ iter k 14673307553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1382: u = 1187 + 1382*4096 = 5661859, B = 3261230866, arrivals 84/111. -/
theorem cell11_arrivals :
    iter 84 3261230866 = 1 ∧ iter 111 29351077793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3261230866 ↔ P 29351077793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3261230866 ≠ iter k 29351077793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1382: u = 7331 + 1382*8192 = 11328675, B = 6525316882, arrivals 109/147. -/
theorem cell12_arrivals :
    iter 109 6525316882 = 1 ∧ iter 147 58727851937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6525316882 ↔ P 58727851937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 6525316882 = iter 146 58727851937 := by
  decide +kernel
/-- Cell 13 at j = 1382: u = 3235 + 1382*16384 = 22645923, B = 13044051730, arrivals 148/86. -/
theorem cell13_arrivals :
    iter 148 13044051730 = 1 ∧ iter 86 117396465569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13044051730 ↔ P 117396465569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 147, value 2. -/
theorem cell13_meet : iter 147 13044051730 = iter 147 117396465569 := by
  decide +kernel
/-- Cell 14 at j = 1382: u = 11427 + 1382*32768 = 45296803, B = 26090958610, arrivals 149/252. -/
theorem cell14_arrivals :
    iter 149 26090958610 = 1 ∧ iter 252 234818627489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26090958610 ↔ P 234818627489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26090958610 ≠ iter k 234818627489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1382: u = 27811 + 1382*131072 = 181169315, B = 104353525522, arrivals 208/200. -/
theorem cell16_arrivals :
    iter 208 104353525522 = 1 ∧ iter 200 939181729697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104353525522 ↔ P 939181729697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 104353525522 = iter 207 939181729697 := by
  decide +kernel
/-- Cell 17 at j = 1382: u = 224419 + 1382*262144 = 362507427, B = 208804278034, arrivals 114/236. -/
theorem cell17_arrivals :
    iter 114 208804278034 = 1 ∧ iter 236 1879238502305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208804278034 ↔ P 1879238502305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 235, value 2. -/
theorem cell17_meet : iter 235 208804278034 = iter 235 1879238502305 := by
  decide +kernel
/-- Cell 18 at j = 1382: u = 93347 + 1382*524288 = 724659363, B = 417403793170, arrivals 202/153. -/
theorem cell18_arrivals :
    iter 202 417403793170 = 1 ∧ iter 153 3756634138529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417403793170 ↔ P 3756634138529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 417403793170 ≠ iter k 3756634138529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1382: u = 409824419 + 1382*452984832 = 626434862243, B = 360826480652050, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 360826480652050 = 1 ∧ iter 234 3247438325868449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360826480652050 ↔ P 3247438325868449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 45873711173. -/
theorem cell28_meet : iter 70 360826480652050 = iter 70 3247438325868449 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1382: [0, 4, 5, 6, 7, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1592146 ≠ iter k 14329313 ∧
    iter k 25484050 ≠ iter k 229356449 ∧
    iter k 50947858 ≠ iter k 458530721 ∧
    iter k 101949202 ≠ iter k 917542817 ∧
    iter k 203804434 ≠ iter k 1834239905 ∧
    iter k 1630367506 ≠ iter k 14673307553 ∧
    iter k 3261230866 ≠ iter k 29351077793 ∧
    iter k 26090958610 ≠ iter k 234818627489 ∧
    iter k 417403793170 ≠ iter k 3756634138529 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1382
