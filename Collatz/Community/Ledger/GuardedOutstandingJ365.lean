set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 365.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 365, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 365 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 365.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ365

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










/-- Cell 0 at j = 365: u = 0 + 365*2 = 730, B = 420562, arrivals 141/95. -/
theorem cell0_arrivals :
    iter 141 420562 = 1 ∧ iter 95 3785057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420562 ↔ P 3785057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 420562 = iter 140 3785057 := by
  decide +kernel
/-- Cell 1 at j = 365: u = 1 + 365*4 = 1461, B = 841618, arrivals 104/161. -/
theorem cell1_arrivals :
    iter 104 841618 = 1 ∧ iter 161 7574561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841618 ↔ P 7574561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 841618 ≠ iter k 7574561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 365: u = 7 + 365*8 = 2927, B = 1686034, arrivals 73/108. -/
theorem cell2_arrivals :
    iter 73 1686034 = 1 ∧ iter 108 15174305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1686034 ↔ P 15174305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1686034 ≠ iter k 15174305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 365: u = 11 + 365*16 = 5851, B = 3370258, arrivals 155/90. -/
theorem cell3_arrivals :
    iter 155 3370258 = 1 ∧ iter 90 30332321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3370258 ↔ P 30332321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3370258 ≠ iter k 30332321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 365: u = 19 + 365*32 = 11699, B = 6738706, arrivals 145/91. -/
theorem cell4_arrivals :
    iter 145 6738706 = 1 ∧ iter 91 60648353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6738706 ↔ P 60648353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 6738706 = iter 144 60648353 := by
  decide +kernel
/-- Cell 5 at j = 365: u = 3 + 365*64 = 23363, B = 13457170, arrivals 76/203. -/
theorem cell5_arrivals :
    iter 76 13457170 = 1 ∧ iter 203 121114529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13457170 ↔ P 121114529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 13457170 ≠ iter k 121114529 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 365: u = 99 + 365*128 = 46819, B = 26967826, arrivals 120/77. -/
theorem cell6_arrivals :
    iter 120 26967826 = 1 ∧ iter 77 242710433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26967826 ↔ P 242710433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 26967826 ≠ iter k 242710433 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 365: u = 35 + 365*256 = 93475, B = 53841682, arrivals 140/167. -/
theorem cell7_arrivals :
    iter 140 53841682 = 1 ∧ iter 167 484575137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53841682 ↔ P 484575137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 53841682 ≠ iter k 484575137 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 365: u = 419 + 365*512 = 187299, B = 107884306, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 107884306 = 1 ∧ iter 95 970958753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107884306 ↔ P 970958753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 57800. -/
theorem cell8_meet : iter 60 107884306 = iter 60 970958753 := by
  decide +kernel
/-- Cell 9 at j = 365: u = 675 + 365*1024 = 374435, B = 215674642, arrivals 131/153. -/
theorem cell9_arrivals :
    iter 131 215674642 = 1 ∧ iter 153 1941071777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215674642 ↔ P 1941071777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 215674642 = iter 152 1941071777 := by
  decide +kernel
/-- Cell 10 at j = 365: u = 163 + 365*2048 = 747683, B = 430665490, arrivals 143/113. -/
theorem cell10_arrivals :
    iter 143 430665490 = 1 ∧ iter 113 3875989409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430665490 ↔ P 3875989409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 430665490 = iter 142 3875989409 := by
  decide +kernel
/-- Cell 11 at j = 365: u = 1187 + 365*4096 = 1496227, B = 861826834, arrivals 171/209. -/
theorem cell11_arrivals :
    iter 171 861826834 = 1 ∧ iter 209 7756441505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861826834 ↔ P 7756441505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 861826834 = iter 208 7756441505 := by
  decide +kernel
/-- Cell 12 at j = 365: u = 7331 + 365*8192 = 2997411, B = 1726508818, arrivals 153/153. -/
theorem cell12_arrivals :
    iter 153 1726508818 = 1 ∧ iter 153 15538579361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1726508818 ↔ P 15538579361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 119, value 8930. -/
theorem cell12_meet : iter 119 1726508818 = iter 119 15538579361 := by
  decide +kernel
/-- Cell 13 at j = 365: u = 3235 + 365*16384 = 5983395, B = 3446435602, arrivals 89/173. -/
theorem cell13_arrivals :
    iter 89 3446435602 = 1 ∧ iter 173 31017920417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3446435602 ↔ P 31017920417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 3446435602 = iter 172 31017920417 := by
  decide +kernel
/-- Cell 14 at j = 365: u = 11427 + 365*32768 = 11971747, B = 6895726354, arrivals 117/117. -/
theorem cell14_arrivals :
    iter 117 6895726354 = 1 ∧ iter 117 62061537185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6895726354 ↔ P 62061537185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 75, value 27398. -/
theorem cell14_meet : iter 75 6895726354 = iter 75 62061537185 := by
  decide +kernel
/-- Cell 16 at j = 365: u = 27811 + 365*131072 = 47869091, B = 27572596498, arrivals 87/214. -/
theorem cell16_arrivals :
    iter 87 27572596498 = 1 ∧ iter 214 248153368481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27572596498 ↔ P 248153368481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 27572596498 ≠ iter k 248153368481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 365: u = 224419 + 365*262144 = 95906979, B = 55242419986, arrivals 88/139. -/
theorem cell17_arrivals :
    iter 88 55242419986 = 1 ∧ iter 139 497181779873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55242419986 ↔ P 497181779873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 55242419986 ≠ iter k 497181779873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 365: u = 93347 + 365*524288 = 191458467, B = 110280077074, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 110280077074 = 1 ∧ iter 189 992520693665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110280077074 ↔ P 992520693665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 778916. -/
theorem cell18_meet : iter 71 110280077074 = iter 71 992520693665 := by
  decide +kernel
/-- Cell 28 at j = 365: u = 409824419 + 365*452984832 = 165749288099, B = 95471589945106, arrivals 202/167. -/
theorem cell28_arrivals :
    iter 202 95471589945106 = 1 ∧ iter 167 859244309505953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95471589945106 ↔ P 859244309505953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 95471589945106 ≠ iter k 859244309505953 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 365: [1, 2, 3, 5, 6, 7, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 841618 ≠ iter k 7574561 ∧
    iter k 1686034 ≠ iter k 15174305 ∧
    iter k 3370258 ≠ iter k 30332321 ∧
    iter k 13457170 ≠ iter k 121114529 ∧
    iter k 26967826 ≠ iter k 242710433 ∧
    iter k 53841682 ≠ iter k 484575137 ∧
    iter k 27572596498 ≠ iter k 248153368481 ∧
    iter k 55242419986 ≠ iter k 497181779873 ∧
    iter k 95471589945106 ≠ iter k 859244309505953 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ365
