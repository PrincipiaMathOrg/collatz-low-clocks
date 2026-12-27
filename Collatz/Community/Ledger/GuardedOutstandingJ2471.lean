set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2471.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2471, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2471 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2471.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2471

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










/-- Cell 0 at j = 2471: u = 0 + 2471*2 = 4942, B = 2846674, arrivals 131/101. -/
theorem cell0_arrivals :
    iter 131 2846674 = 1 ∧ iter 101 25620065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2846674 ↔ P 25620065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 2846674 = iter 130 25620065 := by
  decide +kernel
/-- Cell 1 at j = 2471: u = 1 + 2471*4 = 9885, B = 5693842, arrivals 159/159. -/
theorem cell1_arrivals :
    iter 159 5693842 = 1 ∧ iter 159 51244577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5693842 ↔ P 51244577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 47. -/
theorem cell1_meet : iter 93 5693842 = iter 93 51244577 := by
  decide +kernel
/-- Cell 2 at j = 2471: u = 7 + 2471*8 = 19775, B = 11390482, arrivals 187/71. -/
theorem cell2_arrivals :
    iter 187 11390482 = 1 ∧ iter 71 102514337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11390482 ↔ P 102514337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 186, value 2. -/
theorem cell2_meet : iter 186 11390482 = iter 186 102514337 := by
  decide +kernel
/-- Cell 3 at j = 2471: u = 11 + 2471*16 = 39547, B = 22779154, arrivals 88/161. -/
theorem cell3_arrivals :
    iter 88 22779154 = 1 ∧ iter 161 205012385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22779154 ↔ P 205012385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22779154 ≠ iter k 205012385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2471: u = 19 + 2471*32 = 79091, B = 45556498, arrivals 108/73. -/
theorem cell4_arrivals :
    iter 108 45556498 = 1 ∧ iter 73 410008481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45556498 ↔ P 410008481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45556498 ≠ iter k 410008481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2471: u = 3 + 2471*64 = 158147, B = 91092754, arrivals 163/163. -/
theorem cell5_arrivals :
    iter 163 91092754 = 1 ∧ iter 163 819834785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91092754 ↔ P 819834785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 684740. -/
theorem cell5_meet : iter 34 91092754 = iter 34 819834785 := by
  decide +kernel
/-- Cell 6 at j = 2471: u = 99 + 2471*128 = 316387, B = 182238994, arrivals 175/164. -/
theorem cell6_arrivals :
    iter 175 182238994 = 1 ∧ iter 164 1640150945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182238994 ↔ P 1640150945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 182238994 ≠ iter k 1640150945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2471: u = 35 + 2471*256 = 632611, B = 364384018, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 364384018 = 1 ∧ iter 127 3279456161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364384018 ↔ P 3279456161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 111, value 74. -/
theorem cell7_meet : iter 111 364384018 = iter 111 3279456161 := by
  decide +kernel
/-- Cell 8 at j = 2471: u = 419 + 2471*512 = 1265571, B = 728968978, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 728968978 = 1 ∧ iter 166 6560720801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728968978 ↔ P 6560720801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 100, value 47. -/
theorem cell8_meet : iter 100 728968978 = iter 100 6560720801 := by
  decide +kernel
/-- Cell 9 at j = 2471: u = 675 + 2471*1024 = 2530979, B = 1457843986, arrivals 167/148. -/
theorem cell9_arrivals :
    iter 167 1457843986 = 1 ∧ iter 148 13120595873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1457843986 ↔ P 13120595873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1457843986 ≠ iter k 13120595873 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2471: u = 163 + 2471*2048 = 5060771, B = 2915004178, arrivals 168/179. -/
theorem cell10_arrivals :
    iter 168 2915004178 = 1 ∧ iter 179 26235037601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2915004178 ↔ P 26235037601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2915004178 ≠ iter k 26235037601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2471: u = 1187 + 2471*4096 = 10122403, B = 5830504210, arrivals 150/169. -/
theorem cell11_arrivals :
    iter 150 5830504210 = 1 ∧ iter 169 52474537889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5830504210 ↔ P 52474537889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5830504210 ≠ iter k 52474537889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2471: u = 7331 + 2471*8192 = 20249763, B = 11663863570, arrivals 170/281. -/
theorem cell12_arrivals :
    iter 170 11663863570 = 1 ∧ iter 281 104974772129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11663863570 ↔ P 104974772129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11663863570 ≠ iter k 104974772129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2471: u = 3235 + 2471*16384 = 40488099, B = 23321145106, arrivals 190/166. -/
theorem cell13_arrivals :
    iter 190 23321145106 = 1 ∧ iter 166 209890305953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23321145106 ↔ P 209890305953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 23321145106 = iter 189 209890305953 := by
  decide +kernel
/-- Cell 14 at j = 2471: u = 11427 + 2471*32768 = 80981155, B = 46645145362, arrivals 153/199. -/
theorem cell14_arrivals :
    iter 153 46645145362 = 1 ∧ iter 199 419806308257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46645145362 ↔ P 419806308257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 46645145362 = iter 198 419806308257 := by
  decide +kernel
/-- Cell 16 at j = 2471: u = 27811 + 2471*131072 = 323906723, B = 186570272530, arrivals 201/201. -/
theorem cell16_arrivals :
    iter 201 186570272530 = 1 ∧ iter 201 1679132452769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186570272530 ↔ P 1679132452769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 277024952. -/
theorem cell16_meet : iter 30 186570272530 = iter 30 1679132452769 := by
  decide +kernel
/-- Cell 17 at j = 2471: u = 224419 + 2471*262144 = 647982243, B = 373237772050, arrivals 175/286. -/
theorem cell17_arrivals :
    iter 175 373237772050 = 1 ∧ iter 286 3359139948449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373237772050 ↔ P 3359139948449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 373237772050 ≠ iter k 3359139948449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2471: u = 93347 + 2471*524288 = 1295608995, B = 746270781202, arrivals 187/176. -/
theorem cell18_arrivals :
    iter 187 746270781202 = 1 ∧ iter 176 6716437030817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746270781202 ↔ P 6716437030817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 746270781202 ≠ iter k 6716437030817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2471: u = 409824419 + 2471*452984832 = 1119735344291, B = 644967558311698, arrivals 276/162. -/
theorem cell28_arrivals :
    iter 276 644967558311698 = 1 ∧ iter 162 5804708024805281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644967558311698 ↔ P 5804708024805281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 275, value 2. -/
theorem cell28_meet : iter 275 644967558311698 = iter 275 5804708024805281 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2471: [3, 4, 6, 9, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22779154 ≠ iter k 205012385 ∧
    iter k 45556498 ≠ iter k 410008481 ∧
    iter k 182238994 ≠ iter k 1640150945 ∧
    iter k 1457843986 ≠ iter k 13120595873 ∧
    iter k 2915004178 ≠ iter k 26235037601 ∧
    iter k 5830504210 ≠ iter k 52474537889 ∧
    iter k 11663863570 ≠ iter k 104974772129 ∧
    iter k 373237772050 ≠ iter k 3359139948449 ∧
    iter k 746270781202 ≠ iter k 6716437030817 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2471
