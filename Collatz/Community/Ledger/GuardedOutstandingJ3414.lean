set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3414.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3414, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3414 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3414.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3414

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










/-- Cell 0 at j = 3414: u = 0 + 3414*2 = 6828, B = 3933010, arrivals 160/206. -/
theorem cell0_arrivals :
    iter 160 3933010 = 1 ∧ iter 206 35397089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3933010 ↔ P 35397089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 205, value 2. -/
theorem cell0_meet : iter 205 3933010 = iter 205 35397089 := by
  decide +kernel
/-- Cell 1 at j = 3414: u = 1 + 3414*4 = 13657, B = 7866514, arrivals 169/123. -/
theorem cell1_arrivals :
    iter 169 7866514 = 1 ∧ iter 123 70798625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7866514 ↔ P 70798625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 7866514 = iter 168 70798625 := by
  decide +kernel
/-- Cell 2 at j = 3414: u = 7 + 3414*8 = 27319, B = 15735826, arrivals 124/162. -/
theorem cell2_arrivals :
    iter 124 15735826 = 1 ∧ iter 162 141622433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15735826 ↔ P 141622433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15735826 = iter 161 141622433 := by
  decide +kernel
/-- Cell 3 at j = 3414: u = 11 + 3414*16 = 54635, B = 31469842, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 31469842 = 1 ∧ iter 171 283228577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31469842 ↔ P 283228577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 13322. -/
theorem cell3_meet : iter 54 31469842 = iter 54 283228577 := by
  decide +kernel
/-- Cell 4 at j = 3414: u = 19 + 3414*32 = 109267, B = 62937874, arrivals 107/186. -/
theorem cell4_arrivals :
    iter 107 62937874 = 1 ∧ iter 186 566440865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62937874 ↔ P 566440865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62937874 ≠ iter k 566440865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3414: u = 3 + 3414*64 = 218499, B = 125855506, arrivals 165/89. -/
theorem cell5_arrivals :
    iter 165 125855506 = 1 ∧ iter 89 1132699553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125855506 ↔ P 1132699553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 125855506 = iter 164 1132699553 := by
  decide +kernel
/-- Cell 6 at j = 3414: u = 99 + 3414*128 = 437091, B = 251764498, arrivals 139/193. -/
theorem cell6_arrivals :
    iter 139 251764498 = 1 ∧ iter 193 2265880481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251764498 ↔ P 2265880481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 251764498 = iter 192 2265880481 := by
  decide +kernel
/-- Cell 7 at j = 3414: u = 35 + 3414*256 = 874019, B = 503435026, arrivals 91/102. -/
theorem cell7_arrivals :
    iter 91 503435026 = 1 ∧ iter 102 4530915233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503435026 ↔ P 4530915233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 503435026 ≠ iter k 4530915233 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3414: u = 419 + 3414*512 = 1748387, B = 1007070994, arrivals 195/138. -/
theorem cell8_arrivals :
    iter 195 1007070994 = 1 ∧ iter 138 9063638945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007070994 ↔ P 9063638945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1007070994 ≠ iter k 9063638945 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3414: u = 675 + 3414*1024 = 3496611, B = 2014048018, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 2014048018 = 1 ∧ iter 191 18126432161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2014048018 ↔ P 18126432161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 60557969. -/
theorem cell9_meet : iter 32 2014048018 = iter 32 18126432161 := by
  decide +kernel
/-- Cell 10 at j = 3414: u = 163 + 3414*2048 = 6992035, B = 4027412242, arrivals 170/216. -/
theorem cell10_arrivals :
    iter 170 4027412242 = 1 ∧ iter 216 36246710177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4027412242 ↔ P 36246710177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 4027412242 = iter 215 36246710177 := by
  decide +kernel
/-- Cell 11 at j = 3414: u = 1187 + 3414*4096 = 13984931, B = 8055320338, arrivals 109/255. -/
theorem cell11_arrivals :
    iter 109 8055320338 = 1 ∧ iter 255 72497883041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8055320338 ↔ P 72497883041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 254, value 2. -/
theorem cell11_meet : iter 254 8055320338 = iter 254 72497883041 := by
  decide +kernel
/-- Cell 12 at j = 3414: u = 7331 + 3414*8192 = 27974819, B = 16113495826, arrivals 180/210. -/
theorem cell12_arrivals :
    iter 180 16113495826 = 1 ∧ iter 210 145021462433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16113495826 ↔ P 145021462433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 16113495826 = iter 209 145021462433 := by
  decide +kernel
/-- Cell 13 at j = 3414: u = 3235 + 3414*16384 = 55938211, B = 32220409618, arrivals 173/195. -/
theorem cell13_arrivals :
    iter 173 32220409618 = 1 ∧ iter 195 289983686561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32220409618 ↔ P 289983686561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 32220409618 = iter 194 289983686561 := by
  decide +kernel
/-- Cell 14 at j = 3414: u = 11427 + 3414*32768 = 111881379, B = 64443674386, arrivals 117/117. -/
theorem cell14_arrivals :
    iter 117 64443674386 = 1 ∧ iter 117 579993069473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64443674386 ↔ P 579993069473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 64010. -/
theorem cell14_meet : iter 77 64443674386 = iter 77 579993069473 := by
  decide +kernel
/-- Cell 16 at j = 3414: u = 27811 + 3414*131072 = 447507619, B = 257764388626, arrivals 222/222. -/
theorem cell16_arrivals :
    iter 222 257764388626 = 1 ∧ iter 222 2319879497633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257764388626 ↔ P 2319879497633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 108, value 46190. -/
theorem cell16_meet : iter 108 257764388626 = iter 108 2319879497633 := by
  decide +kernel
/-- Cell 17 at j = 3414: u = 224419 + 3414*262144 = 895184035, B = 515626004242, arrivals 120/204. -/
theorem cell17_arrivals :
    iter 120 515626004242 = 1 ∧ iter 204 4640634038177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515626004242 ↔ P 4640634038177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 515626004242 = iter 203 4640634038177 := by
  decide +kernel
/-- Cell 18 at j = 3414: u = 93347 + 3414*524288 = 1790012579, B = 1031047245586, arrivals 178/224. -/
theorem cell18_arrivals :
    iter 178 1031047245586 = 1 ∧ iter 224 9279425210273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031047245586 ↔ P 9279425210273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1031047245586 = iter 223 9279425210273 := by
  decide +kernel
/-- Cell 28 at j = 3414: u = 409824419 + 3414*452984832 = 1546900040867, B = 891014423539474, arrivals 210/153. -/
theorem cell28_arrivals :
    iter 210 891014423539474 = 1 ∧ iter 153 8019129811855265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891014423539474 ↔ P 8019129811855265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 891014423539474 ≠ iter k 8019129811855265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3414: [4, 7, 8, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 62937874 ≠ iter k 566440865 ∧
    iter k 503435026 ≠ iter k 4530915233 ∧
    iter k 1007070994 ≠ iter k 9063638945 ∧
    iter k 891014423539474 ≠ iter k 8019129811855265 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3414
