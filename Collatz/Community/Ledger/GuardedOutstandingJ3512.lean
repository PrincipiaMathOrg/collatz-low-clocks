set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3512.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3512, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3512 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3512.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3512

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










/-- Cell 0 at j = 3512: u = 0 + 3512*2 = 7024, B = 4045906, arrivals 103/92. -/
theorem cell0_arrivals :
    iter 103 4045906 = 1 ∧ iter 92 36413153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4045906 ↔ P 36413153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4045906 ≠ iter k 36413153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3512: u = 1 + 3512*4 = 14049, B = 8092306, arrivals 104/123. -/
theorem cell1_arrivals :
    iter 104 8092306 = 1 ∧ iter 123 72830753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8092306 ↔ P 72830753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8092306 ≠ iter k 72830753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3512: u = 7 + 3512*8 = 28103, B = 16187410, arrivals 124/151. -/
theorem cell2_arrivals :
    iter 124 16187410 = 1 ∧ iter 151 145686689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16187410 ↔ P 145686689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16187410 ≠ iter k 145686689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3512: u = 11 + 3512*16 = 56203, B = 32373010, arrivals 79/236. -/
theorem cell3_arrivals :
    iter 79 32373010 = 1 ∧ iter 236 291357089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32373010 ↔ P 291357089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32373010 ≠ iter k 291357089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3512: u = 19 + 3512*32 = 112403, B = 64744210, arrivals 80/80. -/
theorem cell4_arrivals :
    iter 80 64744210 = 1 ∧ iter 80 582697889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64744210 ↔ P 582697889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 59, value 857. -/
theorem cell4_meet : iter 59 64744210 = iter 59 582697889 := by
  decide +kernel
/-- Cell 5 at j = 3512: u = 3 + 3512*64 = 224771, B = 129468178, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 129468178 = 1 ∧ iter 97 1165213601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129468178 ↔ P 1165213601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 31142576. -/
theorem cell5_meet : iter 29 129468178 = iter 29 1165213601 := by
  decide +kernel
/-- Cell 6 at j = 3512: u = 99 + 3512*128 = 449635, B = 258989842, arrivals 239/239. -/
theorem cell6_arrivals :
    iter 239 258989842 = 1 ∧ iter 239 2330908577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258989842 ↔ P 2330908577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 27688007. -/
theorem cell6_meet : iter 27 258989842 = iter 27 2330908577 := by
  decide +kernel
/-- Cell 7 at j = 3512: u = 35 + 3512*256 = 899107, B = 517885714, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 517885714 = 1 ∧ iter 110 4660971425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517885714 ↔ P 4660971425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51847049. -/
theorem cell7_meet : iter 16 517885714 = iter 16 4660971425 := by
  decide +kernel
/-- Cell 8 at j = 3512: u = 419 + 3512*512 = 1798563, B = 1035972370, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1035972370 = 1 ∧ iter 138 9323751329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035972370 ↔ P 9323751329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 77785661. -/
theorem cell8_meet : iter 18 1035972370 = iter 18 9323751329 := by
  decide +kernel
/-- Cell 9 at j = 3512: u = 675 + 3512*1024 = 3596963, B = 2071850770, arrivals 85/101. -/
theorem cell9_arrivals :
    iter 85 2071850770 = 1 ∧ iter 101 18646656929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2071850770 ↔ P 18646656929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 2. -/
theorem cell9_meet : iter 100 2071850770 = iter 100 18646656929 := by
  decide +kernel
/-- Cell 10 at j = 3512: u = 163 + 3512*2048 = 7192739, B = 4143017746, arrivals 113/154. -/
theorem cell10_arrivals :
    iter 113 4143017746 = 1 ∧ iter 154 37287159713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4143017746 ↔ P 37287159713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4143017746 ≠ iter k 37287159713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3512: u = 1187 + 3512*4096 = 14386339, B = 8286531346, arrivals 179/114. -/
theorem cell11_arrivals :
    iter 179 8286531346 = 1 ∧ iter 114 74578782113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8286531346 ↔ P 74578782113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8286531346 ≠ iter k 74578782113 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3512: u = 7331 + 3512*8192 = 28777635, B = 16575917842, arrivals 161/142. -/
theorem cell12_arrivals :
    iter 161 16575917842 = 1 ∧ iter 142 149183260577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16575917842 ↔ P 149183260577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16575917842 ≠ iter k 149183260577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3512: u = 3235 + 3512*16384 = 57543843, B = 33145253650, arrivals 162/192. -/
theorem cell13_arrivals :
    iter 162 33145253650 = 1 ∧ iter 192 298307282849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33145253650 ↔ P 298307282849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 33145253650 = iter 191 298307282849 := by
  decide +kernel
/-- Cell 14 at j = 3512: u = 11427 + 3512*32768 = 115092643, B = 66293362450, arrivals 117/158. -/
theorem cell14_arrivals :
    iter 117 66293362450 = 1 ∧ iter 158 596640262049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66293362450 ↔ P 596640262049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66293362450 ≠ iter k 596640262049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3512: u = 27811 + 3512*131072 = 460352675, B = 265163140882, arrivals 260/260. -/
theorem cell16_arrivals :
    iter 260 265163140882 = 1 ∧ iter 260 2386468267937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265163140882 ↔ P 2386468267937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 62288039. -/
theorem cell16_meet : iter 39 265163140882 = iter 39 2386468267937 := by
  decide +kernel
/-- Cell 17 at j = 3512: u = 224419 + 3512*262144 = 920874147, B = 530423508754, arrivals 166/147. -/
theorem cell17_arrivals :
    iter 166 530423508754 = 1 ∧ iter 147 4773811578785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530423508754 ↔ P 4773811578785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 530423508754 ≠ iter k 4773811578785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3512: u = 93347 + 3512*524288 = 1841392803, B = 1060642254610, arrivals 186/162. -/
theorem cell18_arrivals :
    iter 186 1060642254610 = 1 ∧ iter 162 9545780291489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060642254610 ↔ P 9545780291489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 1060642254610 = iter 185 9545780291489 := by
  decide +kernel
/-- Cell 28 at j = 3512: u = 409824419 + 3512*452984832 = 1591292554403, B = 916584511336210, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 916584511336210 = 1 ∧ iter 167 8249260602025889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916584511336210 ↔ P 8249260602025889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 24249715238. -/
theorem cell28_meet : iter 58 916584511336210 = iter 58 8249260602025889 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3512: [0, 1, 2, 3, 10, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4045906 ≠ iter k 36413153 ∧
    iter k 8092306 ≠ iter k 72830753 ∧
    iter k 16187410 ≠ iter k 145686689 ∧
    iter k 32373010 ≠ iter k 291357089 ∧
    iter k 4143017746 ≠ iter k 37287159713 ∧
    iter k 8286531346 ≠ iter k 74578782113 ∧
    iter k 16575917842 ≠ iter k 149183260577 ∧
    iter k 66293362450 ≠ iter k 596640262049 ∧
    iter k 530423508754 ≠ iter k 4773811578785 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3512
