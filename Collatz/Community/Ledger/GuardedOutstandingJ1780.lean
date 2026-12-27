set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1780.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1780, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1780 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1780.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1780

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










/-- Cell 0 at j = 1780: u = 0 + 1780*2 = 3560, B = 2050642, arrivals 129/148. -/
theorem cell0_arrivals :
    iter 129 2050642 = 1 ∧ iter 148 18455777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2050642 ↔ P 18455777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2050642 ≠ iter k 18455777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1780: u = 1 + 1780*4 = 7121, B = 4101778, arrivals 57/57. -/
theorem cell1_arrivals :
    iter 57 4101778 = 1 ∧ iter 57 36916001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4101778 ↔ P 36916001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 18272. -/
theorem cell1_meet : iter 30 4101778 = iter 30 36916001 := by
  decide +kernel
/-- Cell 2 at j = 1780: u = 7 + 1780*8 = 14247, B = 8206354, arrivals 123/142. -/
theorem cell2_arrivals :
    iter 123 8206354 = 1 ∧ iter 142 73857185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8206354 ↔ P 73857185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8206354 ≠ iter k 73857185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1780: u = 11 + 1780*16 = 28491, B = 16410898, arrivals 127/143. -/
theorem cell3_arrivals :
    iter 127 16410898 = 1 ∧ iter 143 147698081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16410898 ↔ P 147698081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 16410898 = iter 142 147698081 := by
  decide +kernel
/-- Cell 4 at j = 1780: u = 19 + 1780*32 = 56979, B = 32819986, arrivals 133/128. -/
theorem cell4_arrivals :
    iter 133 32819986 = 1 ∧ iter 128 295379873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32819986 ↔ P 295379873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32819986 ≠ iter k 295379873 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1780: u = 3 + 1780*64 = 113923, B = 65619730, arrivals 88/153. -/
theorem cell5_arrivals :
    iter 88 65619730 = 1 ∧ iter 153 590577569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65619730 ↔ P 590577569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 65619730 ≠ iter k 590577569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1780: u = 99 + 1780*128 = 227939, B = 131292946, arrivals 135/146. -/
theorem cell6_arrivals :
    iter 135 131292946 = 1 ∧ iter 146 1181636513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131292946 ↔ P 1181636513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 131292946 ≠ iter k 1181636513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1780: u = 35 + 1780*256 = 455715, B = 262491922, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 262491922 = 1 ∧ iter 90 2362427297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262491922 ↔ P 2362427297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26278832. -/
theorem cell7_meet : iter 16 262491922 = iter 16 2362427297 := by
  decide +kernel
/-- Cell 8 at j = 1780: u = 419 + 1780*512 = 911779, B = 525184786, arrivals 278/137. -/
theorem cell8_arrivals :
    iter 278 525184786 = 1 ∧ iter 137 4726663073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525184786 ↔ P 4726663073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 525184786 ≠ iter k 4726663073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1780: u = 675 + 1780*1024 = 1823395, B = 1050275602, arrivals 119/149. -/
theorem cell9_arrivals :
    iter 119 1050275602 = 1 ∧ iter 149 9452480417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050275602 ↔ P 9452480417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 1050275602 = iter 148 9452480417 := by
  decide +kernel
/-- Cell 10 at j = 1780: u = 163 + 1780*2048 = 3645603, B = 2099867410, arrivals 134/223. -/
theorem cell10_arrivals :
    iter 134 2099867410 = 1 ∧ iter 223 18898806689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2099867410 ↔ P 18898806689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2099867410 ≠ iter k 18898806689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1780: u = 1187 + 1780*4096 = 7292067, B = 4200230674, arrivals 151/151. -/
theorem cell11_arrivals :
    iter 151 4200230674 = 1 ∧ iter 151 37802076065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4200230674 ↔ P 37802076065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 44349329. -/
theorem cell11_meet : iter 24 4200230674 = iter 24 37802076065 := by
  decide +kernel
/-- Cell 12 at j = 1780: u = 7331 + 1780*8192 = 14589091, B = 8403316498, arrivals 133/220. -/
theorem cell12_arrivals :
    iter 133 8403316498 = 1 ∧ iter 220 75629848481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8403316498 ↔ P 75629848481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8403316498 ≠ iter k 75629848481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1780: u = 3235 + 1780*16384 = 29166755, B = 16800050962, arrivals 226/226. -/
theorem cell13_arrivals :
    iter 226 16800050962 = 1 ∧ iter 226 151200458657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16800050962 ↔ P 151200458657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 92, value 811883. -/
theorem cell13_meet : iter 92 16800050962 = iter 92 151200458657 := by
  decide +kernel
/-- Cell 14 at j = 1780: u = 11427 + 1780*32768 = 58338467, B = 33602957074, arrivals 208/154. -/
theorem cell14_arrivals :
    iter 208 33602957074 = 1 ∧ iter 154 302426613665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33602957074 ↔ P 302426613665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 33602957074 = iter 207 302426613665 := by
  decide +kernel
/-- Cell 16 at j = 1780: u = 27811 + 1780*131072 = 233335971, B = 134401519378, arrivals 229/156. -/
theorem cell16_arrivals :
    iter 229 134401519378 = 1 ∧ iter 156 1209613674401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134401519378 ↔ P 1209613674401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 134401519378 ≠ iter k 1209613674401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1780: u = 224419 + 1780*262144 = 466840739, B = 268900265746, arrivals 176/268. -/
theorem cell17_arrivals :
    iter 176 268900265746 = 1 ∧ iter 268 2420102391713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268900265746 ↔ P 2420102391713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 267, value 2. -/
theorem cell17_meet : iter 267 268900265746 = iter 267 2420102391713 := by
  decide +kernel
/-- Cell 18 at j = 1780: u = 93347 + 1780*524288 = 933325987, B = 537595768594, arrivals 231/231. -/
theorem cell18_arrivals :
    iter 231 537595768594 = 1 ∧ iter 231 4838361917345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537595768594 ↔ P 4838361917345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 47. -/
theorem cell18_meet : iter 165 537595768594 = iter 165 4838361917345 := by
  decide +kernel
/-- Cell 28 at j = 1780: u = 409824419 + 1780*452984832 = 806722825379, B = 464672347418386, arrivals 152/152. -/
theorem cell28_arrivals :
    iter 152 464672347418386 = 1 ∧ iter 152 4182051126765473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464672347418386 ↔ P 4182051126765473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 95, value 1283483. -/
theorem cell28_meet : iter 95 464672347418386 = iter 95 4182051126765473 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1780: [0, 2, 4, 5, 6, 8, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2050642 ≠ iter k 18455777 ∧
    iter k 8206354 ≠ iter k 73857185 ∧
    iter k 32819986 ≠ iter k 295379873 ∧
    iter k 65619730 ≠ iter k 590577569 ∧
    iter k 131292946 ≠ iter k 1181636513 ∧
    iter k 525184786 ≠ iter k 4726663073 ∧
    iter k 2099867410 ≠ iter k 18898806689 ∧
    iter k 8403316498 ≠ iter k 75629848481 ∧
    iter k 134401519378 ≠ iter k 1209613674401 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1780
