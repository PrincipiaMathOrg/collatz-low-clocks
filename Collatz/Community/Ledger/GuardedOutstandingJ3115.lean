set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3115.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3115, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3115 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3115.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3115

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










/-- Cell 0 at j = 3115: u = 0 + 3115*2 = 6230, B = 3588562, arrivals 125/133. -/
theorem cell0_arrivals :
    iter 125 3588562 = 1 ∧ iter 133 32297057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3588562 ↔ P 32297057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3588562 = iter 132 32297057 := by
  decide +kernel
/-- Cell 1 at j = 3115: u = 1 + 3115*4 = 12461, B = 7177618, arrivals 88/88. -/
theorem cell1_arrivals :
    iter 88 7177618 = 1 ∧ iter 88 64598561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7177618 ↔ P 64598561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 2846. -/
theorem cell1_meet : iter 43 7177618 = iter 43 64598561 := by
  decide +kernel
/-- Cell 2 at j = 3115: u = 7 + 3115*8 = 24927, B = 14358034, arrivals 219/219. -/
theorem cell2_arrivals :
    iter 219 14358034 = 1 ∧ iter 219 129222305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14358034 ↔ P 129222305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 30, value 1726859. -/
theorem cell2_meet : iter 30 14358034 = iter 30 129222305 := by
  decide +kernel
/-- Cell 3 at j = 3115: u = 11 + 3115*16 = 49851, B = 28714258, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 28714258 = 1 ∧ iter 174 258428321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28714258 ↔ P 258428321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 1534889. -/
theorem cell3_meet : iter 28 28714258 = iter 28 258428321 := by
  decide +kernel
/-- Cell 4 at j = 3115: u = 19 + 3115*32 = 99699, B = 57426706, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 57426706 = 1 ∧ iter 156 516840353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57426706 ↔ P 516840353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 74, value 1370. -/
theorem cell4_meet : iter 74 57426706 = iter 74 516840353 := by
  decide +kernel
/-- Cell 5 at j = 3115: u = 3 + 3115*64 = 199363, B = 114833170, arrivals 222/222. -/
theorem cell5_arrivals :
    iter 222 114833170 = 1 ∧ iter 222 1033498529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114833170 ↔ P 1033498529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 1638722. -/
theorem cell5_meet : iter 41 114833170 = iter 41 1033498529 := by
  decide +kernel
/-- Cell 6 at j = 3115: u = 99 + 3115*128 = 398819, B = 229719826, arrivals 169/158. -/
theorem cell6_arrivals :
    iter 169 229719826 = 1 ∧ iter 158 2067478433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229719826 ↔ P 2067478433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 229719826 ≠ iter k 2067478433 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3115: u = 35 + 3115*256 = 797475, B = 459345682, arrivals 216/216. -/
theorem cell7_arrivals :
    iter 216 459345682 = 1 ∧ iter 216 4134111137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459345682 ↔ P 4134111137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 232806332. -/
theorem cell7_meet : iter 20 459345682 = iter 20 4134111137 := by
  decide +kernel
/-- Cell 8 at j = 3115: u = 419 + 3115*512 = 1595299, B = 918892306, arrivals 198/106. -/
theorem cell8_arrivals :
    iter 198 918892306 = 1 ∧ iter 106 8270030753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918892306 ↔ P 8270030753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 197, value 2. -/
theorem cell8_meet : iter 197 918892306 = iter 197 8270030753 := by
  decide +kernel
/-- Cell 9 at j = 3115: u = 675 + 3115*1024 = 3190435, B = 1837690642, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1837690642 = 1 ∧ iter 161 16539215777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1837690642 ↔ P 16539215777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 10914626. -/
theorem cell9_meet : iter 28 1837690642 = iter 28 16539215777 := by
  decide +kernel
/-- Cell 10 at j = 3115: u = 163 + 3115*2048 = 6379683, B = 3674697490, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 3674697490 = 1 ∧ iter 108 33072277409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3674697490 ↔ P 33072277409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 14600. -/
theorem cell10_meet : iter 75 3674697490 = iter 75 33072277409 := by
  decide +kernel
/-- Cell 11 at j = 3115: u = 1187 + 3115*4096 = 12760227, B = 7349890834, arrivals 144/201. -/
theorem cell11_arrivals :
    iter 144 7349890834 = 1 ∧ iter 201 66149017505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7349890834 ↔ P 66149017505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7349890834 ≠ iter k 66149017505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3115: u = 7331 + 3115*8192 = 25525411, B = 14702636818, arrivals 159/183. -/
theorem cell12_arrivals :
    iter 159 14702636818 = 1 ∧ iter 183 132323731361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14702636818 ↔ P 132323731361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 14702636818 = iter 182 132323731361 := by
  decide +kernel
/-- Cell 13 at j = 3115: u = 3235 + 3115*16384 = 51039395, B = 29398691602, arrivals 176/146. -/
theorem cell13_arrivals :
    iter 176 29398691602 = 1 ∧ iter 146 264588224417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29398691602 ↔ P 264588224417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 29398691602 = iter 175 264588224417 := by
  decide +kernel
/-- Cell 14 at j = 3115: u = 11427 + 3115*32768 = 102083747, B = 58800238354, arrivals 185/166. -/
theorem cell14_arrivals :
    iter 185 58800238354 = 1 ∧ iter 166 529202145185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58800238354 ↔ P 529202145185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58800238354 ≠ iter k 529202145185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3115: u = 27811 + 3115*131072 = 408317091, B = 235190644498, arrivals 336/111. -/
theorem cell16_arrivals :
    iter 336 235190644498 = 1 ∧ iter 111 2116715800481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235190644498 ↔ P 2116715800481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 235190644498 ≠ iter k 2116715800481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3115: u = 224419 + 3115*262144 = 816802979, B = 470478515986, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 470478515986 = 1 ∧ iter 188 4234306643873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470478515986 ↔ P 4234306643873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 107, value 695. -/
theorem cell17_meet : iter 107 470478515986 = iter 107 4234306643873 := by
  decide +kernel
/-- Cell 18 at j = 3115: u = 93347 + 3115*524288 = 1633250467, B = 940752269074, arrivals 151/165. -/
theorem cell18_arrivals :
    iter 151 940752269074 = 1 ∧ iter 165 8466770421665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940752269074 ↔ P 8466770421665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 940752269074 = iter 164 8466770421665 := by
  decide +kernel
/-- Cell 28 at j = 3115: u = 409824419 + 3115*452984832 = 1411457576099, B = 812999563833106, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 812999563833106 = 1 ∧ iter 270 7316996074497953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812999563833106 ↔ P 7316996074497953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 286465991465. -/
theorem cell28_meet : iter 40 812999563833106 = iter 40 7316996074497953 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3115: [6, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 229719826 ≠ iter k 2067478433 ∧
    iter k 7349890834 ≠ iter k 66149017505 ∧
    iter k 58800238354 ≠ iter k 529202145185 ∧
    iter k 235190644498 ≠ iter k 2116715800481 :=
  ⟨cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3115
