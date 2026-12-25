set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2740.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2740, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2740 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2740.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2740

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










/-- Cell 0 at j = 2740: u = 0 + 2740*2 = 5480, B = 3156562, arrivals 63/147. -/
theorem cell0_arrivals :
    iter 63 3156562 = 1 ∧ iter 147 28409057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3156562 ↔ P 28409057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 3156562 = iter 146 28409057 := by
  decide +kernel
/-- Cell 1 at j = 2740: u = 1 + 2740*4 = 10961, B = 6313618, arrivals 64/129. -/
theorem cell1_arrivals :
    iter 64 6313618 = 1 ∧ iter 129 56822561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6313618 ↔ P 56822561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6313618 ≠ iter k 56822561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2740: u = 7 + 2740*8 = 21927, B = 12630034, arrivals 73/87. -/
theorem cell2_arrivals :
    iter 73 12630034 = 1 ∧ iter 87 113670305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12630034 ↔ P 113670305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 86, value 2. -/
theorem cell2_meet : iter 86 12630034 = iter 86 113670305 := by
  decide +kernel
/-- Cell 3 at j = 2740: u = 11 + 2740*16 = 43851, B = 25258258, arrivals 261/188. -/
theorem cell3_arrivals :
    iter 261 25258258 = 1 ∧ iter 188 227324321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25258258 ↔ P 227324321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25258258 ≠ iter k 227324321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2740: u = 19 + 2740*32 = 87699, B = 50514706, arrivals 178/178. -/
theorem cell4_arrivals :
    iter 178 50514706 = 1 ∧ iter 178 454632353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50514706 ↔ P 454632353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 2278307. -/
theorem cell4_meet : iter 33 50514706 = iter 33 454632353 := by
  decide +kernel
/-- Cell 5 at j = 2740: u = 3 + 2740*64 = 175363, B = 101009170, arrivals 301/114. -/
theorem cell5_arrivals :
    iter 301 101009170 = 1 ∧ iter 114 909082529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101009170 ↔ P 909082529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101009170 ≠ iter k 909082529 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2740: u = 99 + 2740*128 = 350819, B = 202071826, arrivals 91/134. -/
theorem cell6_arrivals :
    iter 91 202071826 = 1 ∧ iter 134 1818646433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202071826 ↔ P 1818646433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 202071826 ≠ iter k 1818646433 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2740: u = 35 + 2740*256 = 701475, B = 404049682, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 404049682 = 1 ∧ iter 135 3636447137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404049682 ↔ P 3636447137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40450592. -/
theorem cell7_meet : iter 16 404049682 = iter 16 3636447137 := by
  decide +kernel
/-- Cell 8 at j = 2740: u = 419 + 2740*512 = 1403299, B = 808300306, arrivals 193/109. -/
theorem cell8_arrivals :
    iter 193 808300306 = 1 ∧ iter 109 7274702753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808300306 ↔ P 7274702753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 192, value 2. -/
theorem cell8_meet : iter 192 808300306 = iter 192 7274702753 := by
  decide +kernel
/-- Cell 9 at j = 2740: u = 675 + 2740*1024 = 2806435, B = 1616506642, arrivals 267/267. -/
theorem cell9_arrivals :
    iter 267 1616506642 = 1 ∧ iter 267 14548559777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1616506642 ↔ P 14548559777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 328082258. -/
theorem cell9_meet : iter 34 1616506642 = iter 34 14548559777 := by
  decide +kernel
/-- Cell 10 at j = 2740: u = 163 + 2740*2048 = 5611683, B = 3232329490, arrivals 95/184. -/
theorem cell10_arrivals :
    iter 95 3232329490 = 1 ∧ iter 184 29090965409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3232329490 ↔ P 29090965409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3232329490 ≠ iter k 29090965409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2740: u = 1187 + 2740*4096 = 11224227, B = 6465154834, arrivals 120/120. -/
theorem cell11_arrivals :
    iter 120 6465154834 = 1 ∧ iter 120 58186393505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6465154834 ↔ P 58186393505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 68264174. -/
theorem cell11_meet : iter 24 6465154834 = iter 24 58186393505 := by
  decide +kernel
/-- Cell 12 at j = 2740: u = 7331 + 2740*8192 = 22453411, B = 12933164818, arrivals 83/270. -/
theorem cell12_arrivals :
    iter 83 12933164818 = 1 ∧ iter 270 116398483361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12933164818 ↔ P 116398483361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12933164818 ≠ iter k 116398483361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2740: u = 3235 + 2740*16384 = 44895395, B = 25859747602, arrivals 141/179. -/
theorem cell13_arrivals :
    iter 141 25859747602 = 1 ∧ iter 179 232737728417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25859747602 ↔ P 232737728417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 25859747602 = iter 178 232737728417 := by
  decide +kernel
/-- Cell 14 at j = 2740: u = 11427 + 2740*32768 = 89795747, B = 51722350354, arrivals 215/169. -/
theorem cell14_arrivals :
    iter 215 51722350354 = 1 ∧ iter 169 465501153185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51722350354 ↔ P 465501153185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 51722350354 = iter 214 465501153185 := by
  decide +kernel
/-- Cell 16 at j = 2740: u = 27811 + 2740*131072 = 359165091, B = 206879092498, arrivals 133/144. -/
theorem cell16_arrivals :
    iter 133 206879092498 = 1 ∧ iter 144 1861911832481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206879092498 ↔ P 1861911832481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 206879092498 ≠ iter k 1861911832481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2740: u = 224419 + 2740*262144 = 718498979, B = 413855411986, arrivals 145/153. -/
theorem cell17_arrivals :
    iter 145 413855411986 = 1 ∧ iter 153 3724698707873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413855411986 ↔ P 3724698707873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 413855411986 = iter 152 3724698707873 := by
  decide +kernel
/-- Cell 18 at j = 2740: u = 93347 + 2740*524288 = 1436642467, B = 827506061074, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 827506061074 = 1 ∧ iter 173 7447554549665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827506061074 ↔ P 7447554549665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 25947263. -/
theorem cell18_meet : iter 53 827506061074 = iter 53 7447554549665 := by
  decide +kernel
/-- Cell 28 at j = 2740: u = 409824419 + 2740*452984832 = 1241588264099, B = 715154840121106, arrivals 281/243. -/
theorem cell28_arrivals :
    iter 281 715154840121106 = 1 ∧ iter 243 6436393561089953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715154840121106 ↔ P 6436393561089953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 715154840121106 = iter 280 6436393561089953 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2740: [1, 3, 5, 6, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6313618 ≠ iter k 56822561 ∧
    iter k 25258258 ≠ iter k 227324321 ∧
    iter k 101009170 ≠ iter k 909082529 ∧
    iter k 202071826 ≠ iter k 1818646433 ∧
    iter k 3232329490 ≠ iter k 29090965409 ∧
    iter k 12933164818 ≠ iter k 116398483361 ∧
    iter k 206879092498 ≠ iter k 1861911832481 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2740
