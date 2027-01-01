set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 836.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 836, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 836 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 836.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ836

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










/-- Cell 0 at j = 836: u = 0 + 836*2 = 1672, B = 963154, arrivals 139/120. -/
theorem cell0_arrivals :
    iter 139 963154 = 1 ∧ iter 120 8668385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963154 ↔ P 8668385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 963154 ≠ iter k 8668385 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 836: u = 1 + 836*4 = 3345, B = 1926802, arrivals 140/102. -/
theorem cell1_arrivals :
    iter 140 1926802 = 1 ∧ iter 102 17341217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1926802 ↔ P 17341217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 1926802 = iter 139 17341217 := by
  decide +kernel
/-- Cell 2 at j = 836: u = 7 + 836*8 = 6695, B = 3856402, arrivals 57/179. -/
theorem cell2_arrivals :
    iter 57 3856402 = 1 ∧ iter 179 34707617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3856402 ↔ P 34707617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 3856402 = iter 178 34707617 := by
  decide +kernel
/-- Cell 3 at j = 836: u = 11 + 836*16 = 13387, B = 7710994, arrivals 104/142. -/
theorem cell3_arrivals :
    iter 104 7710994 = 1 ∧ iter 142 69398945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7710994 ↔ P 69398945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 7710994 = iter 141 69398945 := by
  decide +kernel
/-- Cell 4 at j = 836: u = 19 + 836*32 = 26771, B = 15420178, arrivals 116/143. -/
theorem cell4_arrivals :
    iter 116 15420178 = 1 ∧ iter 143 138781601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15420178 ↔ P 138781601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15420178 ≠ iter k 138781601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 836: u = 3 + 836*64 = 53507, B = 30820114, arrivals 125/109. -/
theorem cell5_arrivals :
    iter 125 30820114 = 1 ∧ iter 109 277381025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30820114 ↔ P 277381025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 30820114 = iter 124 277381025 := by
  decide +kernel
/-- Cell 6 at j = 836: u = 99 + 836*128 = 107107, B = 61693714, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 61693714 = 1 ∧ iter 145 555243425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61693714 ↔ P 555243425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 4397024. -/
theorem cell6_meet : iter 26 61693714 = iter 26 555243425 := by
  decide +kernel
/-- Cell 7 at j = 836: u = 35 + 836*256 = 214051, B = 123293458, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 123293458 = 1 ∧ iter 138 1109641121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123293458 ↔ P 1109641121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12343268. -/
theorem cell7_meet : iter 16 123293458 = iter 16 1109641121 := by
  decide +kernel
/-- Cell 8 at j = 836: u = 419 + 836*512 = 428451, B = 246787858, arrivals 174/120. -/
theorem cell8_arrivals :
    iter 174 246787858 = 1 ∧ iter 120 2221090721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246787858 ↔ P 2221090721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 246787858 = iter 173 2221090721 := by
  decide +kernel
/-- Cell 9 at j = 836: u = 675 + 836*1024 = 856739, B = 493481746, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 493481746 = 1 ∧ iter 129 4441335713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493481746 ↔ P 4441335713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 3961244. -/
theorem cell9_meet : iter 45 493481746 = iter 45 4441335713 := by
  decide +kernel
/-- Cell 10 at j = 836: u = 163 + 836*2048 = 1712291, B = 986279698, arrivals 141/130. -/
theorem cell10_arrivals :
    iter 141 986279698 = 1 ∧ iter 130 8876517281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986279698 ↔ P 8876517281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 986279698 ≠ iter k 8876517281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 836: u = 1187 + 836*4096 = 3425443, B = 1973055250, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 1973055250 = 1 ∧ iter 158 17757497249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1973055250 ↔ P 17757497249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 46874396. -/
theorem cell11_meet : iter 26 1973055250 = iter 26 17757497249 := by
  decide +kernel
/-- Cell 12 at j = 836: u = 7331 + 836*8192 = 6855843, B = 3948965650, arrivals 62/124. -/
theorem cell12_arrivals :
    iter 62 3948965650 = 1 ∧ iter 124 35540690849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3948965650 ↔ P 35540690849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 123, value 2. -/
theorem cell12_meet : iter 123 3948965650 = iter 123 35540690849 := by
  decide +kernel
/-- Cell 13 at j = 836: u = 3235 + 836*16384 = 13700259, B = 7891349266, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 7891349266 = 1 ∧ iter 160 71022143393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7891349266 ↔ P 71022143393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 75, value 282170. -/
theorem cell13_meet : iter 75 7891349266 = iter 75 71022143393 := by
  decide +kernel
/-- Cell 14 at j = 836: u = 11427 + 836*32768 = 27405475, B = 15785553682, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 15785553682 = 1 ∧ iter 134 142069983137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15785553682 ↔ P 142069983137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 1783910. -/
theorem cell14_meet : iter 67 15785553682 = iter 67 142069983137 := by
  decide +kernel
/-- Cell 16 at j = 836: u = 27811 + 836*131072 = 109604003, B = 63131905810, arrivals 258/155. -/
theorem cell16_arrivals :
    iter 258 63131905810 = 1 ∧ iter 155 568187152289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63131905810 ↔ P 568187152289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 63131905810 ≠ iter k 568187152289 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 836: u = 224419 + 836*262144 = 219376803, B = 126361038610, arrivals 156/183. -/
theorem cell17_arrivals :
    iter 156 126361038610 = 1 ∧ iter 183 1137249347489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126361038610 ↔ P 1137249347489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 126361038610 ≠ iter k 1137249347489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 836: u = 93347 + 836*524288 = 438398115, B = 252517314322, arrivals 168/168. -/
theorem cell18_arrivals :
    iter 168 252517314322 = 1 ∧ iter 168 2272655828897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252517314322 ↔ P 2272655828897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 58, value 20042255. -/
theorem cell18_meet : iter 58 252517314322 = iter 58 2272655828897 := by
  decide +kernel
/-- Cell 28 at j = 836: u = 409824419 + 836*452984832 = 379105143971, B = 218364562927378, arrivals 395/227. -/
theorem cell28_arrivals :
    iter 395 218364562927378 = 1 ∧ iter 227 1965281066346401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218364562927378 ↔ P 1965281066346401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 394, value 2. -/
theorem cell28_meet : iter 394 218364562927378 = iter 394 1965281066346401 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 836: [0, 4, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 963154 ≠ iter k 8668385 ∧
    iter k 15420178 ≠ iter k 138781601 ∧
    iter k 986279698 ≠ iter k 8876517281 ∧
    iter k 63131905810 ≠ iter k 568187152289 ∧
    iter k 126361038610 ≠ iter k 1137249347489 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ836
