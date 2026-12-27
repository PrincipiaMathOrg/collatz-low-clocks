set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3280.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3280, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3280 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3280.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3280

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










/-- Cell 0 at j = 3280: u = 0 + 3280*2 = 6560, B = 3778642, arrivals 133/160. -/
theorem cell0_arrivals :
    iter 133 3778642 = 1 ∧ iter 160 34007777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3778642 ↔ P 34007777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3778642 ≠ iter k 34007777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3280: u = 1 + 3280*4 = 13121, B = 7557778, arrivals 134/96. -/
theorem cell1_arrivals :
    iter 134 7557778 = 1 ∧ iter 96 68020001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7557778 ↔ P 68020001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7557778 = iter 133 68020001 := by
  decide +kernel
/-- Cell 2 at j = 3280: u = 7 + 3280*8 = 26247, B = 15118354, arrivals 162/135. -/
theorem cell2_arrivals :
    iter 162 15118354 = 1 ∧ iter 135 136065185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15118354 ↔ P 136065185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15118354 ≠ iter k 136065185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3280: u = 11 + 3280*16 = 52491, B = 30234898, arrivals 79/174. -/
theorem cell3_arrivals :
    iter 79 30234898 = 1 ∧ iter 174 272114081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30234898 ↔ P 272114081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30234898 ≠ iter k 272114081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3280: u = 19 + 3280*32 = 104979, B = 60467986, arrivals 107/313. -/
theorem cell4_arrivals :
    iter 107 60467986 = 1 ∧ iter 313 544211873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60467986 ↔ P 544211873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 312, value 2. -/
theorem cell4_meet : iter 312 60467986 = iter 312 544211873 := by
  decide +kernel
/-- Cell 5 at j = 3280: u = 3 + 3280*64 = 209923, B = 120915730, arrivals 92/108. -/
theorem cell5_arrivals :
    iter 92 120915730 = 1 ∧ iter 108 1088241569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120915730 ↔ P 1088241569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 120915730 = iter 107 1088241569 := by
  decide +kernel
/-- Cell 6 at j = 3280: u = 99 + 3280*128 = 419939, B = 241884946, arrivals 147/82. -/
theorem cell6_arrivals :
    iter 147 241884946 = 1 ∧ iter 82 2176964513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241884946 ↔ P 2176964513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 241884946 ≠ iter k 2176964513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3280: u = 35 + 3280*256 = 839715, B = 483675922, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 483675922 = 1 ∧ iter 140 4353083297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483675922 ↔ P 4353083297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48422207. -/
theorem cell7_meet : iter 16 483675922 = iter 16 4353083297 := by
  decide +kernel
/-- Cell 8 at j = 3280: u = 419 + 3280*512 = 1679779, B = 967552786, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 967552786 = 1 ∧ iter 149 8707975073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967552786 ↔ P 8707975073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 72648398. -/
theorem cell8_meet : iter 18 967552786 = iter 18 8707975073 := by
  decide +kernel
/-- Cell 9 at j = 3280: u = 675 + 3280*1024 = 3359395, B = 1935011602, arrivals 85/169. -/
theorem cell9_arrivals :
    iter 85 1935011602 = 1 ∧ iter 169 17415104417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1935011602 ↔ P 17415104417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 1935011602 = iter 168 17415104417 := by
  decide +kernel
/-- Cell 10 at j = 3280: u = 163 + 3280*2048 = 6717603, B = 3869339410, arrivals 151/143. -/
theorem cell10_arrivals :
    iter 151 3869339410 = 1 ∧ iter 143 34824054689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3869339410 ↔ P 34824054689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3869339410 = iter 150 34824054689 := by
  decide +kernel
/-- Cell 11 at j = 3280: u = 1187 + 3280*4096 = 13436067, B = 7739174674, arrivals 87/201. -/
theorem cell11_arrivals :
    iter 87 7739174674 = 1 ∧ iter 201 69652572065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7739174674 ↔ P 69652572065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 7739174674 = iter 200 69652572065 := by
  decide +kernel
/-- Cell 12 at j = 3280: u = 7331 + 3280*8192 = 26877091, B = 15481204498, arrivals 172/153. -/
theorem cell12_arrivals :
    iter 172 15481204498 = 1 ∧ iter 153 139330840481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15481204498 ↔ P 139330840481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15481204498 ≠ iter k 139330840481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3280: u = 3235 + 3280*16384 = 53742755, B = 30955826962, arrivals 173/303. -/
theorem cell13_arrivals :
    iter 173 30955826962 = 1 ∧ iter 303 278602442657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30955826962 ↔ P 278602442657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 302, value 2. -/
theorem cell13_meet : iter 302 30955826962 = iter 302 278602442657 := by
  decide +kernel
/-- Cell 14 at j = 3280: u = 11427 + 3280*32768 = 107490467, B = 61914509074, arrivals 120/169. -/
theorem cell14_arrivals :
    iter 120 61914509074 = 1 ∧ iter 169 557230581665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61914509074 ↔ P 557230581665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61914509074 ≠ iter k 557230581665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3280: u = 27811 + 3280*131072 = 429943971, B = 247647727378, arrivals 157/119. -/
theorem cell16_arrivals :
    iter 157 247647727378 = 1 ∧ iter 119 2228829546401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247647727378 ↔ P 2228829546401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 156, value 2. -/
theorem cell16_meet : iter 156 247647727378 = iter 156 2228829546401 := by
  decide +kernel
/-- Cell 17 at j = 3280: u = 224419 + 3280*262144 = 860056739, B = 495392681746, arrivals 172/188. -/
theorem cell17_arrivals :
    iter 172 495392681746 = 1 ∧ iter 188 4458534135713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495392681746 ↔ P 4458534135713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 495392681746 = iter 187 4458534135713 := by
  decide +kernel
/-- Cell 18 at j = 3280: u = 93347 + 3280*524288 = 1719757987, B = 990580600594, arrivals 124/151. -/
theorem cell18_arrivals :
    iter 124 990580600594 = 1 ∧ iter 151 8915225405345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990580600594 ↔ P 8915225405345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 990580600594 ≠ iter k 8915225405345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3280: u = 409824419 + 3280*452984832 = 1486200073379, B = 856051242266386, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 856051242266386 = 1 ∧ iter 267 7704461180397473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856051242266386 ↔ P 7704461180397473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 164, value 48701. -/
theorem cell28_meet : iter 164 856051242266386 = iter 164 7704461180397473 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3280: [0, 2, 3, 6, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3778642 ≠ iter k 34007777 ∧
    iter k 15118354 ≠ iter k 136065185 ∧
    iter k 30234898 ≠ iter k 272114081 ∧
    iter k 241884946 ≠ iter k 2176964513 ∧
    iter k 15481204498 ≠ iter k 139330840481 ∧
    iter k 61914509074 ≠ iter k 557230581665 ∧
    iter k 990580600594 ≠ iter k 8915225405345 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3280
