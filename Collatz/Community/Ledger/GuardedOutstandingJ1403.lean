set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1403.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1403, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1403 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1403.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1403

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










/-- Cell 0 at j = 1403: u = 0 + 1403*2 = 2806, B = 1616338, arrivals 108/116. -/
theorem cell0_arrivals :
    iter 108 1616338 = 1 ∧ iter 116 14547041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1616338 ↔ P 14547041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 1616338 = iter 115 14547041 := by
  decide +kernel
/-- Cell 1 at j = 1403: u = 1 + 1403*4 = 5613, B = 3233170, arrivals 109/136. -/
theorem cell1_arrivals :
    iter 109 3233170 = 1 ∧ iter 136 29098529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3233170 ↔ P 29098529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3233170 ≠ iter k 29098529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1403: u = 7 + 1403*8 = 11231, B = 6469138, arrivals 137/83. -/
theorem cell2_arrivals :
    iter 137 6469138 = 1 ∧ iter 83 58222241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6469138 ↔ P 58222241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 6469138 = iter 136 58222241 := by
  decide +kernel
/-- Cell 3 at j = 1403: u = 11 + 1403*16 = 22459, B = 12936466, arrivals 84/119. -/
theorem cell3_arrivals :
    iter 84 12936466 = 1 ∧ iter 119 116428193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12936466 ↔ P 116428193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12936466 ≠ iter k 116428193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1403: u = 19 + 1403*32 = 44915, B = 25871122, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 25871122 = 1 ∧ iter 120 232840097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25871122 ↔ P 232840097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 58, value 55442. -/
theorem cell4_meet : iter 58 25871122 = iter 58 232840097 := by
  decide +kernel
/-- Cell 5 at j = 1403: u = 3 + 1403*64 = 89795, B = 51722002, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 51722002 = 1 ∧ iter 113 465498017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51722002 ↔ P 465498017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 591158. -/
theorem cell5_meet : iter 54 51722002 = iter 54 465498017 := by
  decide +kernel
/-- Cell 6 at j = 1403: u = 99 + 1403*128 = 179683, B = 103497490, arrivals 141/160. -/
theorem cell6_arrivals :
    iter 141 103497490 = 1 ∧ iter 160 931477409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103497490 ↔ P 931477409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 103497490 ≠ iter k 931477409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1403: u = 35 + 1403*256 = 359203, B = 206901010, arrivals 226/226. -/
theorem cell7_arrivals :
    iter 226 206901010 = 1 ∧ iter 226 1862109089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206901010 ↔ P 1862109089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 157292867. -/
theorem cell7_meet : iter 21 206901010 = iter 21 1862109089 := by
  decide +kernel
/-- Cell 8 at j = 1403: u = 419 + 1403*512 = 718755, B = 414002962, arrivals 143/89. -/
theorem cell8_arrivals :
    iter 143 414002962 = 1 ∧ iter 89 3726026657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414002962 ↔ P 3726026657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 414002962 = iter 142 3726026657 := by
  decide +kernel
/-- Cell 9 at j = 1403: u = 675 + 1403*1024 = 1437347, B = 827911954, arrivals 155/163. -/
theorem cell9_arrivals :
    iter 155 827911954 = 1 ∧ iter 163 7451207585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827911954 ↔ P 7451207585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 827911954 = iter 162 7451207585 := by
  decide +kernel
/-- Cell 10 at j = 1403: u = 163 + 1403*2048 = 2873507, B = 1655140114, arrivals 91/91. -/
theorem cell10_arrivals :
    iter 91 1655140114 = 1 ∧ iter 91 14896261025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1655140114 ↔ P 14896261025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 78, value 92. -/
theorem cell10_meet : iter 78 1655140114 = iter 78 14896261025 := by
  decide +kernel
/-- Cell 11 at j = 1403: u = 1187 + 1403*4096 = 5747875, B = 3310776082, arrivals 141/119. -/
theorem cell11_arrivals :
    iter 141 3310776082 = 1 ∧ iter 119 29796984737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3310776082 ↔ P 29796984737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 3310776082 = iter 140 29796984737 := by
  decide +kernel
/-- Cell 12 at j = 1403: u = 7331 + 1403*8192 = 11500707, B = 6624407314, arrivals 93/212. -/
theorem cell12_arrivals :
    iter 93 6624407314 = 1 ∧ iter 212 59619665825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6624407314 ↔ P 59619665825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6624407314 ≠ iter k 59619665825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1403: u = 3235 + 1403*16384 = 22989987, B = 13242232594, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 13242232594 = 1 ∧ iter 143 119180093345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13242232594 ↔ P 119180093345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 131, value 452. -/
theorem cell13_meet : iter 131 13242232594 = iter 131 119180093345 := by
  decide +kernel
/-- Cell 14 at j = 1403: u = 11427 + 1403*32768 = 45984931, B = 26487320338, arrivals 206/176. -/
theorem cell14_arrivals :
    iter 206 26487320338 = 1 ∧ iter 176 238385883041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26487320338 ↔ P 238385883041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 26487320338 = iter 205 238385883041 := by
  decide +kernel
/-- Cell 16 at j = 1403: u = 27811 + 1403*131072 = 183921827, B = 105938972434, arrivals 97/97. -/
theorem cell16_arrivals :
    iter 97 105938972434 = 1 ∧ iter 97 953450751905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105938972434 ↔ P 953450751905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 209735012. -/
theorem cell16_meet : iter 28 105938972434 = iter 28 953450751905 := by
  decide +kernel
/-- Cell 17 at j = 1403: u = 224419 + 1403*262144 = 368012451, B = 211975171858, arrivals 247/236. -/
theorem cell17_arrivals :
    iter 247 211975171858 = 1 ∧ iter 236 1907776546721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211975171858 ↔ P 1907776546721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 211975171858 ≠ iter k 1907776546721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1403: u = 93347 + 1403*524288 = 735669411, B = 423745580818, arrivals 172/180. -/
theorem cell18_arrivals :
    iter 172 423745580818 = 1 ∧ iter 180 3813710227361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423745580818 ↔ P 3813710227361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 179, value 2. -/
theorem cell18_meet : iter 179 423745580818 = iter 179 3813710227361 := by
  decide +kernel
/-- Cell 28 at j = 1403: u = 409824419 + 1403*452984832 = 635947543715, B = 366305785179922, arrivals 185/185. -/
theorem cell28_arrivals :
    iter 185 366305785179922 = 1 ∧ iter 185 3296752066619297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366305785179922 ↔ P 3296752066619297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 12265434893. -/
theorem cell28_meet : iter 64 366305785179922 = iter 64 3296752066619297 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1403: [1, 3, 6, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3233170 ≠ iter k 29098529 ∧
    iter k 12936466 ≠ iter k 116428193 ∧
    iter k 103497490 ≠ iter k 931477409 ∧
    iter k 6624407314 ≠ iter k 59619665825 ∧
    iter k 211975171858 ≠ iter k 1907776546721 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1403
