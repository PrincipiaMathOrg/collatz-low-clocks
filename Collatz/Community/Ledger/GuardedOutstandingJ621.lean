set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 621.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 621, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 621 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 621.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ621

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










/-- Cell 0 at j = 621: u = 0 + 621*2 = 1242, B = 715474, arrivals 110/83. -/
theorem cell0_arrivals :
    iter 110 715474 = 1 ∧ iter 83 6439265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715474 ↔ P 6439265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 715474 ≠ iter k 6439265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 621: u = 1 + 621*4 = 2485, B = 1431442, arrivals 157/157. -/
theorem cell1_arrivals :
    iter 157 1431442 = 1 ∧ iter 157 12882977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1431442 ↔ P 12882977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 13619. -/
theorem cell1_meet : iter 40 1431442 = iter 40 12882977 := by
  decide +kernel
/-- Cell 2 at j = 621: u = 7 + 621*8 = 4975, B = 2865682, arrivals 82/139. -/
theorem cell2_arrivals :
    iter 82 2865682 = 1 ∧ iter 139 25791137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2865682 ↔ P 25791137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2865682 ≠ iter k 25791137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 621: u = 11 + 621*16 = 9947, B = 5729554, arrivals 102/86. -/
theorem cell3_arrivals :
    iter 102 5729554 = 1 ∧ iter 86 51565985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5729554 ↔ P 51565985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 101, value 2. -/
theorem cell3_meet : iter 101 5729554 = iter 101 51565985 := by
  decide +kernel
/-- Cell 4 at j = 621: u = 19 + 621*32 = 19891, B = 11457298, arrivals 114/141. -/
theorem cell4_arrivals :
    iter 114 11457298 = 1 ∧ iter 141 103115681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11457298 ↔ P 103115681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11457298 ≠ iter k 103115681 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 621: u = 3 + 621*64 = 39747, B = 22894354, arrivals 161/161. -/
theorem cell5_arrivals :
    iter 161 22894354 = 1 ∧ iter 161 206049185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22894354 ↔ P 206049185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 3263444. -/
theorem cell5_meet : iter 25 22894354 = iter 25 206049185 := by
  decide +kernel
/-- Cell 6 at j = 621: u = 99 + 621*128 = 79587, B = 45842194, arrivals 181/162. -/
theorem cell6_arrivals :
    iter 181 45842194 = 1 ∧ iter 162 412579745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45842194 ↔ P 412579745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 45842194 ≠ iter k 412579745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 621: u = 35 + 621*256 = 159011, B = 91590418, arrivals 144/106. -/
theorem cell7_arrivals :
    iter 144 91590418 = 1 ∧ iter 106 824313761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91590418 ↔ P 824313761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 143, value 2. -/
theorem cell7_meet : iter 143 91590418 = iter 143 824313761 := by
  decide +kernel
/-- Cell 8 at j = 621: u = 419 + 621*512 = 318371, B = 183381778, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 183381778 = 1 ∧ iter 118 1650436001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183381778 ↔ P 1650436001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 44, value 12116. -/
theorem cell8_meet : iter 44 183381778 = iter 44 1650436001 := by
  decide +kernel
/-- Cell 9 at j = 621: u = 675 + 621*1024 = 636579, B = 366669586, arrivals 92/165. -/
theorem cell9_arrivals :
    iter 92 366669586 = 1 ∧ iter 165 3300026273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366669586 ↔ P 3300026273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 366669586 ≠ iter k 3300026273 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 621: u = 163 + 621*2048 = 1271971, B = 732655378, arrivals 185/112. -/
theorem cell10_arrivals :
    iter 185 732655378 = 1 ∧ iter 112 6593898401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732655378 ↔ P 6593898401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 732655378 ≠ iter k 6593898401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 621: u = 1187 + 621*4096 = 2544803, B = 1465806610, arrivals 159/83. -/
theorem cell11_arrivals :
    iter 159 1465806610 = 1 ∧ iter 83 13192259489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1465806610 ↔ P 13192259489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 2. -/
theorem cell11_meet : iter 158 1465806610 = iter 158 13192259489 := by
  decide +kernel
/-- Cell 12 at j = 621: u = 7331 + 621*8192 = 5094563, B = 2934468370, arrivals 92/233. -/
theorem cell12_arrivals :
    iter 92 2934468370 = 1 ∧ iter 233 26410215329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2934468370 ↔ P 26410215329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2934468370 ≠ iter k 26410215329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 621: u = 3235 + 621*16384 = 10177699, B = 5862354706, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 5862354706 = 1 ∧ iter 169 52761192353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5862354706 ↔ P 52761192353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 1037. -/
theorem cell13_meet : iter 89 5862354706 = iter 89 52761192353 := by
  decide +kernel
/-- Cell 14 at j = 621: u = 11427 + 621*32768 = 20360355, B = 11727564562, arrivals 170/216. -/
theorem cell14_arrivals :
    iter 170 11727564562 = 1 ∧ iter 216 105548081057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11727564562 ↔ P 105548081057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 215, value 2. -/
theorem cell14_meet : iter 215 11727564562 = iter 215 105548081057 := by
  decide +kernel
/-- Cell 16 at j = 621: u = 27811 + 621*131072 = 81423523, B = 46899949330, arrivals 134/134. -/
theorem cell16_arrivals :
    iter 134 46899949330 = 1 ∧ iter 134 422099543969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46899949330 ↔ P 422099543969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 2754254. -/
theorem cell16_meet : iter 41 46899949330 = iter 41 422099543969 := by
  decide +kernel
/-- Cell 17 at j = 621: u = 224419 + 621*262144 = 163015843, B = 93897125650, arrivals 146/108. -/
theorem cell17_arrivals :
    iter 146 93897125650 = 1 ∧ iter 108 845074130849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93897125650 ↔ P 845074130849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2. -/
theorem cell17_meet : iter 145 93897125650 = iter 145 845074130849 := by
  decide +kernel
/-- Cell 18 at j = 621: u = 93347 + 621*524288 = 325676195, B = 187589488402, arrivals 158/158. -/
theorem cell18_arrivals :
    iter 158 187589488402 = 1 ∧ iter 158 1688305395617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187589488402 ↔ P 1688305395617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 1395839. -/
theorem cell18_meet : iter 63 187589488402 = iter 63 1688305395617 := by
  decide +kernel
/-- Cell 28 at j = 621: u = 409824419 + 621*452984832 = 281713405091, B = 162266921332498, arrivals 263/125. -/
theorem cell28_arrivals :
    iter 263 162266921332498 = 1 ∧ iter 125 1460402291992481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162266921332498 ↔ P 1460402291992481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 262, value 2. -/
theorem cell28_meet : iter 262 162266921332498 = iter 262 1460402291992481 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 621: [0, 2, 4, 6, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 715474 ≠ iter k 6439265 ∧
    iter k 2865682 ≠ iter k 25791137 ∧
    iter k 11457298 ≠ iter k 103115681 ∧
    iter k 45842194 ≠ iter k 412579745 ∧
    iter k 366669586 ≠ iter k 3300026273 ∧
    iter k 732655378 ≠ iter k 6593898401 ∧
    iter k 2934468370 ≠ iter k 26410215329 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ621
