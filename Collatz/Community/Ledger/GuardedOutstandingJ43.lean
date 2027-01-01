set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 43.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 43, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 43 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 43.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ43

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










/-- Cell 0 at j = 43: u = 0 + 43*2 = 86, B = 49618, arrivals 92/49. -/
theorem cell0_arrivals :
    iter 92 49618 = 1 ∧ iter 49 446561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49618 ↔ P 446561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 49618 ≠ iter k 446561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 43: u = 1 + 43*4 = 173, B = 99730, arrivals 77/104. -/
theorem cell1_arrivals :
    iter 77 99730 = 1 ∧ iter 104 897569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99730 ↔ P 897569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 99730 ≠ iter k 897569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 43: u = 7 + 43*8 = 351, B = 202258, arrivals 132/132. -/
theorem cell2_arrivals :
    iter 132 202258 = 1 ∧ iter 132 1820321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202258 ↔ P 1820321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 16220. -/
theorem cell2_meet : iter 29 202258 = iter 29 1820321 := by
  decide +kernel
/-- Cell 3 at j = 43: u = 11 + 43*16 = 699, B = 402706, arrivals 152/79. -/
theorem cell3_arrivals :
    iter 152 402706 = 1 ∧ iter 79 3624353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402706 ↔ P 3624353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 402706 ≠ iter k 3624353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 43: u = 19 + 43*32 = 1395, B = 803602, arrivals 80/80. -/
theorem cell4_arrivals :
    iter 80 803602 = 1 ∧ iter 80 7232417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803602 ↔ P 7232417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 13592. -/
theorem cell4_meet : iter 36 803602 = iter 36 7232417 := by
  decide +kernel
/-- Cell 5 at j = 43: u = 3 + 43*64 = 2755, B = 1586962, arrivals 70/173. -/
theorem cell5_arrivals :
    iter 70 1586962 = 1 ∧ iter 173 14282657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1586962 ↔ P 14282657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1586962 ≠ iter k 14282657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 43: u = 99 + 43*128 = 5603, B = 3227410, arrivals 55/55. -/
theorem cell6_arrivals :
    iter 55 3227410 = 1 ∧ iter 55 29046689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3227410 ↔ P 29046689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 43130. -/
theorem cell6_meet : iter 30 3227410 = iter 30 29046689 := by
  decide +kernel
/-- Cell 7 at j = 43: u = 35 + 43*256 = 11043, B = 6360850, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 6360850 = 1 ∧ iter 72 57247649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6360850 ↔ P 57247649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 3223820. -/
theorem cell7_meet : iter 20 6360850 = iter 20 57247649 := by
  decide +kernel
/-- Cell 8 at j = 43: u = 419 + 43*512 = 22435, B = 12922642, arrivals 119/157. -/
theorem cell8_arrivals :
    iter 119 12922642 = 1 ∧ iter 157 116303777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12922642 ↔ P 116303777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 12922642 = iter 156 116303777 := by
  decide +kernel
/-- Cell 9 at j = 43: u = 675 + 43*1024 = 44707, B = 25751314, arrivals 139/85. -/
theorem cell9_arrivals :
    iter 139 25751314 = 1 ∧ iter 85 231761825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25751314 ↔ P 231761825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 25751314 = iter 138 231761825 := by
  decide +kernel
/-- Cell 10 at j = 43: u = 163 + 43*2048 = 88227, B = 50818834, arrivals 132/178. -/
theorem cell10_arrivals :
    iter 132 50818834 = 1 ∧ iter 178 457369505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50818834 ↔ P 457369505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 50818834 = iter 177 457369505 := by
  decide +kernel
/-- Cell 11 at j = 43: u = 1187 + 43*4096 = 177315, B = 102133522, arrivals 179/106. -/
theorem cell11_arrivals :
    iter 179 102133522 = 1 ∧ iter 106 919201697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102133522 ↔ P 919201697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 102133522 ≠ iter k 919201697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 43: u = 7331 + 43*8192 = 359587, B = 207122194, arrivals 137/161. -/
theorem cell12_arrivals :
    iter 137 207122194 = 1 ∧ iter 161 1864099745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207122194 ↔ P 1864099745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 207122194 = iter 160 1864099745 := by
  decide +kernel
/-- Cell 13 at j = 43: u = 3235 + 43*16384 = 707747, B = 407662354, arrivals 81/108. -/
theorem cell13_arrivals :
    iter 81 407662354 = 1 ∧ iter 108 3668961185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407662354 ↔ P 3668961185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 407662354 ≠ iter k 3668961185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 43: u = 11427 + 43*32768 = 1420451, B = 818179858, arrivals 155/74. -/
theorem cell14_arrivals :
    iter 155 818179858 = 1 ∧ iter 74 7363618721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818179858 ↔ P 7363618721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 818179858 ≠ iter k 7363618721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 43: u = 27811 + 43*131072 = 5663907, B = 3262410514, arrivals 108/184. -/
theorem cell16_arrivals :
    iter 108 3262410514 = 1 ∧ iter 184 29361694625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3262410514 ↔ P 29361694625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 3262410514 = iter 183 29361694625 := by
  decide +kernel
/-- Cell 17 at j = 43: u = 224419 + 43*262144 = 11496611, B = 6622048018, arrivals 166/174. -/
theorem cell17_arrivals :
    iter 166 6622048018 = 1 ∧ iter 174 59598432161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6622048018 ↔ P 59598432161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 6622048018 = iter 173 59598432161 := by
  decide +kernel
/-- Cell 18 at j = 43: u = 93347 + 43*524288 = 22637731, B = 13039333138, arrivals 159/148. -/
theorem cell18_arrivals :
    iter 159 13039333138 = 1 ∧ iter 148 117353998241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13039333138 ↔ P 117353998241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 13039333138 ≠ iter k 117353998241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 43: u = 409824419 + 43*452984832 = 19888172195, B = 11455587184402, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 11455587184402 = 1 ∧ iter 164 103100284659617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11455587184402 ↔ P 103100284659617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 4036454984. -/
theorem cell28_meet : iter 40 11455587184402 = iter 40 103100284659617 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 43: [0, 1, 3, 5, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 49618 ≠ iter k 446561 ∧
    iter k 99730 ≠ iter k 897569 ∧
    iter k 402706 ≠ iter k 3624353 ∧
    iter k 1586962 ≠ iter k 14282657 ∧
    iter k 102133522 ≠ iter k 919201697 ∧
    iter k 407662354 ≠ iter k 3668961185 ∧
    iter k 818179858 ≠ iter k 7363618721 ∧
    iter k 13039333138 ≠ iter k 117353998241 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ43
