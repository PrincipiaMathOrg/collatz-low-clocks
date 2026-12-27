set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2797.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2797, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2797 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2797.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2797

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










/-- Cell 0 at j = 2797: u = 0 + 2797*2 = 5594, B = 3222226, arrivals 79/163. -/
theorem cell0_arrivals :
    iter 79 3222226 = 1 ∧ iter 163 29000033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3222226 ↔ P 29000033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3222226 = iter 162 29000033 := by
  decide +kernel
/-- Cell 1 at j = 2797: u = 1 + 2797*4 = 11189, B = 6444946, arrivals 137/156. -/
theorem cell1_arrivals :
    iter 137 6444946 = 1 ∧ iter 156 58004513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6444946 ↔ P 58004513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6444946 ≠ iter k 58004513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2797: u = 7 + 2797*8 = 22383, B = 12892690, arrivals 157/138. -/
theorem cell2_arrivals :
    iter 157 12892690 = 1 ∧ iter 138 116034209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12892690 ↔ P 116034209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12892690 ≠ iter k 116034209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2797: u = 11 + 2797*16 = 44763, B = 25783570, arrivals 139/85. -/
theorem cell3_arrivals :
    iter 139 25783570 = 1 ∧ iter 85 232052129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25783570 ↔ P 232052129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 25783570 = iter 138 232052129 := by
  decide +kernel
/-- Cell 4 at j = 2797: u = 19 + 2797*32 = 89523, B = 51565330, arrivals 83/86. -/
theorem cell4_arrivals :
    iter 83 51565330 = 1 ∧ iter 86 464087969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51565330 ↔ P 464087969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51565330 ≠ iter k 464087969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2797: u = 3 + 2797*64 = 179011, B = 103110418, arrivals 168/141. -/
theorem cell5_arrivals :
    iter 168 103110418 = 1 ∧ iter 141 927993761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103110418 ↔ P 927993761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103110418 ≠ iter k 927993761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2797: u = 99 + 2797*128 = 358115, B = 206274322, arrivals 207/207. -/
theorem cell6_arrivals :
    iter 207 206274322 = 1 ∧ iter 207 1856468897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206274322 ↔ P 1856468897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 1744373. -/
theorem cell6_meet : iter 37 206274322 = iter 37 1856468897 := by
  decide +kernel
/-- Cell 7 at j = 2797: u = 35 + 2797*256 = 716067, B = 412454674, arrivals 219/219. -/
theorem cell7_arrivals :
    iter 219 412454674 = 1 ∧ iter 219 3712092065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412454674 ↔ P 3712092065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 44, value 735743. -/
theorem cell7_meet : iter 44 412454674 = iter 44 3712092065 := by
  decide +kernel
/-- Cell 8 at j = 2797: u = 419 + 2797*512 = 1432483, B = 825110290, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 825110290 = 1 ∧ iter 106 7425992609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825110290 ↔ P 7425992609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 82, value 692. -/
theorem cell8_meet : iter 82 825110290 = iter 82 7425992609 := by
  decide +kernel
/-- Cell 9 at j = 2797: u = 675 + 2797*1024 = 2864803, B = 1650126610, arrivals 107/145. -/
theorem cell9_arrivals :
    iter 107 1650126610 = 1 ∧ iter 145 14851139489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1650126610 ↔ P 14851139489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 1650126610 = iter 144 14851139489 := by
  decide +kernel
/-- Cell 10 at j = 2797: u = 163 + 2797*2048 = 5728419, B = 3299569426, arrivals 146/287. -/
theorem cell10_arrivals :
    iter 146 3299569426 = 1 ∧ iter 287 29696124833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3299569426 ↔ P 29696124833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3299569426 ≠ iter k 29696124833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2797: u = 1187 + 2797*4096 = 11457699, B = 6599634706, arrivals 147/174. -/
theorem cell11_arrivals :
    iter 147 6599634706 = 1 ∧ iter 174 59396712353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6599634706 ↔ P 59396712353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6599634706 ≠ iter k 59396712353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2797: u = 7331 + 2797*8192 = 22920355, B = 13202124562, arrivals 113/113. -/
theorem cell12_arrivals :
    iter 113 13202124562 = 1 ∧ iter 113 118819121057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13202124562 ↔ P 118819121057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 78, value 531074. -/
theorem cell12_meet : iter 78 13202124562 = iter 78 118819121057 := by
  decide +kernel
/-- Cell 13 at j = 2797: u = 3235 + 2797*16384 = 45829283, B = 26397667090, arrivals 149/149. -/
theorem cell13_arrivals :
    iter 149 26397667090 = 1 ∧ iter 149 237579003809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26397667090 ↔ P 237579003809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 131, value 101. -/
theorem cell13_meet : iter 131 26397667090 = iter 131 237579003809 := by
  decide +kernel
/-- Cell 14 at j = 2797: u = 11427 + 2797*32768 = 91663523, B = 52798189330, arrivals 177/291. -/
theorem cell14_arrivals :
    iter 177 52798189330 = 1 ∧ iter 291 475183703969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52798189330 ↔ P 475183703969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 290, value 2. -/
theorem cell14_meet : iter 290 52798189330 = iter 290 475183703969 := by
  decide +kernel
/-- Cell 16 at j = 2797: u = 27811 + 2797*131072 = 366636195, B = 211182448402, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 211182448402 = 1 ∧ iter 152 1900642035617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211182448402 ↔ P 1900642035617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 68978. -/
theorem cell16_meet : iter 58 211182448402 = iter 58 1900642035617 := by
  decide +kernel
/-- Cell 17 at j = 2797: u = 224419 + 2797*262144 = 733441187, B = 422462123794, arrivals 99/115. -/
theorem cell17_arrivals :
    iter 99 422462123794 = 1 ∧ iter 115 3802159114145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422462123794 ↔ P 3802159114145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 114, value 2. -/
theorem cell17_meet : iter 114 422462123794 = iter 114 3802159114145 := by
  decide +kernel
/-- Cell 18 at j = 2797: u = 93347 + 2797*524288 = 1466526883, B = 844719484690, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 844719484690 = 1 ∧ iter 181 7602475362209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844719484690 ↔ P 7602475362209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 6621752. -/
theorem cell18_meet : iter 55 844719484690 = iter 55 7602475362209 := by
  decide +kernel
/-- Cell 28 at j = 2797: u = 409824419 + 2797*452984832 = 1267408399523, B = 730027238125330, arrivals 159/216. -/
theorem cell28_arrivals :
    iter 159 730027238125330 = 1 ∧ iter 216 6570245143127969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730027238125330 ↔ P 6570245143127969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 730027238125330 ≠ iter k 6570245143127969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2797: [1, 2, 4, 5, 10, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6444946 ≠ iter k 58004513 ∧
    iter k 12892690 ≠ iter k 116034209 ∧
    iter k 51565330 ≠ iter k 464087969 ∧
    iter k 103110418 ≠ iter k 927993761 ∧
    iter k 3299569426 ≠ iter k 29696124833 ∧
    iter k 6599634706 ≠ iter k 59396712353 ∧
    iter k 730027238125330 ≠ iter k 6570245143127969 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2797
