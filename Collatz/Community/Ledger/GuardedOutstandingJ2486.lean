set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2486.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2486, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2486 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2486.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2486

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










/-- Cell 0 at j = 2486: u = 0 + 2486*2 = 4972, B = 2863954, arrivals 158/177. -/
theorem cell0_arrivals :
    iter 158 2863954 = 1 ∧ iter 177 25775585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2863954 ↔ P 25775585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2863954 ≠ iter k 25775585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2486: u = 1 + 2486*4 = 9945, B = 5728402, arrivals 83/140. -/
theorem cell1_arrivals :
    iter 83 5728402 = 1 ∧ iter 140 51555617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5728402 ↔ P 51555617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5728402 ≠ iter k 51555617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2486: u = 7 + 2486*8 = 19895, B = 11459602, arrivals 141/152. -/
theorem cell2_arrivals :
    iter 141 11459602 = 1 ∧ iter 152 103136417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11459602 ↔ P 103136417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11459602 ≠ iter k 103136417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2486: u = 11 + 2486*16 = 39787, B = 22917394, arrivals 107/142. -/
theorem cell3_arrivals :
    iter 107 22917394 = 1 ∧ iter 142 206256545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22917394 ↔ P 206256545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22917394 ≠ iter k 206256545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2486: u = 19 + 2486*32 = 79571, B = 45832978, arrivals 89/105. -/
theorem cell4_arrivals :
    iter 89 45832978 = 1 ∧ iter 105 412496801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45832978 ↔ P 412496801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 104, value 2. -/
theorem cell4_meet : iter 104 45832978 = iter 104 412496801 := by
  decide +kernel
/-- Cell 5 at j = 2486: u = 3 + 2486*64 = 159107, B = 91645714, arrivals 182/109. -/
theorem cell5_arrivals :
    iter 182 91645714 = 1 ∧ iter 109 824811425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91645714 ↔ P 824811425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 91645714 ≠ iter k 824811425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2486: u = 99 + 2486*128 = 318307, B = 183344914, arrivals 91/107. -/
theorem cell6_arrivals :
    iter 91 183344914 = 1 ∧ iter 107 1650104225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183344914 ↔ P 1650104225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 2. -/
theorem cell6_meet : iter 106 183344914 = iter 106 1650104225 := by
  decide +kernel
/-- Cell 7 at j = 2486: u = 35 + 2486*256 = 636451, B = 366595858, arrivals 314/203. -/
theorem cell7_arrivals :
    iter 314 366595858 = 1 ∧ iter 203 3299362721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366595858 ↔ P 3299362721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 366595858 ≠ iter k 3299362721 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2486: u = 419 + 2486*512 = 1273251, B = 733392658, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 733392658 = 1 ∧ iter 93 6600533921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733392658 ↔ P 6600533921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 29401994. -/
theorem cell8_meet : iter 30 733392658 = iter 30 6600533921 := by
  decide +kernel
/-- Cell 9 at j = 2486: u = 675 + 2486*1024 = 2546339, B = 1466691346, arrivals 94/113. -/
theorem cell9_arrivals :
    iter 94 1466691346 = 1 ∧ iter 113 13200222113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1466691346 ↔ P 13200222113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1466691346 ≠ iter k 13200222113 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2486: u = 163 + 2486*2048 = 5091491, B = 2932698898, arrivals 103/149. -/
theorem cell10_arrivals :
    iter 103 2932698898 = 1 ∧ iter 149 26394290081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2932698898 ↔ P 26394290081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 2932698898 = iter 148 26394290081 := by
  decide +kernel
/-- Cell 11 at j = 2486: u = 1187 + 2486*4096 = 10183843, B = 5865893650, arrivals 80/150. -/
theorem cell11_arrivals :
    iter 80 5865893650 = 1 ∧ iter 150 52793042849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5865893650 ↔ P 52793042849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 5865893650 = iter 149 52793042849 := by
  decide +kernel
/-- Cell 12 at j = 2486: u = 7331 + 2486*8192 = 20372643, B = 11734642450, arrivals 113/162. -/
theorem cell12_arrivals :
    iter 113 11734642450 = 1 ∧ iter 162 105611782049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11734642450 ↔ P 105611782049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11734642450 ≠ iter k 105611782049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2486: u = 3235 + 2486*16384 = 40733859, B = 23462702866, arrivals 190/293. -/
theorem cell13_arrivals :
    iter 190 23462702866 = 1 ∧ iter 293 211164325793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23462702866 ↔ P 211164325793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23462702866 ≠ iter k 211164325793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2486: u = 11427 + 2486*32768 = 81472675, B = 46928260882, arrivals 229/153. -/
theorem cell14_arrivals :
    iter 229 46928260882 = 1 ∧ iter 153 422354347937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46928260882 ↔ P 422354347937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 46928260882 = iter 228 422354347937 := by
  decide +kernel
/-- Cell 16 at j = 2486: u = 27811 + 2486*131072 = 325872803, B = 187702734610, arrivals 85/155. -/
theorem cell16_arrivals :
    iter 85 187702734610 = 1 ∧ iter 155 1689324611489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187702734610 ↔ P 1689324611489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 187702734610 = iter 154 1689324611489 := by
  decide +kernel
/-- Cell 17 at j = 2486: u = 224419 + 2486*262144 = 651914403, B = 375502696210, arrivals 156/156. -/
theorem cell17_arrivals :
    iter 156 375502696210 = 1 ∧ iter 156 3379524265889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375502696210 ↔ P 3379524265889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 101. -/
theorem cell17_meet : iter 138 375502696210 = iter 138 3379524265889 := by
  decide +kernel
/-- Cell 18 at j = 2486: u = 93347 + 2486*524288 = 1303473315, B = 750800629522, arrivals 214/214. -/
theorem cell18_arrivals :
    iter 214 750800629522 = 1 ∧ iter 214 6757205665697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750800629522 ↔ P 6757205665697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 188336702. -/
theorem cell18_meet : iter 50 750800629522 = iter 50 6757205665697 := by
  decide +kernel
/-- Cell 28 at j = 2486: u = 409824419 + 2486*452984832 = 1126530116771, B = 648881347260178, arrivals 162/303. -/
theorem cell28_arrivals :
    iter 162 648881347260178 = 1 ∧ iter 303 5839932125341601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648881347260178 ↔ P 5839932125341601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 648881347260178 ≠ iter k 5839932125341601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2486: [0, 1, 2, 3, 5, 7, 9, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2863954 ≠ iter k 25775585 ∧
    iter k 5728402 ≠ iter k 51555617 ∧
    iter k 11459602 ≠ iter k 103136417 ∧
    iter k 22917394 ≠ iter k 206256545 ∧
    iter k 91645714 ≠ iter k 824811425 ∧
    iter k 366595858 ≠ iter k 3299362721 ∧
    iter k 1466691346 ≠ iter k 13200222113 ∧
    iter k 11734642450 ≠ iter k 105611782049 ∧
    iter k 23462702866 ≠ iter k 211164325793 ∧
    iter k 648881347260178 ≠ iter k 5839932125341601 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2486
