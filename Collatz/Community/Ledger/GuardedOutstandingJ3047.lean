set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3047.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3047, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3047 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3047.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3047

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










/-- Cell 0 at j = 3047: u = 0 + 3047*2 = 6094, B = 3510226, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3510226 = 1 ∧ iter 87 31592033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3510226 ↔ P 31592033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 17, value 527129. -/
theorem cell0_meet : iter 17 3510226 = iter 17 31592033 := by
  decide +kernel
/-- Cell 1 at j = 3047: u = 1 + 3047*4 = 12189, B = 7020946, arrivals 107/118. -/
theorem cell1_arrivals :
    iter 107 7020946 = 1 ∧ iter 118 63188513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7020946 ↔ P 63188513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7020946 ≠ iter k 63188513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3047: u = 7 + 3047*8 = 24383, B = 14044690, arrivals 119/119. -/
theorem cell2_arrivals :
    iter 119 14044690 = 1 ∧ iter 119 126402209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14044690 ↔ P 126402209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 20. -/
theorem cell2_meet : iter 113 14044690 = iter 113 126402209 := by
  decide +kernel
/-- Cell 3 at j = 3047: u = 11 + 3047*16 = 48763, B = 28087570, arrivals 90/104. -/
theorem cell3_arrivals :
    iter 90 28087570 = 1 ∧ iter 104 252788129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28087570 ↔ P 252788129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 103, value 2. -/
theorem cell3_meet : iter 103 28087570 = iter 103 252788129 := by
  decide +kernel
/-- Cell 4 at j = 3047: u = 19 + 3047*32 = 97523, B = 56173330, arrivals 91/94. -/
theorem cell4_arrivals :
    iter 91 56173330 = 1 ∧ iter 94 505559969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56173330 ↔ P 505559969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56173330 ≠ iter k 505559969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3047: u = 3 + 3047*64 = 195011, B = 112326418, arrivals 160/106. -/
theorem cell5_arrivals :
    iter 160 112326418 = 1 ∧ iter 106 1010937761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112326418 ↔ P 1010937761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 112326418 = iter 159 1010937761 := by
  decide +kernel
/-- Cell 6 at j = 3047: u = 99 + 3047*128 = 390115, B = 224706322, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 224706322 = 1 ∧ iter 93 2022356897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224706322 ↔ P 2022356897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 50105. -/
theorem cell6_meet : iter 47 224706322 = iter 47 2022356897 := by
  decide +kernel
/-- Cell 7 at j = 3047: u = 35 + 3047*256 = 780067, B = 449318674, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 449318674 = 1 ∧ iter 97 4043868065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449318674 ↔ P 4043868065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 35, value 1688753. -/
theorem cell7_meet : iter 35 449318674 = iter 35 4043868065 := by
  decide +kernel
/-- Cell 8 at j = 3047: u = 419 + 3047*512 = 1560483, B = 898838290, arrivals 95/198. -/
theorem cell8_arrivals :
    iter 95 898838290 = 1 ∧ iter 198 8089544609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898838290 ↔ P 8089544609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 898838290 ≠ iter k 8089544609 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3047: u = 675 + 3047*1024 = 3120803, B = 1797582610, arrivals 69/110. -/
theorem cell9_arrivals :
    iter 69 1797582610 = 1 ∧ iter 110 16178243489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1797582610 ↔ P 16178243489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1797582610 ≠ iter k 16178243489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3047: u = 163 + 3047*2048 = 6240419, B = 3594481426, arrivals 200/127. -/
theorem cell10_arrivals :
    iter 200 3594481426 = 1 ∧ iter 127 32350332833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3594481426 ↔ P 32350332833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3594481426 ≠ iter k 32350332833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3047: u = 1187 + 3047*4096 = 12481699, B = 7189458706, arrivals 144/128. -/
theorem cell11_arrivals :
    iter 144 7189458706 = 1 ∧ iter 128 64705128353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7189458706 ↔ P 64705128353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 7189458706 = iter 143 64705128353 := by
  decide +kernel
/-- Cell 12 at j = 3047: u = 7331 + 3047*8192 = 24968355, B = 14381772562, arrivals 99/240. -/
theorem cell12_arrivals :
    iter 99 14381772562 = 1 ∧ iter 240 129435953057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14381772562 ↔ P 129435953057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14381772562 ≠ iter k 129435953057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3047: u = 3235 + 3047*16384 = 49925283, B = 28756963090, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 28756963090 = 1 ∧ iter 146 258812667809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28756963090 ↔ P 258812667809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 104, value 1019. -/
theorem cell13_meet : iter 104 28756963090 = iter 104 258812667809 := by
  decide +kernel
/-- Cell 14 at j = 3047: u = 11427 + 3047*32768 = 99855523, B = 57516781330, arrivals 231/223. -/
theorem cell14_arrivals :
    iter 231 57516781330 = 1 ∧ iter 223 517651031969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57516781330 ↔ P 517651031969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 57516781330 = iter 230 517651031969 := by
  decide +kernel
/-- Cell 16 at j = 3047: u = 27811 + 3047*131072 = 399404195, B = 230056816402, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 230056816402 = 1 ∧ iter 149 2070511347617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230056816402 ↔ P 2070511347617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 17099039. -/
theorem cell16_meet : iter 47 230056816402 = iter 47 2070511347617 := by
  decide +kernel
/-- Cell 17 at j = 3047: u = 224419 + 3047*262144 = 798977187, B = 460210859794, arrivals 134/207. -/
theorem cell17_arrivals :
    iter 134 460210859794 = 1 ∧ iter 207 4141897738145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460210859794 ↔ P 4141897738145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 460210859794 ≠ iter k 4141897738145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3047: u = 93347 + 3047*524288 = 1597598883, B = 920216956690, arrivals 135/151. -/
theorem cell18_arrivals :
    iter 135 920216956690 = 1 ∧ iter 151 8281952610209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920216956690 ↔ P 8281952610209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 2. -/
theorem cell18_meet : iter 150 920216956690 = iter 150 8281952610209 := by
  decide +kernel
/-- Cell 28 at j = 3047: u = 409824419 + 3047*452984832 = 1380654607523, B = 795257053933330, arrivals 113/113. -/
theorem cell28_arrivals :
    iter 113 795257053933330 = 1 ∧ iter 113 7157313485399969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795257053933330 ↔ P 7157313485399969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 35026787000. -/
theorem cell28_meet : iter 43 795257053933330 = iter 43 7157313485399969 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3047: [1, 4, 8, 9, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7020946 ≠ iter k 63188513 ∧
    iter k 56173330 ≠ iter k 505559969 ∧
    iter k 898838290 ≠ iter k 8089544609 ∧
    iter k 1797582610 ≠ iter k 16178243489 ∧
    iter k 3594481426 ≠ iter k 32350332833 ∧
    iter k 14381772562 ≠ iter k 129435953057 ∧
    iter k 460210859794 ≠ iter k 4141897738145 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3047
