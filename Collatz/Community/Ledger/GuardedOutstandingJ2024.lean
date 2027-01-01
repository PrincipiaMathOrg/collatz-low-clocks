set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2024.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2024, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2024 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2024.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2024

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










/-- Cell 0 at j = 2024: u = 0 + 2024*2 = 4048, B = 2331730, arrivals 88/126. -/
theorem cell0_arrivals :
    iter 88 2331730 = 1 ∧ iter 126 20985569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2331730 ↔ P 20985569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2331730 = iter 125 20985569 := by
  decide +kernel
/-- Cell 1 at j = 2024: u = 1 + 2024*4 = 8097, B = 4663954, arrivals 70/81. -/
theorem cell1_arrivals :
    iter 70 4663954 = 1 ∧ iter 81 41975585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4663954 ↔ P 41975585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4663954 ≠ iter k 41975585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2024: u = 7 + 2024*8 = 16199, B = 9330706, arrivals 101/104. -/
theorem cell2_arrivals :
    iter 101 9330706 = 1 ∧ iter 104 83976353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9330706 ↔ P 83976353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9330706 ≠ iter k 83976353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2024: u = 11 + 2024*16 = 32395, B = 18659602, arrivals 83/140. -/
theorem cell3_arrivals :
    iter 83 18659602 = 1 ∧ iter 140 167936417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18659602 ↔ P 167936417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18659602 ≠ iter k 167936417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2024: u = 19 + 2024*32 = 64787, B = 37317394, arrivals 111/84. -/
theorem cell4_arrivals :
    iter 111 37317394 = 1 ∧ iter 84 335856545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37317394 ↔ P 335856545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37317394 ≠ iter k 335856545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2024: u = 3 + 2024*64 = 129539, B = 74614546, arrivals 131/131. -/
theorem cell5_arrivals :
    iter 131 74614546 = 1 ∧ iter 131 671530913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74614546 ↔ P 671530913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 379019. -/
theorem cell5_meet : iter 52 74614546 = iter 52 671530913 := by
  decide +kernel
/-- Cell 6 at j = 2024: u = 99 + 2024*128 = 259171, B = 149282578, arrivals 124/94. -/
theorem cell6_arrivals :
    iter 124 149282578 = 1 ∧ iter 94 1343543201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149282578 ↔ P 1343543201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 149282578 = iter 123 1343543201 := by
  decide +kernel
/-- Cell 7 at j = 2024: u = 35 + 2024*256 = 518179, B = 298471186, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 298471186 = 1 ∧ iter 87 2686240673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298471186 ↔ P 2686240673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29880821. -/
theorem cell7_meet : iter 16 298471186 = iter 16 2686240673 := by
  decide +kernel
/-- Cell 8 at j = 2024: u = 419 + 2024*512 = 1036707, B = 597143314, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 597143314 = 1 ∧ iter 126 5374289825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597143314 ↔ P 5374289825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 44836319. -/
theorem cell8_meet : iter 18 597143314 = iter 18 5374289825 := by
  decide +kernel
/-- Cell 9 at j = 2024: u = 675 + 2024*1024 = 2073251, B = 1194192658, arrivals 89/89. -/
theorem cell9_arrivals :
    iter 89 1194192658 = 1 ∧ iter 89 10747733921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194192658 ↔ P 10747733921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 37827668. -/
theorem cell9_meet : iter 24 1194192658 = iter 24 10747733921 := by
  decide +kernel
/-- Cell 10 at j = 2024: u = 163 + 2024*2048 = 4145315, B = 2387701522, arrivals 220/90. -/
theorem cell10_arrivals :
    iter 220 2387701522 = 1 ∧ iter 90 21489313697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2387701522 ↔ P 21489313697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 219, value 2. -/
theorem cell10_meet : iter 219 2387701522 = iter 219 21489313697 := by
  decide +kernel
/-- Cell 11 at j = 2024: u = 1187 + 2024*4096 = 8291491, B = 4775898898, arrivals 113/113. -/
theorem cell11_arrivals :
    iter 113 4775898898 = 1 ∧ iter 113 42983090081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4775898898 ↔ P 42983090081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 14182787. -/
theorem cell11_meet : iter 29 4775898898 = iter 29 42983090081 := by
  decide +kernel
/-- Cell 12 at j = 2024: u = 7331 + 2024*8192 = 16587939, B = 9554652946, arrivals 100/203. -/
theorem cell12_arrivals :
    iter 100 9554652946 = 1 ∧ iter 203 85991876513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9554652946 ↔ P 85991876513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9554652946 ≠ iter k 85991876513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2024: u = 3235 + 2024*16384 = 33164451, B = 19102723858, arrivals 215/215. -/
theorem cell13_arrivals :
    iter 215 19102723858 = 1 ∧ iter 215 171924514721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19102723858 ↔ P 171924514721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 436659761. -/
theorem cell13_meet : iter 53 19102723858 = iter 53 171924514721 := by
  decide +kernel
/-- Cell 14 at j = 2024: u = 11427 + 2024*32768 = 66333859, B = 38208302866, arrivals 132/132. -/
theorem cell14_arrivals :
    iter 132 38208302866 = 1 ∧ iter 132 343874725793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38208302866 ↔ P 343874725793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 33734. -/
theorem cell14_meet : iter 74 38208302866 = iter 74 343874725793 := by
  decide +kernel
/-- Cell 16 at j = 2024: u = 27811 + 2024*131072 = 265317539, B = 152822902546, arrivals 104/207. -/
theorem cell16_arrivals :
    iter 104 152822902546 = 1 ∧ iter 207 1375406122913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152822902546 ↔ P 1375406122913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 152822902546 ≠ iter k 1375406122913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2024: u = 224419 + 2024*262144 = 530803875, B = 305743032082, arrivals 119/208. -/
theorem cell17_arrivals :
    iter 119 305743032082 = 1 ∧ iter 208 2751687288737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305743032082 ↔ P 2751687288737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 305743032082 ≠ iter k 2751687288737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2024: u = 93347 + 2024*524288 = 1061252259, B = 611281301266, arrivals 136/120. -/
theorem cell18_arrivals :
    iter 136 611281301266 = 1 ∧ iter 120 5501531711393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611281301266 ↔ P 5501531711393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 2. -/
theorem cell18_meet : iter 135 611281301266 = iter 135 5501531711393 := by
  decide +kernel
/-- Cell 28 at j = 2024: u = 409824419 + 2024*452984832 = 917251124387, B = 528336647646994, arrivals 233/233. -/
theorem cell28_arrivals :
    iter 233 528336647646994 = 1 ∧ iter 233 4755029828822945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528336647646994 ↔ P 4755029828822945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 1256600613602. -/
theorem cell28_meet : iter 42 528336647646994 = iter 42 4755029828822945 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2024: [1, 2, 3, 4, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4663954 ≠ iter k 41975585 ∧
    iter k 9330706 ≠ iter k 83976353 ∧
    iter k 18659602 ≠ iter k 167936417 ∧
    iter k 37317394 ≠ iter k 335856545 ∧
    iter k 9554652946 ≠ iter k 85991876513 ∧
    iter k 152822902546 ≠ iter k 1375406122913 ∧
    iter k 305743032082 ≠ iter k 2751687288737 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2024
