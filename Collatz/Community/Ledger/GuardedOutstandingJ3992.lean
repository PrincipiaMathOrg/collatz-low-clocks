set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3992.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3992, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3992 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3992.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3992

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










/-- Cell 0 at j = 3992: u = 0 + 3992*2 = 7984, B = 4598866, arrivals 211/122. -/
theorem cell0_arrivals :
    iter 211 4598866 = 1 ∧ iter 122 41389793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4598866 ↔ P 41389793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4598866 ≠ iter k 41389793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3992: u = 1 + 3992*4 = 15969, B = 9198226, arrivals 139/101. -/
theorem cell1_arrivals :
    iter 139 9198226 = 1 ∧ iter 101 82784033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9198226 ↔ P 82784033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 9198226 = iter 138 82784033 := by
  decide +kernel
/-- Cell 2 at j = 3992: u = 7 + 3992*8 = 31943, B = 18399250, arrivals 129/110. -/
theorem cell2_arrivals :
    iter 129 18399250 = 1 ∧ iter 110 165593249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18399250 ↔ P 165593249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18399250 ≠ iter k 165593249 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3992: u = 11 + 3992*16 = 63883, B = 36796690, arrivals 111/209. -/
theorem cell3_arrivals :
    iter 111 36796690 = 1 ∧ iter 209 331170209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36796690 ↔ P 331170209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 208, value 2. -/
theorem cell3_meet : iter 208 36796690 = iter 208 331170209 := by
  decide +kernel
/-- Cell 4 at j = 3992: u = 19 + 3992*32 = 127763, B = 73591570, arrivals 150/131. -/
theorem cell4_arrivals :
    iter 150 73591570 = 1 ∧ iter 131 662324129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73591570 ↔ P 662324129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73591570 ≠ iter k 662324129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3992: u = 3 + 3992*64 = 255491, B = 147162898, arrivals 67/273. -/
theorem cell5_arrivals :
    iter 67 147162898 = 1 ∧ iter 273 1324466081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147162898 ↔ P 1324466081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 272, value 2. -/
theorem cell5_meet : iter 272 147162898 = iter 272 1324466081 := by
  decide +kernel
/-- Cell 6 at j = 3992: u = 99 + 3992*128 = 511075, B = 294379282, arrivals 190/152. -/
theorem cell6_arrivals :
    iter 190 294379282 = 1 ∧ iter 152 2649413537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294379282 ↔ P 2649413537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 294379282 = iter 189 2649413537 := by
  decide +kernel
/-- Cell 7 at j = 3992: u = 35 + 3992*256 = 1021987, B = 588664594, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 588664594 = 1 ∧ iter 88 5297981345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588664594 ↔ P 5297981345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58932929. -/
theorem cell7_meet : iter 16 588664594 = iter 16 5297981345 := by
  decide +kernel
/-- Cell 8 at j = 3992: u = 419 + 3992*512 = 2044323, B = 1177530130, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1177530130 = 1 ∧ iter 116 10597771169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177530130 ↔ P 10597771169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 88414481. -/
theorem cell8_meet : iter 18 1177530130 = iter 18 10597771169 := by
  decide +kernel
/-- Cell 9 at j = 3992: u = 675 + 3992*1024 = 4088483, B = 2354966290, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2354966290 = 1 ∧ iter 109 21194696609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2354966290 ↔ P 21194696609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 55947557. -/
theorem cell9_meet : iter 26 2354966290 = iter 26 21194696609 := by
  decide +kernel
/-- Cell 10 at j = 3992: u = 163 + 3992*2048 = 8175779, B = 4709248786, arrivals 156/194. -/
theorem cell10_arrivals :
    iter 156 4709248786 = 1 ∧ iter 194 42383239073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4709248786 ↔ P 42383239073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4709248786 = iter 193 42383239073 := by
  decide +kernel
/-- Cell 11 at j = 3992: u = 1187 + 3992*4096 = 16352419, B = 9418993426, arrivals 279/279. -/
theorem cell11_arrivals :
    iter 279 9418993426 = 1 ∧ iter 279 84770940833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9418993426 ↔ P 84770940833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 94402766. -/
theorem cell11_meet : iter 32 9418993426 = iter 32 84770940833 := by
  decide +kernel
/-- Cell 12 at j = 3992: u = 7331 + 3992*8192 = 32709795, B = 18840842002, arrivals 101/158. -/
theorem cell12_arrivals :
    iter 101 18840842002 = 1 ∧ iter 158 169567578017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18840842002 ↔ P 169567578017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18840842002 ≠ iter k 169567578017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3992: u = 3235 + 3992*16384 = 65408163, B = 37675101970, arrivals 262/135. -/
theorem cell13_arrivals :
    iter 262 37675101970 = 1 ∧ iter 135 339075917729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37675101970 ↔ P 339075917729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37675101970 ≠ iter k 339075917729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3992: u = 11427 + 3992*32768 = 130821283, B = 75353059090, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 75353059090 = 1 ∧ iter 160 678177531809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75353059090 ↔ P 678177531809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 115, value 25634. -/
theorem cell14_meet : iter 115 75353059090 = iter 115 678177531809 := by
  decide +kernel
/-- Cell 16 at j = 3992: u = 27811 + 3992*131072 = 523267235, B = 301401927442, arrivals 219/143. -/
theorem cell16_arrivals :
    iter 219 301401927442 = 1 ∧ iter 143 2712617346977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301401927442 ↔ P 2712617346977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 301401927442 = iter 218 2712617346977 := by
  decide +kernel
/-- Cell 17 at j = 3992: u = 224419 + 3992*262144 = 1046703267, B = 602901081874, arrivals 209/139. -/
theorem cell17_arrivals :
    iter 209 602901081874 = 1 ∧ iter 139 5426109736865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602901081874 ↔ P 5426109736865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 602901081874 = iter 208 5426109736865 := by
  decide +kernel
/-- Cell 18 at j = 3992: u = 93347 + 3992*524288 = 2093051043, B = 1205597400850, arrivals 145/140. -/
theorem cell18_arrivals :
    iter 145 1205597400850 = 1 ∧ iter 140 10850376607649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205597400850 ↔ P 10850376607649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1205597400850 ≠ iter k 10850376607649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3992: u = 409824419 + 3992*452984832 = 1808725273763, B = 1041825757687570, arrivals 253/245. -/
theorem cell28_arrivals :
    iter 253 1041825757687570 = 1 ∧ iter 245 9376431819188129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041825757687570 ↔ P 9376431819188129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1041825757687570 = iter 252 9376431819188129 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3992: [0, 2, 4, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4598866 ≠ iter k 41389793 ∧
    iter k 18399250 ≠ iter k 165593249 ∧
    iter k 73591570 ≠ iter k 662324129 ∧
    iter k 18840842002 ≠ iter k 169567578017 ∧
    iter k 37675101970 ≠ iter k 339075917729 ∧
    iter k 1205597400850 ≠ iter k 10850376607649 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3992
