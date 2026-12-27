set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 272.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 272, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 272 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 272.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ272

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










/-- Cell 0 at j = 272: u = 0 + 272*2 = 544, B = 313426, arrivals 131/120. -/
theorem cell0_arrivals :
    iter 131 313426 = 1 ∧ iter 120 2820833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313426 ↔ P 2820833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 313426 ≠ iter k 2820833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 272: u = 1 + 272*4 = 1089, B = 627346, arrivals 56/132. -/
theorem cell1_arrivals :
    iter 56 627346 = 1 ∧ iter 132 5646113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627346 ↔ P 5646113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 627346 = iter 131 5646113 := by
  decide +kernel
/-- Cell 2 at j = 272: u = 7 + 272*8 = 2183, B = 1257490, arrivals 76/133. -/
theorem cell2_arrivals :
    iter 76 1257490 = 1 ∧ iter 133 11317409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1257490 ↔ P 11317409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1257490 ≠ iter k 11317409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 272: u = 11 + 272*16 = 4363, B = 2513170, arrivals 107/107. -/
theorem cell3_arrivals :
    iter 107 2513170 = 1 ∧ iter 107 22618529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2513170 ↔ P 22618529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 906788. -/
theorem cell3_meet : iter 30 2513170 = iter 30 22618529 := by
  decide +kernel
/-- Cell 4 at j = 272: u = 19 + 272*32 = 8723, B = 5024530, arrivals 116/116. -/
theorem cell4_arrivals :
    iter 116 5024530 = 1 ∧ iter 116 45220769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5024530 ↔ P 45220769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 79580. -/
theorem cell4_meet : iter 25 5024530 = iter 25 45220769 := by
  decide +kernel
/-- Cell 5 at j = 272: u = 3 + 272*64 = 17411, B = 10028818, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 10028818 = 1 ∧ iter 125 90259361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10028818 ↔ P 90259361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 50258. -/
theorem cell5_meet : iter 33 10028818 = iter 33 90259361 := by
  decide +kernel
/-- Cell 6 at j = 272: u = 99 + 272*128 = 34915, B = 20111122, arrivals 80/80. -/
theorem cell6_arrivals :
    iter 80 20111122 = 1 ∧ iter 80 181000097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20111122 ↔ P 181000097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 537509. -/
theorem cell6_meet : iter 29 20111122 = iter 29 181000097 := by
  decide +kernel
/-- Cell 7 at j = 272: u = 35 + 272*256 = 69667, B = 40128274, arrivals 184/184. -/
theorem cell7_arrivals :
    iter 184 40128274 = 1 ∧ iter 184 361154465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40128274 ↔ P 361154465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4017359. -/
theorem cell7_meet : iter 16 40128274 = iter 16 361154465 := by
  decide +kernel
/-- Cell 8 at j = 272: u = 419 + 272*512 = 139683, B = 80457490, arrivals 85/85. -/
theorem cell8_arrivals :
    iter 85 80457490 = 1 ∧ iter 85 724117409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80457490 ↔ P 724117409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 6041126. -/
theorem cell8_meet : iter 18 80457490 = iter 18 724117409 := by
  decide +kernel
/-- Cell 9 at j = 272: u = 675 + 272*1024 = 279203, B = 160821010, arrivals 113/186. -/
theorem cell9_arrivals :
    iter 113 160821010 = 1 ∧ iter 186 1447389089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160821010 ↔ P 1447389089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 160821010 ≠ iter k 1447389089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 272: u = 163 + 272*2048 = 557219, B = 320958226, arrivals 122/168. -/
theorem cell10_arrivals :
    iter 122 320958226 = 1 ∧ iter 168 2888624033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320958226 ↔ P 2888624033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 320958226 = iter 167 2888624033 := by
  decide +kernel
/-- Cell 11 at j = 272: u = 1187 + 272*4096 = 1115299, B = 642412306, arrivals 66/115. -/
theorem cell11_arrivals :
    iter 66 642412306 = 1 ∧ iter 115 5781710753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642412306 ↔ P 5781710753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 642412306 ≠ iter k 5781710753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 272: u = 7331 + 272*8192 = 2235555, B = 1287679762, arrivals 162/143. -/
theorem cell12_arrivals :
    iter 162 1287679762 = 1 ∧ iter 143 11589117857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1287679762 ↔ P 11589117857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1287679762 ≠ iter k 11589117857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 272: u = 3235 + 272*16384 = 4459683, B = 2568777490, arrivals 171/190. -/
theorem cell13_arrivals :
    iter 171 2568777490 = 1 ∧ iter 190 23118997409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2568777490 ↔ P 23118997409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2568777490 ≠ iter k 23118997409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 272: u = 11427 + 272*32768 = 8924323, B = 5140410130, arrivals 72/118. -/
theorem cell14_arrivals :
    iter 72 5140410130 = 1 ∧ iter 118 46263691169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5140410130 ↔ P 46263691169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 2. -/
theorem cell14_meet : iter 117 5140410130 = iter 117 46263691169 := by
  decide +kernel
/-- Cell 16 at j = 272: u = 27811 + 272*131072 = 35679395, B = 20551331602, arrivals 136/174. -/
theorem cell16_arrivals :
    iter 136 20551331602 = 1 ∧ iter 174 184961984417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20551331602 ↔ P 184961984417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 20551331602 = iter 173 184961984417 := by
  decide +kernel
/-- Cell 17 at j = 272: u = 224419 + 272*262144 = 71527587, B = 41199890194, arrivals 175/156. -/
theorem cell17_arrivals :
    iter 175 41199890194 = 1 ∧ iter 156 370799011745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41199890194 ↔ P 370799011745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 41199890194 ≠ iter k 370799011745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 272: u = 93347 + 272*524288 = 142699683, B = 82195017490, arrivals 195/176. -/
theorem cell18_arrivals :
    iter 195 82195017490 = 1 ∧ iter 176 739755157409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82195017490 ↔ P 739755157409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 82195017490 ≠ iter k 739755157409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 272: u = 409824419 + 272*452984832 = 123621698723, B = 71206098464530, arrivals 146/265. -/
theorem cell28_arrivals :
    iter 146 71206098464530 = 1 ∧ iter 265 640854886180769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71206098464530 ↔ P 640854886180769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 71206098464530 ≠ iter k 640854886180769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 272: [0, 2, 9, 11, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 313426 ≠ iter k 2820833 ∧
    iter k 1257490 ≠ iter k 11317409 ∧
    iter k 160821010 ≠ iter k 1447389089 ∧
    iter k 642412306 ≠ iter k 5781710753 ∧
    iter k 1287679762 ≠ iter k 11589117857 ∧
    iter k 2568777490 ≠ iter k 23118997409 ∧
    iter k 41199890194 ≠ iter k 370799011745 ∧
    iter k 82195017490 ≠ iter k 739755157409 ∧
    iter k 71206098464530 ≠ iter k 640854886180769 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ272
