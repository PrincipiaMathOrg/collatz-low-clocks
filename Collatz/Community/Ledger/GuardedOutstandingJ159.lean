set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 159.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 159, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 159 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 159.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ159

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










/-- Cell 0 at j = 159: u = 0 + 159*2 = 318, B = 183250, arrivals 78/154. -/
theorem cell0_arrivals :
    iter 78 183250 = 1 ∧ iter 154 1649249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183250 ↔ P 1649249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 183250 = iter 153 1649249 := by
  decide +kernel
/-- Cell 1 at j = 159: u = 1 + 159*4 = 637, B = 366994, arrivals 60/98. -/
theorem cell1_arrivals :
    iter 60 366994 = 1 ∧ iter 98 3302945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366994 ↔ P 3302945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2. -/
theorem cell1_meet : iter 97 366994 = iter 97 3302945 := by
  decide +kernel
/-- Cell 2 at j = 159: u = 7 + 159*8 = 1279, B = 736786, arrivals 156/80. -/
theorem cell2_arrivals :
    iter 156 736786 = 1 ∧ iter 80 6631073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736786 ↔ P 6631073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 736786 = iter 155 6631073 := by
  decide +kernel
/-- Cell 3 at j = 159: u = 11 + 159*16 = 2555, B = 1471762, arrivals 111/100. -/
theorem cell3_arrivals :
    iter 111 1471762 = 1 ∧ iter 100 13245857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1471762 ↔ P 13245857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1471762 ≠ iter k 13245857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 159: u = 19 + 159*32 = 5107, B = 2941714, arrivals 120/101. -/
theorem cell4_arrivals :
    iter 120 2941714 = 1 ∧ iter 101 26475425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2941714 ↔ P 26475425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2941714 ≠ iter k 26475425 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 159: u = 3 + 159*64 = 10179, B = 5863186, arrivals 83/140. -/
theorem cell5_arrivals :
    iter 83 5863186 = 1 ∧ iter 140 52768673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5863186 ↔ P 52768673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5863186 ≠ iter k 52768673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 159: u = 99 + 159*128 = 20451, B = 11779858, arrivals 141/103. -/
theorem cell6_arrivals :
    iter 141 11779858 = 1 ∧ iter 103 106018721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11779858 ↔ P 106018721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 11779858 = iter 140 106018721 := by
  decide +kernel
/-- Cell 7 at j = 159: u = 35 + 159*256 = 40739, B = 23465746, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 23465746 = 1 ∧ iter 150 211191713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23465746 ↔ P 211191713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 5285756. -/
theorem cell7_meet : iter 18 23465746 = iter 18 211191713 := by
  decide +kernel
/-- Cell 8 at j = 159: u = 419 + 159*512 = 81827, B = 47132434, arrivals 170/124. -/
theorem cell8_arrivals :
    iter 170 47132434 = 1 ∧ iter 124 424191905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47132434 ↔ P 424191905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 169, value 2. -/
theorem cell8_meet : iter 169 47132434 = iter 169 424191905 := by
  decide +kernel
/-- Cell 9 at j = 159: u = 675 + 159*1024 = 163491, B = 94170898, arrivals 144/133. -/
theorem cell9_arrivals :
    iter 144 94170898 = 1 ∧ iter 133 847538081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94170898 ↔ P 847538081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 94170898 ≠ iter k 847538081 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 159: u = 163 + 159*2048 = 325795, B = 187658002, arrivals 145/137. -/
theorem cell10_arrivals :
    iter 145 187658002 = 1 ∧ iter 137 1688922017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187658002 ↔ P 1688922017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 187658002 = iter 144 1688922017 := by
  decide +kernel
/-- Cell 11 at j = 159: u = 1187 + 159*4096 = 652451, B = 375811858, arrivals 108/122. -/
theorem cell11_arrivals :
    iter 108 375811858 = 1 ∧ iter 122 3382306721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375811858 ↔ P 3382306721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 121, value 2. -/
theorem cell11_meet : iter 121 375811858 = iter 121 3382306721 := by
  decide +kernel
/-- Cell 12 at j = 159: u = 7331 + 159*8192 = 1309859, B = 754478866, arrivals 166/258. -/
theorem cell12_arrivals :
    iter 166 754478866 = 1 ∧ iter 258 6790309793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754478866 ↔ P 6790309793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 257, value 2. -/
theorem cell12_meet : iter 257 754478866 = iter 257 6790309793 := by
  decide +kernel
/-- Cell 13 at j = 159: u = 3235 + 159*16384 = 2608291, B = 1502375698, arrivals 110/167. -/
theorem cell13_arrivals :
    iter 110 1502375698 = 1 ∧ iter 167 13521381281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1502375698 ↔ P 13521381281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1502375698 ≠ iter k 13521381281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 159: u = 11427 + 159*32768 = 5221539, B = 3007606546, arrivals 141/222. -/
theorem cell14_arrivals :
    iter 141 3007606546 = 1 ∧ iter 222 27068458913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3007606546 ↔ P 27068458913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3007606546 ≠ iter k 27068458913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 159: u = 27811 + 159*131072 = 20868259, B = 12020117266, arrivals 113/143. -/
theorem cell16_arrivals :
    iter 113 12020117266 = 1 ∧ iter 143 108181055393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12020117266 ↔ P 108181055393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 142, value 2. -/
theorem cell16_meet : iter 142 12020117266 = iter 142 108181055393 := by
  decide +kernel
/-- Cell 17 at j = 159: u = 224419 + 159*262144 = 41905315, B = 24137461522, arrivals 141/217. -/
theorem cell17_arrivals :
    iter 141 24137461522 = 1 ∧ iter 217 217237153697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24137461522 ↔ P 217237153697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 24137461522 = iter 216 217237153697 := by
  decide +kernel
/-- Cell 18 at j = 159: u = 93347 + 159*524288 = 83455139, B = 48070160146, arrivals 210/218. -/
theorem cell18_arrivals :
    iter 210 48070160146 = 1 ∧ iter 218 432631441313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48070160146 ↔ P 432631441313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 217, value 2. -/
theorem cell18_meet : iter 217 48070160146 = iter 217 432631441313 := by
  decide +kernel
/-- Cell 28 at j = 159: u = 409824419 + 159*452984832 = 72434412707, B = 41722221719314, arrivals 223/199. -/
theorem cell28_arrivals :
    iter 223 41722221719314 = 1 ∧ iter 199 375499995473825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41722221719314 ↔ P 375499995473825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 222, value 2. -/
theorem cell28_meet : iter 222 41722221719314 = iter 222 375499995473825 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 159: [3, 4, 5, 9, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1471762 ≠ iter k 13245857 ∧
    iter k 2941714 ≠ iter k 26475425 ∧
    iter k 5863186 ≠ iter k 52768673 ∧
    iter k 94170898 ≠ iter k 847538081 ∧
    iter k 1502375698 ≠ iter k 13521381281 ∧
    iter k 3007606546 ≠ iter k 27068458913 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ159
