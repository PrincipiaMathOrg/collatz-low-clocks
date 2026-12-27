set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1619.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1619, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1619 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1619.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1619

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










/-- Cell 0 at j = 1619: u = 0 + 1619*2 = 3238, B = 1865170, arrivals 75/178. -/
theorem cell0_arrivals :
    iter 75 1865170 = 1 ∧ iter 178 16786529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1865170 ↔ P 16786529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1865170 ≠ iter k 16786529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1619: u = 1 + 1619*4 = 6477, B = 3730834, arrivals 76/95. -/
theorem cell1_arrivals :
    iter 76 3730834 = 1 ∧ iter 95 33577505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3730834 ↔ P 33577505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3730834 ≠ iter k 33577505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1619: u = 7 + 1619*8 = 12959, B = 7464466, arrivals 50/96. -/
theorem cell2_arrivals :
    iter 50 7464466 = 1 ∧ iter 96 67180193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7464466 ↔ P 67180193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 2. -/
theorem cell2_meet : iter 95 7464466 = iter 95 67180193 := by
  decide +kernel
/-- Cell 3 at j = 1619: u = 11 + 1619*16 = 25915, B = 14927122, arrivals 181/97. -/
theorem cell3_arrivals :
    iter 181 14927122 = 1 ∧ iter 97 134344097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14927122 ↔ P 134344097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 14927122 = iter 180 134344097 := by
  decide +kernel
/-- Cell 4 at j = 1619: u = 19 + 1619*32 = 51827, B = 29852434, arrivals 117/182. -/
theorem cell4_arrivals :
    iter 117 29852434 = 1 ∧ iter 182 268671905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29852434 ↔ P 268671905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29852434 ≠ iter k 268671905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1619: u = 3 + 1619*64 = 103619, B = 59684626, arrivals 183/99. -/
theorem cell5_arrivals :
    iter 183 59684626 = 1 ∧ iter 99 537161633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59684626 ↔ P 537161633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 182, value 2. -/
theorem cell5_meet : iter 182 59684626 = iter 182 537161633 := by
  decide +kernel
/-- Cell 6 at j = 1619: u = 99 + 1619*128 = 207331, B = 119422738, arrivals 100/111. -/
theorem cell6_arrivals :
    iter 100 119422738 = 1 ∧ iter 111 1074804641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119422738 ↔ P 1074804641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 119422738 ≠ iter k 1074804641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1619: u = 35 + 1619*256 = 414499, B = 238751506, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 238751506 = 1 ∧ iter 131 2148763553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238751506 ↔ P 2148763553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 80669621. -/
theorem cell7_meet : iter 19 238751506 = iter 19 2148763553 := by
  decide +kernel
/-- Cell 8 at j = 1619: u = 419 + 1619*512 = 829347, B = 477703954, arrivals 159/129. -/
theorem cell8_arrivals :
    iter 159 477703954 = 1 ∧ iter 129 4299335585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477703954 ↔ P 4299335585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 158, value 2. -/
theorem cell8_meet : iter 158 477703954 = iter 158 4299335585 := by
  decide +kernel
/-- Cell 9 at j = 1619: u = 675 + 1619*1024 = 1658531, B = 955313938, arrivals 114/214. -/
theorem cell9_arrivals :
    iter 114 955313938 = 1 ∧ iter 214 8597825441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955313938 ↔ P 8597825441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 213, value 2. -/
theorem cell9_meet : iter 213 955313938 = iter 213 8597825441 := by
  decide +kernel
/-- Cell 10 at j = 1619: u = 163 + 1619*2048 = 3315875, B = 1909944082, arrivals 142/104. -/
theorem cell10_arrivals :
    iter 142 1909944082 = 1 ∧ iter 104 17189496737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1909944082 ↔ P 17189496737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 1909944082 = iter 141 17189496737 := by
  decide +kernel
/-- Cell 11 at j = 1619: u = 1187 + 1619*4096 = 6632611, B = 3820384018, arrivals 132/135. -/
theorem cell11_arrivals :
    iter 132 3820384018 = 1 ∧ iter 135 34383456161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3820384018 ↔ P 34383456161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3820384018 ≠ iter k 34383456161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1619: u = 7331 + 1619*8192 = 13270179, B = 7643623186, arrivals 190/190. -/
theorem cell12_arrivals :
    iter 190 7643623186 = 1 ∧ iter 190 68792608673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7643623186 ↔ P 68792608673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 39, value 16159700. -/
theorem cell12_meet : iter 39 7643623186 = iter 39 68792608673 := by
  decide +kernel
/-- Cell 13 at j = 1619: u = 3235 + 1619*16384 = 26528931, B = 15280664338, arrivals 191/210. -/
theorem cell13_arrivals :
    iter 191 15280664338 = 1 ∧ iter 210 137525979041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15280664338 ↔ P 137525979041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15280664338 ≠ iter k 137525979041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1619: u = 11427 + 1619*32768 = 53062819, B = 30564183826, arrivals 127/108. -/
theorem cell14_arrivals :
    iter 127 30564183826 = 1 ∧ iter 108 275077654433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30564183826 ↔ P 275077654433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30564183826 ≠ iter k 275077654433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1619: u = 27811 + 1619*131072 = 212233379, B = 122246426386, arrivals 137/137. -/
theorem cell16_arrivals :
    iter 137 122246426386 = 1 ∧ iter 137 1100217837473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122246426386 ↔ P 1100217837473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 544545119. -/
theorem cell16_meet : iter 30 122246426386 = iter 30 1100217837473 := by
  decide +kernel
/-- Cell 17 at j = 1619: u = 224419 + 1619*262144 = 424635555, B = 244590079762, arrivals 214/214. -/
theorem cell17_arrivals :
    iter 214 244590079762 = 1 ∧ iter 214 2201310717857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244590079762 ↔ P 2201310717857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 23087. -/
theorem cell17_meet : iter 101 244590079762 = iter 101 2201310717857 := by
  decide +kernel
/-- Cell 18 at j = 1619: u = 93347 + 1619*524288 = 848915619, B = 488975396626, arrivals 215/215. -/
theorem cell18_arrivals :
    iter 215 488975396626 = 1 ∧ iter 215 4400778569633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488975396626 ↔ P 4400778569633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 134, value 695. -/
theorem cell18_meet : iter 134 488975396626 = iter 134 4400778569633 := by
  decide +kernel
/-- Cell 28 at j = 1619: u = 409824419 + 1619*452984832 = 733792267427, B = 422664346038034, arrivals 277/212. -/
theorem cell28_arrivals :
    iter 277 422664346038034 = 1 ∧ iter 212 3803979114342305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422664346038034 ↔ P 3803979114342305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 422664346038034 ≠ iter k 3803979114342305 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1619: [0, 1, 4, 6, 11, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1865170 ≠ iter k 16786529 ∧
    iter k 3730834 ≠ iter k 33577505 ∧
    iter k 29852434 ≠ iter k 268671905 ∧
    iter k 119422738 ≠ iter k 1074804641 ∧
    iter k 3820384018 ≠ iter k 34383456161 ∧
    iter k 15280664338 ≠ iter k 137525979041 ∧
    iter k 30564183826 ≠ iter k 275077654433 ∧
    iter k 422664346038034 ≠ iter k 3803979114342305 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1619
