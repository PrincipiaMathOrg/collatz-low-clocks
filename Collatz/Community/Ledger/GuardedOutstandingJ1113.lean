set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1113.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1113, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1113 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1113.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1113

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










/-- Cell 0 at j = 1113: u = 0 + 1113*2 = 2226, B = 1282258, arrivals 57/122. -/
theorem cell0_arrivals :
    iter 57 1282258 = 1 ∧ iter 122 11540321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1282258 ↔ P 11540321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1282258 ≠ iter k 11540321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1113: u = 1 + 1113*4 = 4453, B = 2565010, arrivals 53/142. -/
theorem cell1_arrivals :
    iter 53 2565010 = 1 ∧ iter 142 23085089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2565010 ↔ P 23085089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2565010 ≠ iter k 23085089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1113: u = 7 + 1113*8 = 8911, B = 5132818, arrivals 89/135. -/
theorem cell2_arrivals :
    iter 89 5132818 = 1 ∧ iter 135 46195361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5132818 ↔ P 46195361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 5132818 = iter 134 46195361 := by
  decide +kernel
/-- Cell 3 at j = 1113: u = 11 + 1113*16 = 17819, B = 10263826, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 10263826 = 1 ∧ iter 144 92374433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10263826 ↔ P 92374433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 5150. -/
theorem cell3_meet : iter 49 10263826 = iter 49 92374433 := by
  decide +kernel
/-- Cell 4 at j = 1113: u = 19 + 1113*32 = 35635, B = 20525842, arrivals 145/91. -/
theorem cell4_arrivals :
    iter 145 20525842 = 1 ∧ iter 91 184732577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20525842 ↔ P 184732577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 20525842 = iter 144 184732577 := by
  decide +kernel
/-- Cell 5 at j = 1113: u = 3 + 1113*64 = 71235, B = 41031442, arrivals 165/119. -/
theorem cell5_arrivals :
    iter 165 41031442 = 1 ∧ iter 119 369282977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41031442 ↔ P 369282977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 41031442 = iter 164 369282977 := by
  decide +kernel
/-- Cell 6 at j = 1113: u = 99 + 1113*128 = 142563, B = 82116370, arrivals 147/93. -/
theorem cell6_arrivals :
    iter 147 82116370 = 1 ∧ iter 93 739047329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82116370 ↔ P 739047329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 82116370 = iter 146 739047329 := by
  decide +kernel
/-- Cell 7 at j = 1113: u = 35 + 1113*256 = 284963, B = 164138770, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 164138770 = 1 ∧ iter 175 1477248929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164138770 ↔ P 1477248929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 24648617. -/
theorem cell7_meet : iter 17 164138770 = iter 17 1477248929 := by
  decide +kernel
/-- Cell 8 at j = 1113: u = 419 + 1113*512 = 570275, B = 328478482, arrivals 130/149. -/
theorem cell8_arrivals :
    iter 130 328478482 = 1 ∧ iter 149 2956306337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328478482 ↔ P 2956306337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 328478482 ≠ iter k 2956306337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1113: u = 675 + 1113*1024 = 1140387, B = 656862994, arrivals 161/150. -/
theorem cell9_arrivals :
    iter 161 656862994 = 1 ∧ iter 150 5911766945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656862994 ↔ P 5911766945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 656862994 ≠ iter k 5911766945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1113: u = 163 + 1113*2048 = 2279587, B = 1313042194, arrivals 78/132. -/
theorem cell10_arrivals :
    iter 78 1313042194 = 1 ∧ iter 132 11817379745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1313042194 ↔ P 11817379745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 1313042194 = iter 131 11817379745 := by
  decide +kernel
/-- Cell 11 at j = 1113: u = 1187 + 1113*4096 = 4560035, B = 2626580242, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 2626580242 = 1 ∧ iter 133 23639222177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2626580242 ↔ P 23639222177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 93600542. -/
theorem cell11_meet : iter 27 2626580242 = iter 27 23639222177 := by
  decide +kernel
/-- Cell 12 at j = 1113: u = 7331 + 1113*8192 = 9125027, B = 5256015634, arrivals 115/134. -/
theorem cell12_arrivals :
    iter 115 5256015634 = 1 ∧ iter 134 47304140705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5256015634 ↔ P 47304140705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5256015634 ≠ iter k 47304140705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1113: u = 3235 + 1113*16384 = 18238627, B = 10505449234, arrivals 135/173. -/
theorem cell13_arrivals :
    iter 135 10505449234 = 1 ∧ iter 173 94549043105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10505449234 ↔ P 94549043105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 10505449234 = iter 172 94549043105 := by
  decide +kernel
/-- Cell 14 at j = 1113: u = 11427 + 1113*32768 = 36482211, B = 21013753618, arrivals 136/174. -/
theorem cell14_arrivals :
    iter 136 21013753618 = 1 ∧ iter 174 189123782561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21013753618 ↔ P 189123782561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 21013753618 = iter 173 189123782561 := by
  decide +kernel
/-- Cell 16 at j = 1113: u = 27811 + 1113*131072 = 145910947, B = 84044705554, arrivals 176/103. -/
theorem cell16_arrivals :
    iter 176 84044705554 = 1 ∧ iter 103 756402349985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84044705554 ↔ P 756402349985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 84044705554 ≠ iter k 756402349985 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1113: u = 224419 + 1113*262144 = 291990691, B = 168186638098, arrivals 242/185. -/
theorem cell17_arrivals :
    iter 242 168186638098 = 1 ∧ iter 185 1513679742881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168186638098 ↔ P 1513679742881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 168186638098 ≠ iter k 1513679742881 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1113: u = 93347 + 1113*524288 = 583625891, B = 336168513298, arrivals 186/216. -/
theorem cell18_arrivals :
    iter 186 336168513298 = 1 ∧ iter 216 3025516619681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336168513298 ↔ P 3025516619681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 336168513298 = iter 215 3025516619681 := by
  decide +kernel
/-- Cell 28 at j = 1113: u = 409824419 + 1113*452984832 = 504581942435, B = 290639198842642, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 290639198842642 = 1 ∧ iter 159 2615752789583777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290639198842642 ↔ P 2615752789583777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 60686650028. -/
theorem cell28_meet : iter 36 290639198842642 = iter 36 2615752789583777 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1113: [0, 1, 8, 9, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1282258 ≠ iter k 11540321 ∧
    iter k 2565010 ≠ iter k 23085089 ∧
    iter k 328478482 ≠ iter k 2956306337 ∧
    iter k 656862994 ≠ iter k 5911766945 ∧
    iter k 5256015634 ≠ iter k 47304140705 ∧
    iter k 84044705554 ≠ iter k 756402349985 ∧
    iter k 168186638098 ≠ iter k 1513679742881 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1113
