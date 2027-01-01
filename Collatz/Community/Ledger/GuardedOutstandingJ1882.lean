set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1882.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1882, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1882 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1882.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1882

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










/-- Cell 0 at j = 1882: u = 0 + 1882*2 = 3764, B = 2168146, arrivals 232/175. -/
theorem cell0_arrivals :
    iter 232 2168146 = 1 ∧ iter 175 19513313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2168146 ↔ P 19513313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2168146 ≠ iter k 19513313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1882: u = 1 + 1882*4 = 7529, B = 4336786, arrivals 100/100. -/
theorem cell1_arrivals :
    iter 100 4336786 = 1 ∧ iter 100 39031073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4336786 ↔ P 39031073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 524. -/
theorem cell1_meet : iter 78 4336786 = iter 78 39031073 := by
  decide +kernel
/-- Cell 2 at j = 1882: u = 7 + 1882*8 = 15063, B = 8676370, arrivals 50/139. -/
theorem cell2_arrivals :
    iter 50 8676370 = 1 ∧ iter 139 78087329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8676370 ↔ P 78087329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8676370 ≠ iter k 78087329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1882: u = 11 + 1882*16 = 30123, B = 17350930, arrivals 159/159. -/
theorem cell3_arrivals :
    iter 159 17350930 = 1 ∧ iter 159 156158369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17350930 ↔ P 156158369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 153, value 20. -/
theorem cell3_meet : iter 153 17350930 = iter 153 156158369 := by
  decide +kernel
/-- Cell 4 at j = 1882: u = 19 + 1882*32 = 60243, B = 34700050, arrivals 141/122. -/
theorem cell4_arrivals :
    iter 141 34700050 = 1 ∧ iter 122 312300449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34700050 ↔ P 312300449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34700050 ≠ iter k 312300449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1882: u = 3 + 1882*64 = 120451, B = 69379858, arrivals 85/104. -/
theorem cell5_arrivals :
    iter 85 69379858 = 1 ∧ iter 104 624418721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69379858 ↔ P 624418721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 69379858 ≠ iter k 624418721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1882: u = 99 + 1882*128 = 240995, B = 138813202, arrivals 124/246. -/
theorem cell6_arrivals :
    iter 124 138813202 = 1 ∧ iter 246 1249318817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138813202 ↔ P 1249318817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 245, value 2. -/
theorem cell6_meet : iter 245 138813202 = iter 245 1249318817 := by
  decide +kernel
/-- Cell 7 at j = 1882: u = 35 + 1882*256 = 481827, B = 277532434, arrivals 163/182. -/
theorem cell7_arrivals :
    iter 163 277532434 = 1 ∧ iter 182 2497791905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277532434 ↔ P 2497791905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 277532434 ≠ iter k 2497791905 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1882: u = 419 + 1882*512 = 964003, B = 555265810, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 555265810 = 1 ∧ iter 164 4997392289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555265810 ↔ P 4997392289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 316598321. -/
theorem cell8_meet : iter 23 555265810 = iter 23 4997392289 := by
  decide +kernel
/-- Cell 9 at j = 1882: u = 675 + 1882*1024 = 1927843, B = 1110437650, arrivals 154/165. -/
theorem cell9_arrivals :
    iter 154 1110437650 = 1 ∧ iter 165 9993938849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110437650 ↔ P 9993938849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1110437650 ≠ iter k 9993938849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1882: u = 163 + 1882*2048 = 3854499, B = 2220191506, arrivals 193/212. -/
theorem cell10_arrivals :
    iter 193 2220191506 = 1 ∧ iter 212 19981723553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2220191506 ↔ P 19981723553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2220191506 ≠ iter k 19981723553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1882: u = 1187 + 1882*4096 = 7709859, B = 4440878866, arrivals 113/110. -/
theorem cell11_arrivals :
    iter 113 4440878866 = 1 ∧ iter 110 39967909793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4440878866 ↔ P 39967909793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4440878866 ≠ iter k 39967909793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1882: u = 7331 + 1882*8192 = 15424675, B = 8884612882, arrivals 168/111. -/
theorem cell12_arrivals :
    iter 168 8884612882 = 1 ∧ iter 111 79961515937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8884612882 ↔ P 79961515937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8884612882 ≠ iter k 79961515937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1882: u = 3235 + 1882*16384 = 30837923, B = 17762643730, arrivals 188/245. -/
theorem cell13_arrivals :
    iter 188 17762643730 = 1 ∧ iter 245 159863793569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17762643730 ↔ P 159863793569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17762643730 ≠ iter k 159863793569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1882: u = 11427 + 1882*32768 = 61680803, B = 35528142610, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 35528142610 = 1 ∧ iter 151 319753283489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35528142610 ↔ P 319753283489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 65, value 16059998. -/
theorem cell14_meet : iter 65 35528142610 = iter 65 319753283489 := by
  decide +kernel
/-- Cell 16 at j = 1882: u = 27811 + 1882*131072 = 246705315, B = 142102261522, arrivals 153/134. -/
theorem cell16_arrivals :
    iter 153 142102261522 = 1 ∧ iter 134 1278920353697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142102261522 ↔ P 1278920353697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 142102261522 ≠ iter k 1278920353697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1882: u = 224419 + 1882*262144 = 493579427, B = 284301750034, arrivals 173/181. -/
theorem cell17_arrivals :
    iter 173 284301750034 = 1 ∧ iter 181 2558715750305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284301750034 ↔ P 2558715750305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 284301750034 = iter 180 2558715750305 := by
  decide +kernel
/-- Cell 18 at j = 1882: u = 93347 + 1882*524288 = 986803363, B = 568398737170, arrivals 201/201. -/
theorem cell18_arrivals :
    iter 201 568398737170 = 1 ∧ iter 201 5115588634529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568398737170 ↔ P 5115588634529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 108, value 305552. -/
theorem cell18_meet : iter 108 568398737170 = iter 108 5115588634529 := by
  decide +kernel
/-- Cell 28 at j = 1882: u = 409824419 + 1882*452984832 = 852927278243, B = 491286112268050, arrivals 388/255. -/
theorem cell28_arrivals :
    iter 388 491286112268050 = 1 ∧ iter 255 4421575010412449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491286112268050 ↔ P 4421575010412449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 491286112268050 ≠ iter k 4421575010412449 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 1882: [0, 2, 4, 5, 7, 9, 10, 11, 12, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2168146 ≠ iter k 19513313 ∧
    iter k 8676370 ≠ iter k 78087329 ∧
    iter k 34700050 ≠ iter k 312300449 ∧
    iter k 69379858 ≠ iter k 624418721 ∧
    iter k 277532434 ≠ iter k 2497791905 ∧
    iter k 1110437650 ≠ iter k 9993938849 ∧
    iter k 2220191506 ≠ iter k 19981723553 ∧
    iter k 4440878866 ≠ iter k 39967909793 ∧
    iter k 8884612882 ≠ iter k 79961515937 ∧
    iter k 17762643730 ≠ iter k 159863793569 ∧
    iter k 142102261522 ≠ iter k 1278920353697 ∧
    iter k 491286112268050 ≠ iter k 4421575010412449 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1882
