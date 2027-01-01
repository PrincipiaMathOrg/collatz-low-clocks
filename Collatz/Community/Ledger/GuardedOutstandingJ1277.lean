set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1277.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1277, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1277 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1277.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1277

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










/-- Cell 0 at j = 1277: u = 0 + 1277*2 = 2554, B = 1471186, arrivals 100/165. -/
theorem cell0_arrivals :
    iter 100 1471186 = 1 ∧ iter 165 13240673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1471186 ↔ P 13240673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1471186 ≠ iter k 13240673 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1277: u = 1 + 1277*4 = 5109, B = 2942866, arrivals 128/131. -/
theorem cell1_arrivals :
    iter 128 2942866 = 1 ∧ iter 131 26485793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2942866 ↔ P 26485793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2942866 ≠ iter k 26485793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1277: u = 7 + 1277*8 = 10223, B = 5888530, arrivals 186/121. -/
theorem cell2_arrivals :
    iter 186 5888530 = 1 ∧ iter 121 52996769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5888530 ↔ P 52996769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5888530 ≠ iter k 52996769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1277: u = 11 + 1277*16 = 20443, B = 11775250, arrivals 160/141. -/
theorem cell3_arrivals :
    iter 160 11775250 = 1 ∧ iter 141 105977249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11775250 ↔ P 105977249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11775250 ≠ iter k 105977249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1277: u = 19 + 1277*32 = 40883, B = 23548690, arrivals 115/131. -/
theorem cell4_arrivals :
    iter 115 23548690 = 1 ∧ iter 131 211938209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23548690 ↔ P 211938209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 23548690 = iter 130 211938209 := by
  decide +kernel
/-- Cell 5 at j = 1277: u = 3 + 1277*64 = 81731, B = 47077138, arrivals 181/132. -/
theorem cell5_arrivals :
    iter 181 47077138 = 1 ∧ iter 132 423694241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47077138 ↔ P 423694241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 47077138 ≠ iter k 423694241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1277: u = 99 + 1277*128 = 163555, B = 94207762, arrivals 71/247. -/
theorem cell6_arrivals :
    iter 71 94207762 = 1 ∧ iter 247 847869857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94207762 ↔ P 847869857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 246, value 2. -/
theorem cell6_meet : iter 246 94207762 = iter 246 847869857 := by
  decide +kernel
/-- Cell 7 at j = 1277: u = 35 + 1277*256 = 326947, B = 188321554, arrivals 134/126. -/
theorem cell7_arrivals :
    iter 134 188321554 = 1 ∧ iter 126 1694893985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188321554 ↔ P 1694893985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 133, value 2. -/
theorem cell7_meet : iter 133 188321554 = iter 133 1694893985 := by
  decide +kernel
/-- Cell 8 at j = 1277: u = 419 + 1277*512 = 654243, B = 376844050, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 376844050 = 1 ∧ iter 165 3391596449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376844050 ↔ P 3391596449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 5968523. -/
theorem cell8_meet : iter 25 376844050 = iter 25 3391596449 := by
  decide +kernel
/-- Cell 9 at j = 1277: u = 675 + 1277*1024 = 1308323, B = 753594130, arrivals 120/212. -/
theorem cell9_arrivals :
    iter 120 753594130 = 1 ∧ iter 212 6782347169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753594130 ↔ P 6782347169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 753594130 = iter 211 6782347169 := by
  decide +kernel
/-- Cell 10 at j = 1277: u = 163 + 1277*2048 = 2615459, B = 1506504466, arrivals 75/129. -/
theorem cell10_arrivals :
    iter 75 1506504466 = 1 ∧ iter 129 13558540193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1506504466 ↔ P 13558540193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 1506504466 = iter 128 13558540193 := by
  decide +kernel
/-- Cell 11 at j = 1277: u = 1187 + 1277*4096 = 5231779, B = 3013504786, arrivals 138/141. -/
theorem cell11_arrivals :
    iter 138 3013504786 = 1 ∧ iter 141 27121543073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3013504786 ↔ P 27121543073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3013504786 ≠ iter k 27121543073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1277: u = 7331 + 1277*8192 = 10468515, B = 6029864722, arrivals 196/169. -/
theorem cell12_arrivals :
    iter 196 6029864722 = 1 ∧ iter 169 54268782497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6029864722 ↔ P 54268782497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6029864722 ≠ iter k 54268782497 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1277: u = 3235 + 1277*16384 = 20925603, B = 12053147410, arrivals 132/113. -/
theorem cell13_arrivals :
    iter 132 12053147410 = 1 ∧ iter 113 108478326689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12053147410 ↔ P 108478326689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12053147410 ≠ iter k 108478326689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1277: u = 11427 + 1277*32768 = 41856163, B = 24109149970, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 24109149970 = 1 ∧ iter 190 216982349729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24109149970 ↔ P 216982349729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 241636265. -/
theorem cell14_meet : iter 32 24109149970 = iter 32 216982349729 := by
  decide +kernel
/-- Cell 16 at j = 1277: u = 27811 + 1277*131072 = 167406755, B = 96426290962, arrivals 257/181. -/
theorem cell16_arrivals :
    iter 257 96426290962 = 1 ∧ iter 181 867836618657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96426290962 ↔ P 867836618657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 256, value 2. -/
theorem cell16_meet : iter 256 96426290962 = iter 256 867836618657 := by
  decide +kernel
/-- Cell 17 at j = 1277: u = 224419 + 1277*262144 = 334982307, B = 192949808914, arrivals 82/258. -/
theorem cell17_arrivals :
    iter 82 192949808914 = 1 ∧ iter 258 1736548280225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192949808914 ↔ P 1736548280225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 192949808914 = iter 257 1736548280225 := by
  decide +kernel
/-- Cell 18 at j = 1277: u = 93347 + 1277*524288 = 669609123, B = 385694854930, arrivals 118/145. -/
theorem cell18_arrivals :
    iter 118 385694854930 = 1 ∧ iter 145 3471253694369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385694854930 ↔ P 3471253694369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 385694854930 ≠ iter k 3471253694369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1277: u = 409824419 + 1277*452984832 = 578871454883, B = 333429958012690, arrivals 180/329. -/
theorem cell28_arrivals :
    iter 180 333429958012690 = 1 ∧ iter 329 3000869622114209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333429958012690 ↔ P 3000869622114209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 333429958012690 ≠ iter k 3000869622114209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1277: [0, 1, 2, 3, 5, 11, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1471186 ≠ iter k 13240673 ∧
    iter k 2942866 ≠ iter k 26485793 ∧
    iter k 5888530 ≠ iter k 52996769 ∧
    iter k 11775250 ≠ iter k 105977249 ∧
    iter k 47077138 ≠ iter k 423694241 ∧
    iter k 3013504786 ≠ iter k 27121543073 ∧
    iter k 6029864722 ≠ iter k 54268782497 ∧
    iter k 12053147410 ≠ iter k 108478326689 ∧
    iter k 385694854930 ≠ iter k 3471253694369 ∧
    iter k 333429958012690 ≠ iter k 3000869622114209 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1277
