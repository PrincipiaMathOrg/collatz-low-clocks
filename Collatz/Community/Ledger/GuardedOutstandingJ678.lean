set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 678.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 678, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 678 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 678.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ678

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










/-- Cell 0 at j = 678: u = 0 + 678*2 = 1356, B = 781138, arrivals 118/191. -/
theorem cell0_arrivals :
    iter 118 781138 = 1 ∧ iter 191 7030241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781138 ↔ P 7030241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 781138 ≠ iter k 7030241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 678: u = 1 + 678*4 = 2713, B = 1562770, arrivals 54/54. -/
theorem cell1_arrivals :
    iter 54 1562770 = 1 ∧ iter 54 14064929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1562770 ↔ P 14064929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 24752. -/
theorem cell1_meet : iter 25 1562770 = iter 25 14064929 := by
  decide +kernel
/-- Cell 2 at j = 678: u = 7 + 678*8 = 5431, B = 3128338, arrivals 147/74. -/
theorem cell2_arrivals :
    iter 147 3128338 = 1 ∧ iter 74 28155041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3128338 ↔ P 28155041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3128338 ≠ iter k 28155041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 678: u = 11 + 678*16 = 10859, B = 6254866, arrivals 75/148. -/
theorem cell3_arrivals :
    iter 75 6254866 = 1 ∧ iter 148 56293793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6254866 ↔ P 56293793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6254866 ≠ iter k 56293793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 678: u = 19 + 678*32 = 21715, B = 12507922, arrivals 138/130. -/
theorem cell4_arrivals :
    iter 138 12507922 = 1 ∧ iter 130 112571297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12507922 ↔ P 112571297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 12507922 = iter 137 112571297 := by
  decide +kernel
/-- Cell 5 at j = 678: u = 3 + 678*64 = 43395, B = 24995602, arrivals 139/207. -/
theorem cell5_arrivals :
    iter 139 24995602 = 1 ∧ iter 207 224960417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24995602 ↔ P 224960417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 206, value 2. -/
theorem cell5_meet : iter 206 24995602 = iter 206 224960417 := by
  decide +kernel
/-- Cell 6 at j = 678: u = 99 + 678*128 = 86883, B = 50044690, arrivals 78/124. -/
theorem cell6_arrivals :
    iter 78 50044690 = 1 ∧ iter 124 450402209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50044690 ↔ P 450402209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 50044690 = iter 123 450402209 := by
  decide +kernel
/-- Cell 7 at j = 678: u = 35 + 678*256 = 173603, B = 99995410, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 99995410 = 1 ∧ iter 125 899958689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99995410 ↔ P 899958689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 53, value 9407. -/
theorem cell7_meet : iter 53 99995410 = iter 53 899958689 := by
  decide +kernel
/-- Cell 8 at j = 678: u = 419 + 678*512 = 347555, B = 200191762, arrivals 110/142. -/
theorem cell8_arrivals :
    iter 110 200191762 = 1 ∧ iter 142 1801725857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200191762 ↔ P 1801725857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 200191762 = iter 141 1801725857 := by
  decide +kernel
/-- Cell 9 at j = 678: u = 675 + 678*1024 = 694947, B = 400289554, arrivals 211/211. -/
theorem cell9_arrivals :
    iter 211 400289554 = 1 ∧ iter 211 3602605985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400289554 ↔ P 3602605985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 92, value 58034. -/
theorem cell9_meet : iter 92 400289554 = iter 92 3602605985 := by
  decide +kernel
/-- Cell 10 at j = 678: u = 163 + 678*2048 = 1388707, B = 799895314, arrivals 239/98. -/
theorem cell10_arrivals :
    iter 239 799895314 = 1 ∧ iter 98 7199057825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799895314 ↔ P 7199057825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 799895314 ≠ iter k 7199057825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 678: u = 1187 + 678*4096 = 2778275, B = 1600286482, arrivals 148/148. -/
theorem cell11_arrivals :
    iter 148 1600286482 = 1 ∧ iter 148 14402578337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1600286482 ↔ P 14402578337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 91, value 464015. -/
theorem cell11_meet : iter 91 1600286482 = iter 91 14402578337 := by
  decide +kernel
/-- Cell 12 at j = 678: u = 7331 + 678*8192 = 5561507, B = 3203428114, arrivals 138/146. -/
theorem cell12_arrivals :
    iter 138 3203428114 = 1 ∧ iter 146 28830853025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3203428114 ↔ P 28830853025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 3203428114 = iter 145 28830853025 := by
  decide +kernel
/-- Cell 13 at j = 678: u = 3235 + 678*16384 = 11111587, B = 6400274194, arrivals 101/242. -/
theorem cell13_arrivals :
    iter 101 6400274194 = 1 ∧ iter 242 57602467745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6400274194 ↔ P 57602467745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6400274194 ≠ iter k 57602467745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 678: u = 11427 + 678*32768 = 22228131, B = 12803403538, arrivals 224/178. -/
theorem cell14_arrivals :
    iter 224 12803403538 = 1 ∧ iter 178 115230631841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12803403538 ↔ P 115230631841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 223, value 2. -/
theorem cell14_meet : iter 223 12803403538 = iter 223 115230631841 := by
  decide +kernel
/-- Cell 16 at j = 678: u = 27811 + 678*131072 = 88894627, B = 51203305234, arrivals 150/207. -/
theorem cell16_arrivals :
    iter 150 51203305234 = 1 ∧ iter 207 460829747105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51203305234 ↔ P 460829747105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 51203305234 ≠ iter k 460829747105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 678: u = 224419 + 678*262144 = 177958051, B = 102503837458, arrivals 105/219. -/
theorem cell17_arrivals :
    iter 105 102503837458 = 1 ∧ iter 219 922534537121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102503837458 ↔ P 922534537121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 218, value 2. -/
theorem cell17_meet : iter 218 102503837458 = iter 218 922534537121 := by
  decide +kernel
/-- Cell 18 at j = 678: u = 93347 + 678*524288 = 355560611, B = 204802912018, arrivals 87/152. -/
theorem cell18_arrivals :
    iter 87 204802912018 = 1 ∧ iter 152 1843226208161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204802912018 ↔ P 1843226208161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 204802912018 ≠ iter k 1843226208161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 678: u = 409824419 + 678*452984832 = 307533540515, B = 177139319336722, arrivals 233/279. -/
theorem cell28_arrivals :
    iter 233 177139319336722 = 1 ∧ iter 279 1594253874030497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177139319336722 ↔ P 1594253874030497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 278, value 2. -/
theorem cell28_meet : iter 278 177139319336722 = iter 278 1594253874030497 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 678: [0, 2, 3, 10, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 781138 ≠ iter k 7030241 ∧
    iter k 3128338 ≠ iter k 28155041 ∧
    iter k 6254866 ≠ iter k 56293793 ∧
    iter k 799895314 ≠ iter k 7199057825 ∧
    iter k 6400274194 ≠ iter k 57602467745 ∧
    iter k 51203305234 ≠ iter k 460829747105 ∧
    iter k 204802912018 ≠ iter k 1843226208161 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ678
