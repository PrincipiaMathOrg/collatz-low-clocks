set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2361.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2361, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2361 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2361.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2361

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










/-- Cell 0 at j = 2361: u = 0 + 2361*2 = 4722, B = 2719954, arrivals 150/131. -/
theorem cell0_arrivals :
    iter 150 2719954 = 1 ∧ iter 131 24479585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2719954 ↔ P 24479585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2719954 ≠ iter k 24479585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2361: u = 1 + 2361*4 = 9445, B = 5440402, arrivals 151/97. -/
theorem cell1_arrivals :
    iter 151 5440402 = 1 ∧ iter 97 48963617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5440402 ↔ P 48963617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 5440402 = iter 150 48963617 := by
  decide +kernel
/-- Cell 2 at j = 2361: u = 7 + 2361*8 = 18895, B = 10883602, arrivals 125/160. -/
theorem cell2_arrivals :
    iter 125 10883602 = 1 ∧ iter 160 97952417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10883602 ↔ P 97952417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10883602 ≠ iter k 97952417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2361: u = 11 + 2361*16 = 37787, B = 21765394, arrivals 161/172. -/
theorem cell3_arrivals :
    iter 161 21765394 = 1 ∧ iter 172 195888545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21765394 ↔ P 195888545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21765394 ≠ iter k 195888545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2361: u = 19 + 2361*32 = 75571, B = 43528978, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 43528978 = 1 ∧ iter 135 391760801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43528978 ↔ P 391760801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 5889692. -/
theorem cell4_meet : iter 33 43528978 = iter 33 391760801 := by
  decide +kernel
/-- Cell 5 at j = 2361: u = 3 + 2361*64 = 151107, B = 87037714, arrivals 155/239. -/
theorem cell5_arrivals :
    iter 155 87037714 = 1 ∧ iter 239 783339425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87037714 ↔ P 783339425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 238, value 2. -/
theorem cell5_meet : iter 238 87037714 = iter 238 783339425 := by
  decide +kernel
/-- Cell 6 at j = 2361: u = 99 + 2361*128 = 302307, B = 174128914, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 174128914 = 1 ∧ iter 137 1567160225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174128914 ↔ P 1567160225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 19611623. -/
theorem cell6_meet : iter 19 174128914 = iter 19 1567160225 := by
  decide +kernel
/-- Cell 7 at j = 2361: u = 35 + 2361*256 = 604451, B = 348163858, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 348163858 = 1 ∧ iter 157 3133474721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348163858 ↔ P 3133474721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 52283549. -/
theorem cell7_meet : iter 17 348163858 = iter 17 3133474721 := by
  decide +kernel
/-- Cell 8 at j = 2361: u = 419 + 2361*512 = 1209251, B = 696528658, arrivals 93/82. -/
theorem cell8_arrivals :
    iter 93 696528658 = 1 ∧ iter 82 6268757921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696528658 ↔ P 6268757921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 696528658 ≠ iter k 6268757921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2361: u = 675 + 2361*1024 = 2418339, B = 1392963346, arrivals 167/178. -/
theorem cell9_arrivals :
    iter 167 1392963346 = 1 ∧ iter 178 12536670113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1392963346 ↔ P 12536670113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1392963346 ≠ iter k 12536670113 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2361: u = 163 + 2361*2048 = 4835491, B = 2785242898, arrivals 87/141. -/
theorem cell10_arrivals :
    iter 87 2785242898 = 1 ∧ iter 141 25067186081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2785242898 ↔ P 25067186081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 2. -/
theorem cell10_meet : iter 140 2785242898 = iter 140 25067186081 := by
  decide +kernel
/-- Cell 11 at j = 2361: u = 1187 + 2361*4096 = 9671843, B = 5570981650, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 5570981650 = 1 ∧ iter 142 50138834849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5570981650 ↔ P 50138834849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 124, value 101. -/
theorem cell11_meet : iter 124 5570981650 = iter 124 50138834849 := by
  decide +kernel
/-- Cell 12 at j = 2361: u = 7331 + 2361*8192 = 19348643, B = 11144818450, arrivals 143/170. -/
theorem cell12_arrivals :
    iter 143 11144818450 = 1 ∧ iter 170 100303366049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11144818450 ↔ P 100303366049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11144818450 ≠ iter k 100303366049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2361: u = 3235 + 2361*16384 = 38685859, B = 22283054866, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 22283054866 = 1 ∧ iter 144 200547493793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22283054866 ↔ P 200547493793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 7452875. -/
theorem cell13_meet : iter 48 22283054866 = iter 48 200547493793 := by
  decide +kernel
/-- Cell 14 at j = 2361: u = 11427 + 2361*32768 = 77376675, B = 44568964882, arrivals 164/229. -/
theorem cell14_arrivals :
    iter 164 44568964882 = 1 ∧ iter 229 401120683937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44568964882 ↔ P 401120683937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44568964882 ≠ iter k 401120683937 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2361: u = 27811 + 2361*131072 = 309488803, B = 178265550610, arrivals 101/101. -/
theorem cell16_arrivals :
    iter 101 178265550610 = 1 ∧ iter 101 1604389955489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178265550610 ↔ P 1604389955489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 15703274. -/
theorem cell16_meet : iter 42 178265550610 = iter 42 1604389955489 := by
  decide +kernel
/-- Cell 17 at j = 2361: u = 224419 + 2361*262144 = 619146403, B = 356628328210, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 356628328210 = 1 ∧ iter 175 3209654953889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356628328210 ↔ P 3209654953889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 126, value 43193. -/
theorem cell17_meet : iter 126 356628328210 = iter 126 3209654953889 := by
  decide +kernel
/-- Cell 18 at j = 2361: u = 93347 + 2361*524288 = 1237937315, B = 713051893522, arrivals 149/233. -/
theorem cell18_arrivals :
    iter 149 713051893522 = 1 ∧ iter 233 6417467041697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713051893522 ↔ P 6417467041697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 713051893522 = iter 232 6417467041697 := by
  decide +kernel
/-- Cell 28 at j = 2361: u = 409824419 + 2361*452984832 = 1069907012771, B = 616266439356178, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 616266439356178 = 1 ∧ iter 181 5546397954205601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616266439356178 ↔ P 5546397954205601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 146, value 641. -/
theorem cell28_meet : iter 146 616266439356178 = iter 146 5546397954205601 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2361: [0, 2, 3, 8, 9, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2719954 ≠ iter k 24479585 ∧
    iter k 10883602 ≠ iter k 97952417 ∧
    iter k 21765394 ≠ iter k 195888545 ∧
    iter k 696528658 ≠ iter k 6268757921 ∧
    iter k 1392963346 ≠ iter k 12536670113 ∧
    iter k 11144818450 ≠ iter k 100303366049 ∧
    iter k 44568964882 ≠ iter k 401120683937 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2361
