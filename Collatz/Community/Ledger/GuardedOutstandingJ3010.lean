set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3010.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3010, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3010 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3010.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3010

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










/-- Cell 0 at j = 3010: u = 0 + 3010*2 = 6020, B = 3467602, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3467602 = 1 ∧ iter 106 31208417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3467602 ↔ P 31208417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 8930. -/
theorem cell0_meet : iter 72 3467602 = iter 72 31208417 := by
  decide +kernel
/-- Cell 1 at j = 3010: u = 1 + 3010*4 = 12041, B = 6935698, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 6935698 = 1 ∧ iter 121 62421281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6935698 ↔ P 62421281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 347177. -/
theorem cell1_meet : iter 17 6935698 = iter 17 62421281 := by
  decide +kernel
/-- Cell 2 at j = 3010: u = 7 + 3010*8 = 24087, B = 13874194, arrivals 138/211. -/
theorem cell2_arrivals :
    iter 138 13874194 = 1 ∧ iter 211 124867745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13874194 ↔ P 124867745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13874194 ≠ iter k 124867745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3010: u = 11 + 3010*16 = 48171, B = 27746578, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 27746578 = 1 ∧ iter 120 249719201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27746578 ↔ P 249719201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 41762. -/
theorem cell3_meet : iter 49 27746578 = iter 49 249719201 := by
  decide +kernel
/-- Cell 4 at j = 3010: u = 19 + 3010*32 = 96339, B = 55491346, arrivals 91/140. -/
theorem cell4_arrivals :
    iter 91 55491346 = 1 ∧ iter 140 499422113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55491346 ↔ P 499422113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55491346 ≠ iter k 499422113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3010: u = 3 + 3010*64 = 192643, B = 110962450, arrivals 149/76. -/
theorem cell5_arrivals :
    iter 149 110962450 = 1 ∧ iter 76 998662049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110962450 ↔ P 998662049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 110962450 ≠ iter k 998662049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3010: u = 99 + 3010*128 = 385379, B = 221978386, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 221978386 = 1 ∧ iter 112 1997805473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221978386 ↔ P 1997805473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 69, value 169328. -/
theorem cell6_meet : iter 69 221978386 = iter 69 1997805473 := by
  decide +kernel
/-- Cell 7 at j = 3010: u = 35 + 3010*256 = 770595, B = 443862802, arrivals 143/227. -/
theorem cell7_arrivals :
    iter 143 443862802 = 1 ∧ iter 227 3994765217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443862802 ↔ P 3994765217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 226, value 2. -/
theorem cell7_meet : iter 226 443862802 = iter 226 3994765217 := by
  decide +kernel
/-- Cell 8 at j = 3010: u = 419 + 3010*512 = 1541539, B = 887926546, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 887926546 = 1 ∧ iter 144 7991338913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887926546 ↔ P 7991338913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 4449665. -/
theorem cell8_meet : iter 33 887926546 = iter 33 7991338913 := by
  decide +kernel
/-- Cell 9 at j = 3010: u = 675 + 3010*1024 = 3082915, B = 1775759122, arrivals 115/96. -/
theorem cell9_arrivals :
    iter 115 1775759122 = 1 ∧ iter 96 15981832097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1775759122 ↔ P 15981832097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1775759122 ≠ iter k 15981832097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3010: u = 163 + 3010*2048 = 6164643, B = 3550834450, arrivals 78/116. -/
theorem cell10_arrivals :
    iter 78 3550834450 = 1 ∧ iter 116 31957510049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3550834450 ↔ P 31957510049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 115, value 2. -/
theorem cell10_meet : iter 115 3550834450 = iter 115 31957510049 := by
  decide +kernel
/-- Cell 11 at j = 3010: u = 1187 + 3010*4096 = 12330147, B = 7102164754, arrivals 155/136. -/
theorem cell11_arrivals :
    iter 155 7102164754 = 1 ∧ iter 136 63919482785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7102164754 ↔ P 63919482785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7102164754 ≠ iter k 63919482785 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3010: u = 7331 + 3010*8192 = 24665251, B = 14207184658, arrivals 132/148. -/
theorem cell12_arrivals :
    iter 132 14207184658 = 1 ∧ iter 148 127864661921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14207184658 ↔ P 127864661921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 14207184658 = iter 147 127864661921 := by
  decide +kernel
/-- Cell 13 at j = 3010: u = 3235 + 3010*16384 = 49319075, B = 28407787282, arrivals 133/241. -/
theorem cell13_arrivals :
    iter 133 28407787282 = 1 ∧ iter 241 255670085537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28407787282 ↔ P 255670085537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 240, value 2. -/
theorem cell13_meet : iter 240 28407787282 = iter 240 255670085537 := by
  decide +kernel
/-- Cell 14 at j = 3010: u = 11427 + 3010*32768 = 98643107, B = 56818429714, arrivals 150/134. -/
theorem cell14_arrivals :
    iter 150 56818429714 = 1 ∧ iter 134 511365867425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56818429714 ↔ P 511365867425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 56818429714 = iter 149 511365867425 := by
  decide +kernel
/-- Cell 16 at j = 3010: u = 27811 + 3010*131072 = 394554531, B = 227263409938, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 227263409938 = 1 ∧ iter 152 2045370689441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227263409938 ↔ P 2045370689441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 83, value 31745. -/
theorem cell16_meet : iter 83 227263409938 = iter 83 2045370689441 := by
  decide +kernel
/-- Cell 17 at j = 3010: u = 224419 + 3010*262144 = 789277859, B = 454624046866, arrivals 153/226. -/
theorem cell17_arrivals :
    iter 153 454624046866 = 1 ∧ iter 226 4091616421793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454624046866 ↔ P 4091616421793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 454624046866 ≠ iter k 4091616421793 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3010: u = 93347 + 3010*524288 = 1578200227, B = 909043330834, arrivals 238/238. -/
theorem cell18_arrivals :
    iter 238 909043330834 = 1 ∧ iter 238 8181389977505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909043330834 ↔ P 8181389977505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 540519200. -/
theorem cell18_meet : iter 44 909043330834 = iter 44 8181389977505 := by
  decide +kernel
/-- Cell 28 at j = 3010: u = 409824419 + 3010*452984832 = 1363894168739, B = 785603041193746, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 785603041193746 = 1 ∧ iter 240 7070427370743713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785603041193746 ↔ P 7070427370743713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 233560663454. -/
theorem cell28_meet : iter 45 785603041193746 = iter 45 7070427370743713 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3010: [2, 4, 5, 9, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13874194 ≠ iter k 124867745 ∧
    iter k 55491346 ≠ iter k 499422113 ∧
    iter k 110962450 ≠ iter k 998662049 ∧
    iter k 1775759122 ≠ iter k 15981832097 ∧
    iter k 7102164754 ≠ iter k 63919482785 ∧
    iter k 454624046866 ≠ iter k 4091616421793 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3010
