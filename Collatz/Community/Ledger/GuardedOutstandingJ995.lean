set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 995.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 995, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 995 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 995.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ995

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










/-- Cell 0 at j = 995: u = 0 + 995*2 = 1990, B = 1146322, arrivals 144/144. -/
theorem cell0_arrivals :
    iter 144 1146322 = 1 ∧ iter 144 10316897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146322 ↔ P 10316897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 20. -/
theorem cell0_meet : iter 138 1146322 = iter 138 10316897 := by
  decide +kernel
/-- Cell 1 at j = 995: u = 1 + 995*4 = 3981, B = 2293138, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 2293138 = 1 ∧ iter 72 20638241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2293138 ↔ P 20638241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 64568. -/
theorem cell1_meet : iter 21 2293138 = iter 21 20638241 := by
  decide +kernel
/-- Cell 2 at j = 995: u = 7 + 995*8 = 7967, B = 4589074, arrivals 89/138. -/
theorem cell2_arrivals :
    iter 89 4589074 = 1 ∧ iter 138 41301665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4589074 ↔ P 41301665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4589074 ≠ iter k 41301665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 995: u = 11 + 995*16 = 15931, B = 9176338, arrivals 231/128. -/
theorem cell3_arrivals :
    iter 231 9176338 = 1 ∧ iter 128 82587041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9176338 ↔ P 82587041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9176338 ≠ iter k 82587041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 995: u = 19 + 995*32 = 31859, B = 18350866, arrivals 167/167. -/
theorem cell4_arrivals :
    iter 167 18350866 = 1 ∧ iter 167 165157793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18350866 ↔ P 165157793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 81, value 2492. -/
theorem cell4_meet : iter 81 18350866 = iter 81 165157793 := by
  decide +kernel
/-- Cell 5 at j = 995: u = 3 + 995*64 = 63683, B = 36681490, arrivals 76/130. -/
theorem cell5_arrivals :
    iter 76 36681490 = 1 ∧ iter 130 330133409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36681490 ↔ P 330133409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 36681490 = iter 129 330133409 := by
  decide +kernel
/-- Cell 6 at j = 995: u = 99 + 995*128 = 127459, B = 73416466, arrivals 158/93. -/
theorem cell6_arrivals :
    iter 158 73416466 = 1 ∧ iter 93 660748193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73416466 ↔ P 660748193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 73416466 ≠ iter k 660748193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 995: u = 35 + 995*256 = 254755, B = 146738962, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 146738962 = 1 ∧ iter 151 1320650657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146738962 ↔ P 1320650657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 7843763. -/
theorem cell7_meet : iter 28 146738962 = iter 28 1320650657 := by
  decide +kernel
/-- Cell 8 at j = 995: u = 419 + 995*512 = 509859, B = 293678866, arrivals 95/133. -/
theorem cell8_arrivals :
    iter 95 293678866 = 1 ∧ iter 133 2643109793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293678866 ↔ P 2643109793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 293678866 = iter 132 2643109793 := by
  decide +kernel
/-- Cell 9 at j = 995: u = 675 + 995*1024 = 1019555, B = 587263762, arrivals 153/134. -/
theorem cell9_arrivals :
    iter 153 587263762 = 1 ∧ iter 134 5285373857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587263762 ↔ P 5285373857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 587263762 ≠ iter k 5285373857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 995: u = 163 + 995*2048 = 2037923, B = 1173843730, arrivals 135/200. -/
theorem cell10_arrivals :
    iter 135 1173843730 = 1 ∧ iter 200 10564593569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173843730 ↔ P 10564593569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1173843730 ≠ iter k 10564593569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 995: u = 1187 + 995*4096 = 4076707, B = 2348183314, arrivals 101/155. -/
theorem cell11_arrivals :
    iter 101 2348183314 = 1 ∧ iter 155 21133649825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2348183314 ↔ P 21133649825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 2348183314 = iter 154 21133649825 := by
  decide +kernel
/-- Cell 12 at j = 995: u = 7331 + 995*8192 = 8158371, B = 4699221778, arrivals 137/156. -/
theorem cell12_arrivals :
    iter 137 4699221778 = 1 ∧ iter 156 42292996001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4699221778 ↔ P 42292996001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4699221778 ≠ iter k 42292996001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 995: u = 3235 + 995*16384 = 16305315, B = 9391861522, arrivals 100/203. -/
theorem cell13_arrivals :
    iter 100 9391861522 = 1 ∧ iter 203 84526753697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9391861522 ↔ P 84526753697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9391861522 ≠ iter k 84526753697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 995: u = 11427 + 995*32768 = 32615587, B = 18786578194, arrivals 364/158. -/
theorem cell14_arrivals :
    iter 364 18786578194 = 1 ∧ iter 158 169079203745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18786578194 ↔ P 169079203745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 363, value 2. -/
theorem cell14_meet : iter 363 18786578194 = iter 363 169079203745 := by
  decide +kernel
/-- Cell 16 at j = 995: u = 27811 + 995*131072 = 130444451, B = 75136003858, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 75136003858 = 1 ∧ iter 141 676224034721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75136003858 ↔ P 676224034721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 223128236. -/
theorem cell16_meet : iter 29 75136003858 = iter 29 676224034721 := by
  decide +kernel
/-- Cell 17 at j = 995: u = 224419 + 995*262144 = 261057699, B = 150369234706, arrivals 161/161. -/
theorem cell17_arrivals :
    iter 161 150369234706 = 1 ∧ iter 161 1353323112353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150369234706 ↔ P 1353323112353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 92, value 807419. -/
theorem cell17_meet : iter 92 150369234706 = iter 92 1353323112353 := by
  decide +kernel
/-- Cell 18 at j = 995: u = 93347 + 995*524288 = 521759907, B = 300533706514, arrivals 78/143. -/
theorem cell18_arrivals :
    iter 78 300533706514 = 1 ∧ iter 143 2704803358625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300533706514 ↔ P 2704803358625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 300533706514 ≠ iter k 2704803358625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 995: u = 409824419 + 995*452984832 = 451129732259, B = 259850725781266, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 259850725781266 = 1 ∧ iter 251 2338656532031393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259850725781266 ↔ P 2338656532031393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 214836509. -/
theorem cell28_meet : iter 63 259850725781266 = iter 63 2338656532031393 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 995: [2, 3, 6, 9, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4589074 ≠ iter k 41301665 ∧
    iter k 9176338 ≠ iter k 82587041 ∧
    iter k 73416466 ≠ iter k 660748193 ∧
    iter k 587263762 ≠ iter k 5285373857 ∧
    iter k 1173843730 ≠ iter k 10564593569 ∧
    iter k 4699221778 ≠ iter k 42292996001 ∧
    iter k 9391861522 ≠ iter k 84526753697 ∧
    iter k 300533706514 ≠ iter k 2704803358625 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ995
