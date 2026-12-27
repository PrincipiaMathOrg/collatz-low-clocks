set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2919.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2919, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2919 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2919.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2919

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










/-- Cell 0 at j = 2919: u = 0 + 2919*2 = 5838, B = 3362770, arrivals 163/163. -/
theorem cell0_arrivals :
    iter 163 3362770 = 1 ∧ iter 163 30264929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3362770 ↔ P 30264929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 568109. -/
theorem cell0_meet : iter 20 3362770 = iter 20 30264929 := by
  decide +kernel
/-- Cell 1 at j = 2919: u = 1 + 2919*4 = 11677, B = 6726034, arrivals 91/164. -/
theorem cell1_arrivals :
    iter 91 6726034 = 1 ∧ iter 164 60534305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6726034 ↔ P 60534305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6726034 ≠ iter k 60534305 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2919: u = 7 + 2919*8 = 23359, B = 13454866, arrivals 138/203. -/
theorem cell2_arrivals :
    iter 138 13454866 = 1 ∧ iter 203 121093793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13454866 ↔ P 121093793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13454866 ≠ iter k 121093793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2919: u = 11 + 2919*16 = 46715, B = 26907922, arrivals 204/139. -/
theorem cell3_arrivals :
    iter 204 26907922 = 1 ∧ iter 139 242171297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26907922 ↔ P 242171297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26907922 ≠ iter k 242171297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2919: u = 19 + 2919*32 = 93427, B = 53814034, arrivals 140/110. -/
theorem cell4_arrivals :
    iter 140 53814034 = 1 ∧ iter 110 484326305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53814034 ↔ P 484326305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 53814034 = iter 139 484326305 := by
  decide +kernel
/-- Cell 5 at j = 2919: u = 3 + 2919*64 = 186819, B = 107607826, arrivals 168/263. -/
theorem cell5_arrivals :
    iter 168 107607826 = 1 ∧ iter 263 968470433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107607826 ↔ P 968470433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 107607826 ≠ iter k 968470433 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2919: u = 99 + 2919*128 = 373731, B = 215269138, arrivals 234/142. -/
theorem cell6_arrivals :
    iter 234 215269138 = 1 ∧ iter 142 1937422241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215269138 ↔ P 1937422241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 233, value 2. -/
theorem cell6_meet : iter 233 215269138 = iter 233 1937422241 := by
  decide +kernel
/-- Cell 7 at j = 2919: u = 35 + 2919*256 = 747299, B = 430444306, arrivals 170/105. -/
theorem cell7_arrivals :
    iter 170 430444306 = 1 ∧ iter 105 3873998753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430444306 ↔ P 3873998753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 430444306 ≠ iter k 3873998753 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2919: u = 419 + 2919*512 = 1494947, B = 861089554, arrivals 190/171. -/
theorem cell8_arrivals :
    iter 190 861089554 = 1 ∧ iter 171 7749805985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861089554 ↔ P 7749805985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 861089554 ≠ iter k 7749805985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2919: u = 675 + 2919*1024 = 2989731, B = 1722085138, arrivals 145/210. -/
theorem cell9_arrivals :
    iter 145 1722085138 = 1 ∧ iter 210 15498766241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1722085138 ↔ P 15498766241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1722085138 ≠ iter k 15498766241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2919: u = 163 + 2919*2048 = 5978275, B = 3443486482, arrivals 173/89. -/
theorem cell10_arrivals :
    iter 173 3443486482 = 1 ∧ iter 89 30991378337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3443486482 ↔ P 30991378337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3443486482 = iter 172 30991378337 := by
  decide +kernel
/-- Cell 11 at j = 2919: u = 1187 + 2919*4096 = 11957411, B = 6887468818, arrivals 212/120. -/
theorem cell11_arrivals :
    iter 212 6887468818 = 1 ∧ iter 120 61987219361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6887468818 ↔ P 61987219361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 6887468818 = iter 211 61987219361 := by
  decide +kernel
/-- Cell 12 at j = 2919: u = 7331 + 2919*8192 = 23919779, B = 13777792786, arrivals 175/194. -/
theorem cell12_arrivals :
    iter 175 13777792786 = 1 ∧ iter 194 124000135073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13777792786 ↔ P 124000135073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13777792786 ≠ iter k 124000135073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2919: u = 3235 + 2919*16384 = 47828131, B = 27549003538, arrivals 176/171. -/
theorem cell13_arrivals :
    iter 176 27549003538 = 1 ∧ iter 171 247941031841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27549003538 ↔ P 247941031841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27549003538 ≠ iter k 247941031841 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2919: u = 11427 + 2919*32768 = 95661219, B = 55100862226, arrivals 177/158. -/
theorem cell14_arrivals :
    iter 177 55100862226 = 1 ∧ iter 158 495907760033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55100862226 ↔ P 495907760033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55100862226 ≠ iter k 495907760033 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2919: u = 27811 + 2919*131072 = 382626979, B = 220393139986, arrivals 179/114. -/
theorem cell16_arrivals :
    iter 179 220393139986 = 1 ∧ iter 114 1983538259873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220393139986 ↔ P 1983538259873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 220393139986 ≠ iter k 1983538259873 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2919: u = 224419 + 2919*262144 = 765422755, B = 440883506962, arrivals 153/218. -/
theorem cell17_arrivals :
    iter 153 440883506962 = 1 ∧ iter 218 3967951562657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440883506962 ↔ P 3967951562657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 440883506962 ≠ iter k 3967951562657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2919: u = 93347 + 2919*524288 = 1530490019, B = 881562251026, arrivals 192/116. -/
theorem cell18_arrivals :
    iter 192 881562251026 = 1 ∧ iter 116 7934060259233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881562251026 ↔ P 7934060259233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 881562251026 = iter 191 7934060259233 := by
  decide +kernel
/-- Cell 28 at j = 2919: u = 409824419 + 2919*452984832 = 1322672549027, B = 761859388239634, arrivals 224/181. -/
theorem cell28_arrivals :
    iter 224 761859388239634 = 1 ∧ iter 181 6856734494156705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761859388239634 ↔ P 6856734494156705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 761859388239634 ≠ iter k 6856734494156705 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 2919: [1, 2, 3, 5, 7, 8, 9, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6726034 ≠ iter k 60534305 ∧
    iter k 13454866 ≠ iter k 121093793 ∧
    iter k 26907922 ≠ iter k 242171297 ∧
    iter k 107607826 ≠ iter k 968470433 ∧
    iter k 430444306 ≠ iter k 3873998753 ∧
    iter k 861089554 ≠ iter k 7749805985 ∧
    iter k 1722085138 ≠ iter k 15498766241 ∧
    iter k 13777792786 ≠ iter k 124000135073 ∧
    iter k 27549003538 ≠ iter k 247941031841 ∧
    iter k 55100862226 ≠ iter k 495907760033 ∧
    iter k 220393139986 ≠ iter k 1983538259873 ∧
    iter k 440883506962 ≠ iter k 3967951562657 ∧
    iter k 761859388239634 ≠ iter k 6856734494156705 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2919
