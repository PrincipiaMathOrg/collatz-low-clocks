set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3607.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3607, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3607 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3607.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3607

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










/-- Cell 0 at j = 3607: u = 0 + 3607*2 = 7214, B = 4155346, arrivals 149/149. -/
theorem cell0_arrivals :
    iter 149 4155346 = 1 ∧ iter 149 37398113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4155346 ↔ P 37398113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 55, value 2639. -/
theorem cell0_meet : iter 55 4155346 = iter 55 37398113 := by
  decide +kernel
/-- Cell 1 at j = 3607: u = 1 + 3607*4 = 14429, B = 8311186, arrivals 104/107. -/
theorem cell1_arrivals :
    iter 104 8311186 = 1 ∧ iter 107 74800673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8311186 ↔ P 74800673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8311186 ≠ iter k 74800673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3607: u = 7 + 3607*8 = 28863, B = 16625170, arrivals 192/159. -/
theorem cell2_arrivals :
    iter 192 16625170 = 1 ∧ iter 159 149626529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16625170 ↔ P 149626529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16625170 ≠ iter k 149626529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3607: u = 11 + 3607*16 = 57723, B = 33248530, arrivals 198/109. -/
theorem cell3_arrivals :
    iter 198 33248530 = 1 ∧ iter 109 299236769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33248530 ↔ P 299236769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33248530 ≠ iter k 299236769 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3607: u = 19 + 3607*32 = 115443, B = 66495250, arrivals 126/110. -/
theorem cell4_arrivals :
    iter 126 66495250 = 1 ∧ iter 110 598457249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66495250 ↔ P 598457249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 66495250 = iter 125 598457249 := by
  decide +kernel
/-- Cell 5 at j = 3607: u = 3 + 3607*64 = 230851, B = 132970258, arrivals 111/154. -/
theorem cell5_arrivals :
    iter 111 132970258 = 1 ∧ iter 154 1196732321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132970258 ↔ P 1196732321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132970258 ≠ iter k 1196732321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3607: u = 99 + 3607*128 = 461795, B = 265994002, arrivals 201/155. -/
theorem cell6_arrivals :
    iter 201 265994002 = 1 ∧ iter 155 2393946017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265994002 ↔ P 2393946017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 265994002 = iter 200 2393946017 := by
  decide +kernel
/-- Cell 7 at j = 3607: u = 35 + 3607*256 = 923427, B = 531894034, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 531894034 = 1 ∧ iter 129 4787046305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531894034 ↔ P 4787046305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 7996439. -/
theorem cell7_meet : iter 33 531894034 = iter 33 4787046305 := by
  decide +kernel
/-- Cell 8 at j = 3607: u = 419 + 3607*512 = 1847203, B = 1063989010, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1063989010 = 1 ∧ iter 184 9575901089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063989010 ↔ P 9575901089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 25622345. -/
theorem cell8_meet : iter 45 1063989010 = iter 45 9575901089 := by
  decide +kernel
/-- Cell 9 at j = 3607: u = 675 + 3607*1024 = 3694243, B = 2127884050, arrivals 131/131. -/
theorem cell9_arrivals :
    iter 131 2127884050 = 1 ∧ iter 131 19150956449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2127884050 ↔ P 19150956449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 64, value 23753. -/
theorem cell9_meet : iter 64 2127884050 = iter 64 19150956449 := by
  decide +kernel
/-- Cell 10 at j = 3607: u = 163 + 3607*2048 = 7387299, B = 4255084306, arrivals 159/116. -/
theorem cell10_arrivals :
    iter 159 4255084306 = 1 ∧ iter 116 38295758753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4255084306 ↔ P 38295758753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4255084306 ≠ iter k 38295758753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3607: u = 1187 + 3607*4096 = 14775459, B = 8510664466, arrivals 117/206. -/
theorem cell11_arrivals :
    iter 117 8510664466 = 1 ∧ iter 206 76595980193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8510664466 ↔ P 76595980193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8510664466 ≠ iter k 76595980193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3607: u = 7331 + 3607*8192 = 29555875, B = 17024184082, arrivals 202/188. -/
theorem cell12_arrivals :
    iter 202 17024184082 = 1 ∧ iter 188 153217656737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17024184082 ↔ P 153217656737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 17024184082 = iter 201 153217656737 := by
  decide +kernel
/-- Cell 13 at j = 3607: u = 3235 + 3607*16384 = 59100323, B = 34041786130, arrivals 151/208. -/
theorem cell13_arrivals :
    iter 151 34041786130 = 1 ∧ iter 208 306376075169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34041786130 ↔ P 306376075169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34041786130 ≠ iter k 306376075169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3607: u = 11427 + 3607*32768 = 118205603, B = 68086427410, arrivals 136/136. -/
theorem cell14_arrivals :
    iter 136 68086427410 = 1 ∧ iter 136 612777846689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68086427410 ↔ P 612777846689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 26989562. -/
theorem cell14_meet : iter 43 68086427410 = iter 43 612777846689 := by
  decide +kernel
/-- Cell 16 at j = 3607: u = 27811 + 3607*131072 = 472804515, B = 272335400722, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 272335400722 = 1 ∧ iter 184 2451018606497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272335400722 ↔ P 2451018606497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 170594228. -/
theorem cell16_meet : iter 36 272335400722 = iter 36 2451018606497 := by
  decide +kernel
/-- Cell 17 at j = 3607: u = 224419 + 3607*262144 = 945777827, B = 544768028434, arrivals 207/193. -/
theorem cell17_arrivals :
    iter 207 544768028434 = 1 ∧ iter 193 4902912255905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544768028434 ↔ P 4902912255905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 544768028434 = iter 206 4902912255905 := by
  decide +kernel
/-- Cell 18 at j = 3607: u = 93347 + 3607*524288 = 1891200163, B = 1089331293970, arrivals 232/240. -/
theorem cell18_arrivals :
    iter 232 1089331293970 = 1 ∧ iter 240 9803981645729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089331293970 ↔ P 9803981645729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 239, value 2. -/
theorem cell18_meet : iter 239 1089331293970 = iter 239 9803981645729 := by
  decide +kernel
/-- Cell 28 at j = 3607: u = 409824419 + 3607*452984832 = 1634326113443, B = 941371841343250, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 941371841343250 = 1 ∧ iter 161 8472346572089249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941371841343250 ↔ P 8472346572089249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 147421709741. -/
theorem cell28_meet : iter 38 941371841343250 = iter 38 8472346572089249 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3607: [1, 2, 3, 5, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8311186 ≠ iter k 74800673 ∧
    iter k 16625170 ≠ iter k 149626529 ∧
    iter k 33248530 ≠ iter k 299236769 ∧
    iter k 132970258 ≠ iter k 1196732321 ∧
    iter k 4255084306 ≠ iter k 38295758753 ∧
    iter k 8510664466 ≠ iter k 76595980193 ∧
    iter k 34041786130 ≠ iter k 306376075169 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3607
