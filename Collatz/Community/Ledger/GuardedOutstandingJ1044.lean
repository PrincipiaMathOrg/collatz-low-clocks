set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1044.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1044, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1044 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1044.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1044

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










/-- Cell 0 at j = 1044: u = 0 + 1044*2 = 2088, B = 1202770, arrivals 190/79. -/
theorem cell0_arrivals :
    iter 190 1202770 = 1 ∧ iter 79 10824929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202770 ↔ P 10824929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1202770 ≠ iter k 10824929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1044: u = 1 + 1044*4 = 4177, B = 2406034, arrivals 107/153. -/
theorem cell1_arrivals :
    iter 107 2406034 = 1 ∧ iter 153 21654305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2406034 ↔ P 21654305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 2406034 = iter 152 21654305 := by
  decide +kernel
/-- Cell 2 at j = 1044: u = 7 + 1044*8 = 8359, B = 4814866, arrivals 192/65. -/
theorem cell2_arrivals :
    iter 192 4814866 = 1 ∧ iter 65 43333793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4814866 ↔ P 43333793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4814866 ≠ iter k 43333793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1044: u = 11 + 1044*16 = 16715, B = 9627922, arrivals 174/155. -/
theorem cell3_arrivals :
    iter 174 9627922 = 1 ∧ iter 155 86651297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9627922 ↔ P 86651297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9627922 ≠ iter k 86651297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1044: u = 19 + 1044*32 = 33427, B = 19254034, arrivals 129/99. -/
theorem cell4_arrivals :
    iter 129 19254034 = 1 ∧ iter 99 173286305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19254034 ↔ P 173286305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 19254034 = iter 128 173286305 := by
  decide +kernel
/-- Cell 5 at j = 1044: u = 3 + 1044*64 = 66819, B = 38487826, arrivals 157/119. -/
theorem cell5_arrivals :
    iter 157 38487826 = 1 ∧ iter 119 346390433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38487826 ↔ P 346390433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 38487826 = iter 156 346390433 := by
  decide +kernel
/-- Cell 6 at j = 1044: u = 99 + 1044*128 = 133731, B = 77029138, arrivals 69/158. -/
theorem cell6_arrivals :
    iter 69 77029138 = 1 ∧ iter 158 693262241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77029138 ↔ P 693262241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 77029138 ≠ iter k 693262241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1044: u = 35 + 1044*256 = 267299, B = 153964306, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 153964306 = 1 ∧ iter 121 1385678753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153964306 ↔ P 1385678753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15413816. -/
theorem cell7_meet : iter 16 153964306 = iter 16 1385678753 := by
  decide +kernel
/-- Cell 8 at j = 1044: u = 419 + 1044*512 = 534947, B = 308129554, arrivals 179/87. -/
theorem cell8_arrivals :
    iter 179 308129554 = 1 ∧ iter 87 2773165985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308129554 ↔ P 2773165985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 308129554 = iter 178 2773165985 := by
  decide +kernel
/-- Cell 9 at j = 1044: u = 675 + 1044*1024 = 1069731, B = 616165138, arrivals 123/104. -/
theorem cell9_arrivals :
    iter 123 616165138 = 1 ∧ iter 104 5545486241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616165138 ↔ P 5545486241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 616165138 ≠ iter k 5545486241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1044: u = 163 + 1044*2048 = 2138275, B = 1231646482, arrivals 162/265. -/
theorem cell10_arrivals :
    iter 162 1231646482 = 1 ∧ iter 265 11084818337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231646482 ↔ P 11084818337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1231646482 ≠ iter k 11084818337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1044: u = 1187 + 1044*4096 = 4277411, B = 2463788818, arrivals 98/98. -/
theorem cell11_arrivals :
    iter 98 2463788818 = 1 ∧ iter 98 22174099361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2463788818 ↔ P 22174099361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 578756. -/
theorem cell11_meet : iter 39 2463788818 = iter 39 22174099361 := by
  decide +kernel
/-- Cell 12 at j = 1044: u = 7331 + 1044*8192 = 8559779, B = 4930432786, arrivals 137/210. -/
theorem cell12_arrivals :
    iter 137 4930432786 = 1 ∧ iter 210 44373895073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4930432786 ↔ P 44373895073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4930432786 ≠ iter k 44373895073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1044: u = 3235 + 1044*16384 = 17108131, B = 9854283538, arrivals 184/203. -/
theorem cell13_arrivals :
    iter 184 9854283538 = 1 ∧ iter 203 88688551841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9854283538 ↔ P 88688551841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9854283538 ≠ iter k 88688551841 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1044: u = 11427 + 1044*32768 = 34221219, B = 19711422226, arrivals 185/128. -/
theorem cell14_arrivals :
    iter 185 19711422226 = 1 ∧ iter 128 177402800033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19711422226 ↔ P 177402800033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19711422226 ≠ iter k 177402800033 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1044: u = 27811 + 1044*131072 = 136866979, B = 78835379986, arrivals 187/195. -/
theorem cell16_arrivals :
    iter 187 78835379986 = 1 ∧ iter 195 709518419873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78835379986 ↔ P 709518419873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 78835379986 = iter 194 709518419873 := by
  decide +kernel
/-- Cell 17 at j = 1044: u = 224419 + 1044*262144 = 273902755, B = 157767986962, arrivals 207/272. -/
theorem cell17_arrivals :
    iter 207 157767986962 = 1 ∧ iter 272 1419911882657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157767986962 ↔ P 1419911882657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 157767986962 ≠ iter k 1419911882657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1044: u = 93347 + 1044*524288 = 547450019, B = 315331211026, arrivals 113/178. -/
theorem cell18_arrivals :
    iter 113 315331211026 = 1 ∧ iter 178 2837980899233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315331211026 ↔ P 2837980899233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 315331211026 ≠ iter k 2837980899233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1044: u = 409824419 + 1044*452984832 = 473325989027, B = 272635769679634, arrivals 213/343. -/
theorem cell28_arrivals :
    iter 213 272635769679634 = 1 ∧ iter 343 2453721927116705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272635769679634 ↔ P 2453721927116705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 342, value 2. -/
theorem cell28_meet : iter 342 272635769679634 = iter 342 2453721927116705 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1044: [0, 2, 3, 6, 9, 10, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1202770 ≠ iter k 10824929 ∧
    iter k 4814866 ≠ iter k 43333793 ∧
    iter k 9627922 ≠ iter k 86651297 ∧
    iter k 77029138 ≠ iter k 693262241 ∧
    iter k 616165138 ≠ iter k 5545486241 ∧
    iter k 1231646482 ≠ iter k 11084818337 ∧
    iter k 4930432786 ≠ iter k 44373895073 ∧
    iter k 9854283538 ≠ iter k 88688551841 ∧
    iter k 19711422226 ≠ iter k 177402800033 ∧
    iter k 157767986962 ≠ iter k 1419911882657 ∧
    iter k 315331211026 ≠ iter k 2837980899233 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1044
