set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1353.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1353, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1353 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1353.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1353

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










/-- Cell 0 at j = 1353: u = 0 + 1353*2 = 2706, B = 1558738, arrivals 100/192. -/
theorem cell0_arrivals :
    iter 100 1558738 = 1 ∧ iter 192 14028641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1558738 ↔ P 14028641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 1558738 = iter 191 14028641 := by
  decide +kernel
/-- Cell 1 at j = 1353: u = 1 + 1353*4 = 5413, B = 3117970, arrivals 128/120. -/
theorem cell1_arrivals :
    iter 128 3117970 = 1 ∧ iter 120 28061729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3117970 ↔ P 28061729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 3117970 = iter 127 28061729 := by
  decide +kernel
/-- Cell 2 at j = 1353: u = 7 + 1353*8 = 10831, B = 6238738, arrivals 110/129. -/
theorem cell2_arrivals :
    iter 110 6238738 = 1 ∧ iter 129 56148641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6238738 ↔ P 56148641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6238738 ≠ iter k 56148641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1353: u = 11 + 1353*16 = 21659, B = 12475666, arrivals 141/122. -/
theorem cell3_arrivals :
    iter 141 12475666 = 1 ∧ iter 122 112280993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12475666 ↔ P 112280993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12475666 ≠ iter k 112280993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1353: u = 19 + 1353*32 = 43315, B = 24949522, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 24949522 = 1 ∧ iter 123 224545697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24949522 ↔ P 224545697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 66, value 1883. -/
theorem cell4_meet : iter 66 24949522 = iter 66 224545697 := by
  decide +kernel
/-- Cell 5 at j = 1353: u = 3 + 1353*64 = 86595, B = 49878802, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 49878802 = 1 ∧ iter 151 448909217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49878802 ↔ P 448909217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 18959744. -/
theorem cell5_meet : iter 22 49878802 = iter 22 448909217 := by
  decide +kernel
/-- Cell 6 at j = 1353: u = 99 + 1353*128 = 173283, B = 99811090, arrivals 179/179. -/
theorem cell6_arrivals :
    iter 179 99811090 = 1 ∧ iter 179 898299809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99811090 ↔ P 898299809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 16862141. -/
theorem cell6_meet : iter 20 99811090 = iter 20 898299809 := by
  decide +kernel
/-- Cell 7 at j = 1353: u = 35 + 1353*256 = 346403, B = 199528210, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 199528210 = 1 ∧ iter 194 1795753889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199528210 ↔ P 1795753889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 29963027. -/
theorem cell7_meet : iter 17 199528210 = iter 17 1795753889 := by
  decide +kernel
/-- Cell 8 at j = 1353: u = 419 + 1353*512 = 693155, B = 399257362, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 399257362 = 1 ∧ iter 97 3593316257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399257362 ↔ P 3593316257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 22483586. -/
theorem cell8_meet : iter 20 399257362 = iter 20 3593316257 := by
  decide +kernel
/-- Cell 9 at j = 1353: u = 675 + 1353*1024 = 1386147, B = 798420754, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 798420754 = 1 ∧ iter 117 7185786785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798420754 ↔ P 7185786785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 22480940. -/
theorem cell9_meet : iter 21 798420754 = iter 21 7185786785 := by
  decide +kernel
/-- Cell 10 at j = 1353: u = 163 + 1353*2048 = 2771107, B = 1596157714, arrivals 129/183. -/
theorem cell10_arrivals :
    iter 129 1596157714 = 1 ∧ iter 183 14365419425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1596157714 ↔ P 14365419425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 1596157714 = iter 182 14365419425 := by
  decide +kernel
/-- Cell 11 at j = 1353: u = 1187 + 1353*4096 = 5543075, B = 3192811282, arrivals 130/203. -/
theorem cell11_arrivals :
    iter 130 3192811282 = 1 ∧ iter 203 28735301537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3192811282 ↔ P 28735301537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3192811282 ≠ iter k 28735301537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1353: u = 7331 + 1353*8192 = 11091107, B = 6388477714, arrivals 115/169. -/
theorem cell12_arrivals :
    iter 115 6388477714 = 1 ∧ iter 169 57496299425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6388477714 ↔ P 57496299425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 6388477714 = iter 168 57496299425 := by
  decide +kernel
/-- Cell 13 at j = 1353: u = 3235 + 1353*16384 = 22170787, B = 12770373394, arrivals 159/140. -/
theorem cell13_arrivals :
    iter 159 12770373394 = 1 ∧ iter 140 114933360545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12770373394 ↔ P 114933360545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12770373394 ≠ iter k 114933360545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1353: u = 11427 + 1353*32768 = 44346531, B = 25543601938, arrivals 206/206. -/
theorem cell14_arrivals :
    iter 206 25543601938 = 1 ∧ iter 206 229892417441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25543601938 ↔ P 229892417441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 140, value 47. -/
theorem cell14_meet : iter 140 25543601938 = iter 140 229892417441 := by
  decide +kernel
/-- Cell 16 at j = 1353: u = 27811 + 1353*131072 = 177368227, B = 102164098834, arrivals 208/135. -/
theorem cell16_arrivals :
    iter 208 102164098834 = 1 ∧ iter 135 919476889505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102164098834 ↔ P 919476889505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 102164098834 ≠ iter k 919476889505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1353: u = 224419 + 1353*262144 = 354905251, B = 204425424658, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 204425424658 = 1 ∧ iter 174 1839828821921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204425424658 ↔ P 1839828821921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 87, value 144551. -/
theorem cell17_meet : iter 87 204425424658 = iter 87 1839828821921 := by
  decide +kernel
/-- Cell 18 at j = 1353: u = 93347 + 1353*524288 = 709455011, B = 408646086418, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 408646086418 = 1 ∧ iter 210 3677814777761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408646086418 ↔ P 3677814777761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 114, value 10298. -/
theorem cell18_meet : iter 114 408646086418 = iter 114 3677814777761 := by
  decide +kernel
/-- Cell 28 at j = 1353: u = 409824419 + 1353*452984832 = 613298302115, B = 353259822018322, arrivals 210/180. -/
theorem cell28_arrivals :
    iter 210 353259822018322 = 1 ∧ iter 180 3179338398164897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353259822018322 ↔ P 3179338398164897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 353259822018322 = iter 209 3179338398164897 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1353: [2, 3, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6238738 ≠ iter k 56148641 ∧
    iter k 12475666 ≠ iter k 112280993 ∧
    iter k 3192811282 ≠ iter k 28735301537 ∧
    iter k 12770373394 ≠ iter k 114933360545 ∧
    iter k 102164098834 ≠ iter k 919476889505 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1353
