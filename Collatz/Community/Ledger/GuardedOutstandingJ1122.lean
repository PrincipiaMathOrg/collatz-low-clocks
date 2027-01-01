set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1122.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1122, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1122 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1122.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1122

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










/-- Cell 0 at j = 1122: u = 0 + 1122*2 = 2244, B = 1292626, arrivals 141/76. -/
theorem cell0_arrivals :
    iter 141 1292626 = 1 ∧ iter 76 11633633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1292626 ↔ P 11633633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1292626 ≠ iter k 11633633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1122: u = 1 + 1122*4 = 4489, B = 2585746, arrivals 142/188. -/
theorem cell1_arrivals :
    iter 142 2585746 = 1 ∧ iter 188 23271713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2585746 ↔ P 23271713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 2585746 = iter 187 23271713 := by
  decide +kernel
/-- Cell 2 at j = 1122: u = 7 + 1122*8 = 8983, B = 5174290, arrivals 105/154. -/
theorem cell2_arrivals :
    iter 105 5174290 = 1 ∧ iter 154 46568609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5174290 ↔ P 46568609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5174290 ≠ iter k 46568609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1122: u = 11 + 1122*16 = 17963, B = 10346770, arrivals 190/144. -/
theorem cell3_arrivals :
    iter 190 10346770 = 1 ∧ iter 144 93120929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10346770 ↔ P 93120929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 10346770 = iter 189 93120929 := by
  decide +kernel
/-- Cell 4 at j = 1122: u = 19 + 1122*32 = 35923, B = 20691730, arrivals 107/183. -/
theorem cell4_arrivals :
    iter 107 20691730 = 1 ∧ iter 183 186225569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20691730 ↔ P 186225569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 20691730 = iter 182 186225569 := by
  decide +kernel
/-- Cell 5 at j = 1122: u = 3 + 1122*64 = 71811, B = 41363218, arrivals 81/108. -/
theorem cell5_arrivals :
    iter 81 41363218 = 1 ∧ iter 108 372268961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41363218 ↔ P 372268961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 41363218 ≠ iter k 372268961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1122: u = 99 + 1122*128 = 143715, B = 82779922, arrivals 82/185. -/
theorem cell6_arrivals :
    iter 82 82779922 = 1 ∧ iter 185 745019297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82779922 ↔ P 745019297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 82779922 ≠ iter k 745019297 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1122: u = 35 + 1122*256 = 287267, B = 165465874, arrivals 140/121. -/
theorem cell7_arrivals :
    iter 140 165465874 = 1 ∧ iter 121 1489192865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165465874 ↔ P 1489192865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 165465874 ≠ iter k 1489192865 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1122: u = 419 + 1122*512 = 574883, B = 331132690, arrivals 141/125. -/
theorem cell8_arrivals :
    iter 141 331132690 = 1 ∧ iter 125 2980194209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331132690 ↔ P 2980194209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 331132690 = iter 140 2980194209 := by
  decide +kernel
/-- Cell 9 at j = 1122: u = 675 + 1122*1024 = 1149603, B = 662171410, arrivals 112/158. -/
theorem cell9_arrivals :
    iter 112 662171410 = 1 ∧ iter 158 5959542689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662171410 ↔ P 5959542689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 662171410 = iter 157 5959542689 := by
  decide +kernel
/-- Cell 10 at j = 1122: u = 163 + 1122*2048 = 2298019, B = 1323659026, arrivals 113/189. -/
theorem cell10_arrivals :
    iter 113 1323659026 = 1 ∧ iter 189 11912931233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1323659026 ↔ P 11912931233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 1323659026 = iter 188 11912931233 := by
  decide +kernel
/-- Cell 11 at j = 1122: u = 1187 + 1122*4096 = 4596899, B = 2647813906, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 2647813906 = 1 ∧ iter 144 23830325153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2647813906 ↔ P 23830325153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 60, value 4255670. -/
theorem cell11_meet : iter 60 2647813906 = iter 60 23830325153 := by
  decide +kernel
/-- Cell 12 at j = 1122: u = 7331 + 1122*8192 = 9198755, B = 5298482962, arrivals 213/145. -/
theorem cell12_arrivals :
    iter 213 5298482962 = 1 ∧ iter 145 47686346657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5298482962 ↔ P 47686346657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 5298482962 = iter 212 47686346657 := by
  decide +kernel
/-- Cell 13 at j = 1122: u = 3235 + 1122*16384 = 18386083, B = 10590383890, arrivals 146/127. -/
theorem cell13_arrivals :
    iter 146 10590383890 = 1 ∧ iter 127 95313455009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10590383890 ↔ P 95313455009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10590383890 ≠ iter k 95313455009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1122: u = 11427 + 1122*32768 = 36777123, B = 21183622930, arrivals 201/147. -/
theorem cell14_arrivals :
    iter 201 21183622930 = 1 ∧ iter 147 190652606369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21183622930 ↔ P 190652606369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 21183622930 = iter 200 190652606369 := by
  decide +kernel
/-- Cell 16 at j = 1122: u = 27811 + 1122*131072 = 147090595, B = 84724182802, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 84724182802 = 1 ∧ iter 149 762517645217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84724182802 ↔ P 762517645217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 26536133. -/
theorem cell16_meet : iter 37 84724182802 = iter 37 762517645217 := by
  decide +kernel
/-- Cell 17 at j = 1122: u = 224419 + 1122*262144 = 294349987, B = 169545592594, arrivals 166/196. -/
theorem cell17_arrivals :
    iter 166 169545592594 = 1 ∧ iter 196 1525910333345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169545592594 ↔ P 1525910333345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 169545592594 = iter 195 1525910333345 := by
  decide +kernel
/-- Cell 18 at j = 1122: u = 93347 + 1122*524288 = 588344483, B = 338886422290, arrivals 224/224. -/
theorem cell18_arrivals :
    iter 224 338886422290 = 1 ∧ iter 224 3049977800609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338886422290 ↔ P 3049977800609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 128, value 3422. -/
theorem cell18_meet : iter 128 338886422290 = iter 128 3049977800609 := by
  decide +kernel
/-- Cell 28 at j = 1122: u = 409824419 + 1122*452984832 = 508658805923, B = 292987472211730, arrivals 202/248. -/
theorem cell28_arrivals :
    iter 202 292987472211730 = 1 ∧ iter 248 2636887249905569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292987472211730 ↔ P 2636887249905569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 292987472211730 = iter 247 2636887249905569 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1122: [0, 2, 5, 6, 7, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1292626 ≠ iter k 11633633 ∧
    iter k 5174290 ≠ iter k 46568609 ∧
    iter k 41363218 ≠ iter k 372268961 ∧
    iter k 82779922 ≠ iter k 745019297 ∧
    iter k 165465874 ≠ iter k 1489192865 ∧
    iter k 10590383890 ≠ iter k 95313455009 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1122
