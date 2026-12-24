set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2247.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2247, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2247 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2247.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2247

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










/-- Cell 0 at j = 2247: u = 0 + 2247*2 = 4494, B = 2588626, arrivals 142/188. -/
theorem cell0_arrivals :
    iter 142 2588626 = 1 ∧ iter 188 23297633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2588626 ↔ P 23297633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 187, value 2. -/
theorem cell0_meet : iter 187 2588626 = iter 187 23297633 := by
  decide +kernel
/-- Cell 1 at j = 2247: u = 1 + 2247*4 = 8989, B = 5177746, arrivals 124/124. -/
theorem cell1_arrivals :
    iter 124 5177746 = 1 ∧ iter 124 46599713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5177746 ↔ P 46599713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 20. -/
theorem cell1_meet : iter 118 5177746 = iter 118 46599713 := by
  decide +kernel
/-- Cell 2 at j = 2247: u = 7 + 2247*8 = 17983, B = 10358290, arrivals 106/106. -/
theorem cell2_arrivals :
    iter 106 10358290 = 1 ∧ iter 106 93224609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10358290 ↔ P 93224609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 19, value 1166624. -/
theorem cell2_meet : iter 19 10358290 = iter 19 93224609 := by
  decide +kernel
/-- Cell 3 at j = 2247: u = 11 + 2247*16 = 35963, B = 20714770, arrivals 72/137. -/
theorem cell3_arrivals :
    iter 72 20714770 = 1 ∧ iter 137 186432929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20714770 ↔ P 186432929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20714770 ≠ iter k 186432929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2247: u = 19 + 2247*32 = 71923, B = 41427730, arrivals 122/138. -/
theorem cell4_arrivals :
    iter 122 41427730 = 1 ∧ iter 138 372849569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41427730 ↔ P 372849569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 41427730 = iter 137 372849569 := by
  decide +kernel
/-- Cell 5 at j = 2247: u = 3 + 2247*64 = 143811, B = 82835218, arrivals 231/101. -/
theorem cell5_arrivals :
    iter 231 82835218 = 1 ∧ iter 101 745516961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82835218 ↔ P 745516961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 230, value 2. -/
theorem cell5_meet : iter 230 82835218 = iter 230 745516961 := by
  decide +kernel
/-- Cell 6 at j = 2247: u = 99 + 2247*128 = 287715, B = 165723922, arrivals 124/148. -/
theorem cell6_arrivals :
    iter 124 165723922 = 1 ∧ iter 148 1491515297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165723922 ↔ P 1491515297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 147, value 2. -/
theorem cell6_meet : iter 147 165723922 = iter 147 1491515297 := by
  decide +kernel
/-- Cell 7 at j = 2247: u = 35 + 2247*256 = 575267, B = 331353874, arrivals 76/195. -/
theorem cell7_arrivals :
    iter 76 331353874 = 1 ∧ iter 195 2982184865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331353874 ↔ P 2982184865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 331353874 ≠ iter k 2982184865 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2247: u = 419 + 2247*512 = 1150883, B = 662908690, arrivals 196/150. -/
theorem cell8_arrivals :
    iter 196 662908690 = 1 ∧ iter 150 5966178209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662908690 ↔ P 5966178209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 195, value 2. -/
theorem cell8_meet : iter 195 662908690 = iter 195 5966178209 := by
  decide +kernel
/-- Cell 9 at j = 2247: u = 675 + 2247*1024 = 2301603, B = 1325723410, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1325723410 = 1 ∧ iter 127 11931510689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1325723410 ↔ P 11931510689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 830450. -/
theorem cell9_meet : iter 36 1325723410 = iter 36 11931510689 := by
  decide +kernel
/-- Cell 10 at j = 2247: u = 163 + 2247*2048 = 4602019, B = 2650763026, arrivals 198/152. -/
theorem cell10_arrivals :
    iter 198 2650763026 = 1 ∧ iter 152 23856867233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2650763026 ↔ P 23856867233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2650763026 = iter 197 23856867233 := by
  decide +kernel
/-- Cell 11 at j = 2247: u = 1187 + 2247*4096 = 9204899, B = 5302021906, arrivals 115/256. -/
theorem cell11_arrivals :
    iter 115 5302021906 = 1 ∧ iter 256 47718197153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5302021906 ↔ P 47718197153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5302021906 ≠ iter k 47718197153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2247: u = 7331 + 2247*8192 = 18414755, B = 10606898962, arrivals 200/146. -/
theorem cell12_arrivals :
    iter 200 10606898962 = 1 ∧ iter 146 95462090657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10606898962 ↔ P 95462090657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 10606898962 = iter 199 95462090657 := by
  decide +kernel
/-- Cell 13 at j = 2247: u = 3235 + 2247*16384 = 36818083, B = 21207215890, arrivals 193/231. -/
theorem cell13_arrivals :
    iter 193 21207215890 = 1 ∧ iter 231 190864943009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21207215890 ↔ P 190864943009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 230, value 2. -/
theorem cell13_meet : iter 230 21207215890 = iter 230 190864943009 := by
  decide +kernel
/-- Cell 14 at j = 2247: u = 11427 + 2247*32768 = 73641123, B = 42417286930, arrivals 148/221. -/
theorem cell14_arrivals :
    iter 148 42417286930 = 1 ∧ iter 221 381755582369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42417286930 ↔ P 381755582369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42417286930 ≠ iter k 381755582369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2247: u = 27811 + 2247*131072 = 294546595, B = 169658838802, arrivals 196/196. -/
theorem cell16_arrivals :
    iter 196 169658838802 = 1 ∧ iter 196 1526929549217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169658838802 ↔ P 1526929549217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 566807321. -/
theorem cell16_meet : iter 32 169658838802 = iter 32 1526929549217 := by
  decide +kernel
/-- Cell 17 at j = 2247: u = 224419 + 2247*262144 = 589261987, B = 339414904594, arrivals 113/135. -/
theorem cell17_arrivals :
    iter 113 339414904594 = 1 ∧ iter 135 3054734141345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339414904594 ↔ P 3054734141345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 134, value 2. -/
theorem cell17_meet : iter 134 339414904594 = iter 134 3054734141345 := by
  decide +kernel
/-- Cell 18 at j = 2247: u = 93347 + 2247*524288 = 1178168483, B = 678625046290, arrivals 263/206. -/
theorem cell18_arrivals :
    iter 263 678625046290 = 1 ∧ iter 206 6107625416609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678625046290 ↔ P 6107625416609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 678625046290 ≠ iter k 6107625416609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2247: u = 409824419 + 2247*452984832 = 1018266741923, B = 586521643347730, arrivals 225/295. -/
theorem cell28_arrivals :
    iter 225 586521643347730 = 1 ∧ iter 295 5278694790129569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586521643347730 ↔ P 5278694790129569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 294, value 2. -/
theorem cell28_meet : iter 294 586521643347730 = iter 294 5278694790129569 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2247: [3, 7, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20714770 ≠ iter k 186432929 ∧
    iter k 331353874 ≠ iter k 2982184865 ∧
    iter k 5302021906 ≠ iter k 47718197153 ∧
    iter k 42417286930 ≠ iter k 381755582369 ∧
    iter k 678625046290 ≠ iter k 6107625416609 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2247
