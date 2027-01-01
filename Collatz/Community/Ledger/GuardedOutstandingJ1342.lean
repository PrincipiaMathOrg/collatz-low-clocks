set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1342.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1342, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1342 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1342.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1342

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










/-- Cell 0 at j = 1342: u = 0 + 1342*2 = 2684, B = 1546066, arrivals 108/165. -/
theorem cell0_arrivals :
    iter 108 1546066 = 1 ∧ iter 165 13914593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1546066 ↔ P 13914593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1546066 ≠ iter k 13914593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1342: u = 1 + 1342*4 = 5369, B = 3092626, arrivals 147/71. -/
theorem cell1_arrivals :
    iter 147 3092626 = 1 ∧ iter 71 27833633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3092626 ↔ P 27833633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 3092626 = iter 146 27833633 := by
  decide +kernel
/-- Cell 2 at j = 1342: u = 7 + 1342*8 = 10743, B = 6188050, arrivals 129/159. -/
theorem cell2_arrivals :
    iter 129 6188050 = 1 ∧ iter 159 55692449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6188050 ↔ P 55692449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 6188050 = iter 158 55692449 := by
  decide +kernel
/-- Cell 3 at j = 1342: u = 11 + 1342*16 = 21483, B = 12374290, arrivals 103/122. -/
theorem cell3_arrivals :
    iter 103 12374290 = 1 ∧ iter 122 111368609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12374290 ↔ P 111368609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12374290 ≠ iter k 111368609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1342: u = 19 + 1342*32 = 42963, B = 24746770, arrivals 104/196. -/
theorem cell4_arrivals :
    iter 104 24746770 = 1 ∧ iter 196 222720929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24746770 ↔ P 222720929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 24746770 = iter 195 222720929 := by
  decide +kernel
/-- Cell 5 at j = 1342: u = 3 + 1342*64 = 85891, B = 49473298, arrivals 197/170. -/
theorem cell5_arrivals :
    iter 197 49473298 = 1 ∧ iter 170 445259681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49473298 ↔ P 445259681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 49473298 ≠ iter k 445259681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1342: u = 99 + 1342*128 = 171875, B = 99000082, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 99000082 = 1 ∧ iter 125 891000737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99000082 ↔ P 891000737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 3135962. -/
theorem cell6_meet : iter 24 99000082 = iter 24 891000737 := by
  decide +kernel
/-- Cell 7 at j = 1342: u = 35 + 1342*256 = 343587, B = 197906194, arrivals 115/145. -/
theorem cell7_arrivals :
    iter 115 197906194 = 1 ∧ iter 145 1781155745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197906194 ↔ P 1781155745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 144, value 2. -/
theorem cell7_meet : iter 144 197906194 = iter 144 1781155745 := by
  decide +kernel
/-- Cell 8 at j = 1342: u = 419 + 1342*512 = 687523, B = 396013330, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 396013330 = 1 ∧ iter 116 3564119969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396013330 ↔ P 3564119969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 44601806. -/
theorem cell8_meet : iter 19 396013330 = iter 19 3564119969 := by
  decide +kernel
/-- Cell 9 at j = 1342: u = 675 + 1342*1024 = 1374883, B = 791932690, arrivals 128/136. -/
theorem cell9_arrivals :
    iter 128 791932690 = 1 ∧ iter 136 7127394209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791932690 ↔ P 7127394209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 791932690 = iter 135 7127394209 := by
  decide +kernel
/-- Cell 10 at j = 1342: u = 163 + 1342*2048 = 2748579, B = 1583181586, arrivals 118/221. -/
theorem cell10_arrivals :
    iter 118 1583181586 = 1 ∧ iter 221 14248634273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1583181586 ↔ P 14248634273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1583181586 ≠ iter k 14248634273 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1342: u = 1187 + 1342*4096 = 5498019, B = 3166859026, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 3166859026 = 1 ∧ iter 119 28501731233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3166859026 ↔ P 28501731233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 83, value 443. -/
theorem cell11_meet : iter 83 3166859026 = iter 83 28501731233 := by
  decide +kernel
/-- Cell 12 at j = 1342: u = 7331 + 1342*8192 = 11000995, B = 6336573202, arrivals 120/120. -/
theorem cell12_arrivals :
    iter 120 6336573202 = 1 ∧ iter 120 57029158817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6336573202 ↔ P 57029158817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 105, value 38. -/
theorem cell12_meet : iter 105 6336573202 = iter 105 57029158817 := by
  decide +kernel
/-- Cell 13 at j = 1342: u = 3235 + 1342*16384 = 21990563, B = 12666564370, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 12666564370 = 1 ∧ iter 121 113999079329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12666564370 ↔ P 113999079329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 1508015. -/
theorem cell13_meet : iter 59 12666564370 = iter 59 113999079329 := by
  decide +kernel
/-- Cell 14 at j = 1342: u = 11427 + 1342*32768 = 43986083, B = 25335983890, arrivals 122/152. -/
theorem cell14_arrivals :
    iter 122 25335983890 = 1 ∧ iter 152 228023855009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25335983890 ↔ P 228023855009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 151, value 2. -/
theorem cell14_meet : iter 151 25335983890 = iter 151 228023855009 := by
  decide +kernel
/-- Cell 16 at j = 1342: u = 27811 + 1342*131072 = 175926435, B = 101333626642, arrivals 124/227. -/
theorem cell16_arrivals :
    iter 124 101333626642 = 1 ∧ iter 227 912002639777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101333626642 ↔ P 912002639777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 101333626642 ≠ iter k 912002639777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1342: u = 224419 + 1342*262144 = 352021667, B = 202764480274, arrivals 87/228. -/
theorem cell17_arrivals :
    iter 87 202764480274 = 1 ∧ iter 228 1824880322465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202764480274 ↔ P 1824880322465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 202764480274 ≠ iter k 1824880322465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1342: u = 93347 + 1342*524288 = 703687843, B = 405324197650, arrivals 210/213. -/
theorem cell18_arrivals :
    iter 210 405324197650 = 1 ∧ iter 213 3647917778849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405324197650 ↔ P 3647917778849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 405324197650 ≠ iter k 3647917778849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1342: u = 409824419 + 1342*452984832 = 608315468963, B = 350389710122770, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 350389710122770 = 1 ∧ iter 177 3153507391104929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350389710122770 ↔ P 3153507391104929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 14649082454. -/
theorem cell28_meet : iter 51 350389710122770 = iter 51 3153507391104929 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1342: [0, 3, 5, 10, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1546066 ≠ iter k 13914593 ∧
    iter k 12374290 ≠ iter k 111368609 ∧
    iter k 49473298 ≠ iter k 445259681 ∧
    iter k 1583181586 ≠ iter k 14248634273 ∧
    iter k 101333626642 ≠ iter k 912002639777 ∧
    iter k 202764480274 ≠ iter k 1824880322465 ∧
    iter k 405324197650 ≠ iter k 3647917778849 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1342
