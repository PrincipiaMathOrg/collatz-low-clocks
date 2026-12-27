set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2967.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2967, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2967 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2967.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2967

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










/-- Cell 0 at j = 2967: u = 0 + 2967*2 = 5934, B = 3418066, arrivals 125/90. -/
theorem cell0_arrivals :
    iter 125 3418066 = 1 ∧ iter 90 30762593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3418066 ↔ P 30762593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3418066 ≠ iter k 30762593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2967: u = 1 + 2967*4 = 11869, B = 6836626, arrivals 99/72. -/
theorem cell1_arrivals :
    iter 99 6836626 = 1 ∧ iter 72 61529633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6836626 ↔ P 61529633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6836626 ≠ iter k 61529633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2967: u = 7 + 2967*8 = 23743, B = 13676050, arrivals 165/119. -/
theorem cell2_arrivals :
    iter 165 13676050 = 1 ∧ iter 119 123084449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13676050 ↔ P 123084449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13676050 = iter 164 123084449 := by
  decide +kernel
/-- Cell 3 at j = 2967: u = 11 + 2967*16 = 47483, B = 27350290, arrivals 128/109. -/
theorem cell3_arrivals :
    iter 128 27350290 = 1 ∧ iter 109 246152609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27350290 ↔ P 246152609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27350290 ≠ iter k 246152609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2967: u = 19 + 2967*32 = 94963, B = 54698770, arrivals 94/213. -/
theorem cell4_arrivals :
    iter 94 54698770 = 1 ∧ iter 213 492288929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54698770 ↔ P 492288929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54698770 ≠ iter k 492288929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2967: u = 3 + 2967*64 = 189891, B = 109377298, arrivals 233/111. -/
theorem cell5_arrivals :
    iter 233 109377298 = 1 ∧ iter 111 984395681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109377298 ↔ P 984395681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 232, value 2. -/
theorem cell5_meet : iter 232 109377298 = iter 232 984395681 := by
  decide +kernel
/-- Cell 6 at j = 2967: u = 99 + 2967*128 = 379875, B = 218808082, arrivals 161/131. -/
theorem cell6_arrivals :
    iter 161 218808082 = 1 ∧ iter 131 1969272737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218808082 ↔ P 1969272737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 218808082 = iter 160 1969272737 := by
  decide +kernel
/-- Cell 7 at j = 2967: u = 35 + 2967*256 = 759587, B = 437522194, arrivals 235/97. -/
theorem cell7_arrivals :
    iter 235 437522194 = 1 ∧ iter 97 3937699745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437522194 ↔ P 3937699745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 234, value 2. -/
theorem cell7_meet : iter 234 437522194 = iter 234 3937699745 := by
  decide +kernel
/-- Cell 8 at j = 2967: u = 419 + 2967*512 = 1519523, B = 875245330, arrivals 133/114. -/
theorem cell8_arrivals :
    iter 133 875245330 = 1 ∧ iter 114 7877207969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875245330 ↔ P 7877207969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 875245330 ≠ iter k 7877207969 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2967: u = 675 + 2967*1024 = 3038883, B = 1750396690, arrivals 134/148. -/
theorem cell9_arrivals :
    iter 134 1750396690 = 1 ∧ iter 148 15753570209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1750396690 ↔ P 15753570209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 1750396690 = iter 147 15753570209 := by
  decide +kernel
/-- Cell 10 at j = 2967: u = 163 + 2967*2048 = 6076579, B = 3500109586, arrivals 116/200. -/
theorem cell10_arrivals :
    iter 116 3500109586 = 1 ∧ iter 200 31500986273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3500109586 ↔ P 31500986273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3500109586 = iter 199 31500986273 := by
  decide +kernel
/-- Cell 11 at j = 2967: u = 1187 + 2967*4096 = 12154019, B = 7000715026, arrivals 182/239. -/
theorem cell11_arrivals :
    iter 182 7000715026 = 1 ∧ iter 239 63006435233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7000715026 ↔ P 63006435233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7000715026 ≠ iter k 63006435233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2967: u = 7331 + 2967*8192 = 24312995, B = 14004285202, arrivals 183/167. -/
theorem cell12_arrivals :
    iter 183 14004285202 = 1 ∧ iter 167 126038566817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14004285202 ↔ P 126038566817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 14004285202 = iter 182 126038566817 := by
  decide +kernel
/-- Cell 13 at j = 2967: u = 3235 + 2967*16384 = 48614563, B = 28001988370, arrivals 138/141. -/
theorem cell13_arrivals :
    iter 138 28001988370 = 1 ∧ iter 141 252017895329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28001988370 ↔ P 252017895329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28001988370 ≠ iter k 252017895329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2967: u = 11427 + 2967*32768 = 97234083, B = 56006831890, arrivals 142/142. -/
theorem cell14_arrivals :
    iter 142 56006831890 = 1 ∧ iter 142 504061487009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56006831890 ↔ P 504061487009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 63, value 11252045. -/
theorem cell14_meet : iter 63 56006831890 = iter 63 504061487009 := by
  decide +kernel
/-- Cell 16 at j = 2967: u = 27811 + 2967*131072 = 388918435, B = 224017018642, arrivals 144/198. -/
theorem cell16_arrivals :
    iter 144 224017018642 = 1 ∧ iter 198 2016153167777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224017018642 ↔ P 2016153167777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 224017018642 = iter 197 2016153167777 := by
  decide +kernel
/-- Cell 17 at j = 2967: u = 224419 + 2967*262144 = 778005667, B = 448131264274, arrivals 245/142. -/
theorem cell17_arrivals :
    iter 245 448131264274 = 1 ∧ iter 142 4033181378465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448131264274 ↔ P 4033181378465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 448131264274 ≠ iter k 4033181378465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2967: u = 93347 + 2967*524288 = 1555655843, B = 896057765650, arrivals 124/284. -/
theorem cell18_arrivals :
    iter 124 896057765650 = 1 ∧ iter 284 8064519890849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896057765650 ↔ P 8064519890849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 283, value 2. -/
theorem cell18_meet : iter 283 896057765650 = iter 283 8064519890849 := by
  decide +kernel
/-- Cell 28 at j = 2967: u = 409824419 + 2967*452984832 = 1344415820963, B = 774383512874770, arrivals 213/178. -/
theorem cell28_arrivals :
    iter 213 774383512874770 = 1 ∧ iter 178 6969451615872929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774383512874770 ↔ P 6969451615872929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 774383512874770 ≠ iter k 6969451615872929 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2967: [0, 1, 3, 4, 8, 11, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3418066 ≠ iter k 30762593 ∧
    iter k 6836626 ≠ iter k 61529633 ∧
    iter k 27350290 ≠ iter k 246152609 ∧
    iter k 54698770 ≠ iter k 492288929 ∧
    iter k 875245330 ≠ iter k 7877207969 ∧
    iter k 7000715026 ≠ iter k 63006435233 ∧
    iter k 28001988370 ≠ iter k 252017895329 ∧
    iter k 448131264274 ≠ iter k 4033181378465 ∧
    iter k 774383512874770 ≠ iter k 6969451615872929 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2967
