set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 764.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 764, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 764 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 764.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ764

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










/-- Cell 0 at j = 764: u = 0 + 764*2 = 1528, B = 880210, arrivals 142/150. -/
theorem cell0_arrivals :
    iter 142 880210 = 1 ∧ iter 150 7921889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880210 ↔ P 7921889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 880210 = iter 149 7921889 := by
  decide +kernel
/-- Cell 1 at j = 764: u = 1 + 764*4 = 3057, B = 1760914, arrivals 151/132. -/
theorem cell1_arrivals :
    iter 151 1760914 = 1 ∧ iter 132 15848225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1760914 ↔ P 15848225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1760914 ≠ iter k 15848225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 764: u = 7 + 764*8 = 6119, B = 3524626, arrivals 125/190. -/
theorem cell2_arrivals :
    iter 125 3524626 = 1 ∧ iter 190 31721633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3524626 ↔ P 31721633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3524626 ≠ iter k 31721633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 764: u = 11 + 764*16 = 12235, B = 7047442, arrivals 172/118. -/
theorem cell3_arrivals :
    iter 172 7047442 = 1 ∧ iter 118 63426977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7047442 ↔ P 63426977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 7047442 = iter 171 63426977 := by
  decide +kernel
/-- Cell 4 at j = 764: u = 19 + 764*32 = 24467, B = 14093074, arrivals 192/116. -/
theorem cell4_arrivals :
    iter 192 14093074 = 1 ∧ iter 116 126837665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14093074 ↔ P 126837665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 191, value 2. -/
theorem cell4_meet : iter 191 14093074 = iter 191 126837665 := by
  decide +kernel
/-- Cell 5 at j = 764: u = 3 + 764*64 = 48899, B = 28165906, arrivals 74/74. -/
theorem cell5_arrivals :
    iter 74 28165906 = 1 ∧ iter 74 253493153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28165906 ↔ P 253493153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 1003718. -/
theorem cell5_meet : iter 27 28165906 = iter 27 253493153 := by
  decide +kernel
/-- Cell 6 at j = 764: u = 99 + 764*128 = 97891, B = 56385298, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 56385298 = 1 ∧ iter 137 507467681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56385298 ↔ P 507467681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 2679122. -/
theorem cell6_meet : iter 25 56385298 = iter 25 507467681 := by
  decide +kernel
/-- Cell 7 at j = 764: u = 35 + 764*256 = 195619, B = 112676626, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 112676626 = 1 ∧ iter 92 1014089633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112676626 ↔ P 1014089633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11280386. -/
theorem cell7_meet : iter 16 112676626 = iter 16 1014089633 := by
  decide +kernel
/-- Cell 8 at j = 764: u = 419 + 764*512 = 391587, B = 225554194, arrivals 188/150. -/
theorem cell8_arrivals :
    iter 188 225554194 = 1 ∧ iter 150 2029987745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225554194 ↔ P 2029987745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 187, value 2. -/
theorem cell8_meet : iter 187 225554194 = iter 187 2029987745 := by
  decide +kernel
/-- Cell 9 at j = 764: u = 675 + 764*1024 = 783011, B = 451014418, arrivals 197/235. -/
theorem cell9_arrivals :
    iter 197 451014418 = 1 ∧ iter 235 4059129761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451014418 ↔ P 4059129761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 234, value 2. -/
theorem cell9_meet : iter 234 451014418 = iter 234 4059129761 := by
  decide +kernel
/-- Cell 10 at j = 764: u = 163 + 764*2048 = 1564835, B = 901345042, arrivals 79/160. -/
theorem cell10_arrivals :
    iter 79 901345042 = 1 ∧ iter 160 8112105377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901345042 ↔ P 8112105377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 901345042 ≠ iter k 8112105377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 764: u = 1187 + 764*4096 = 3130531, B = 1803185938, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 1803185938 = 1 ∧ iter 142 16228673441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1803185938 ↔ P 16228673441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 32129075. -/
theorem cell11_meet : iter 28 1803185938 = iter 28 16228673441 := by
  decide +kernel
/-- Cell 12 at j = 764: u = 7331 + 764*8192 = 6266019, B = 3609227026, arrivals 124/143. -/
theorem cell12_arrivals :
    iter 124 3609227026 = 1 ∧ iter 143 32483043233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3609227026 ↔ P 32483043233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3609227026 ≠ iter k 32483043233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 764: u = 3235 + 764*16384 = 12520611, B = 7211872018, arrivals 144/163. -/
theorem cell13_arrivals :
    iter 144 7211872018 = 1 ∧ iter 163 64906848161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7211872018 ↔ P 64906848161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7211872018 ≠ iter k 64906848161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 764: u = 11427 + 764*32768 = 25046179, B = 14426599186, arrivals 202/145. -/
theorem cell14_arrivals :
    iter 202 14426599186 = 1 ∧ iter 145 129839392673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14426599186 ↔ P 129839392673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14426599186 ≠ iter k 129839392673 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 764: u = 27811 + 764*131072 = 100166819, B = 57696087826, arrivals 101/101. -/
theorem cell16_arrivals :
    iter 101 57696087826 = 1 ∧ iter 101 519264790433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57696087826 ↔ P 519264790433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 192754856. -/
theorem cell16_meet : iter 32 57696087826 = iter 32 519264790433 := by
  decide +kernel
/-- Cell 17 at j = 764: u = 224419 + 764*262144 = 200502435, B = 115489402642, arrivals 167/167. -/
theorem cell17_arrivals :
    iter 167 115489402642 = 1 ∧ iter 167 1039404623777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115489402642 ↔ P 1039404623777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 82, value 7839647. -/
theorem cell17_meet : iter 82 115489402642 = iter 82 1039404623777 := by
  decide +kernel
/-- Cell 18 at j = 764: u = 93347 + 764*524288 = 400649379, B = 230774042386, arrivals 149/149. -/
theorem cell18_arrivals :
    iter 149 230774042386 = 1 ∧ iter 149 2076966381473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230774042386 ↔ P 2076966381473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 127, value 173. -/
theorem cell18_meet : iter 127 230774042386 = iter 127 2076966381473 := by
  decide +kernel
/-- Cell 28 at j = 764: u = 409824419 + 764*452984832 = 346490236067, B = 199578375974674, arrivals 203/192. -/
theorem cell28_arrivals :
    iter 203 199578375974674 = 1 ∧ iter 192 1796205383772065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199578375974674 ↔ P 1796205383772065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 199578375974674 ≠ iter k 1796205383772065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 764: [1, 2, 10, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1760914 ≠ iter k 15848225 ∧
    iter k 3524626 ≠ iter k 31721633 ∧
    iter k 901345042 ≠ iter k 8112105377 ∧
    iter k 3609227026 ≠ iter k 32483043233 ∧
    iter k 7211872018 ≠ iter k 64906848161 ∧
    iter k 14426599186 ≠ iter k 129839392673 ∧
    iter k 199578375974674 ≠ iter k 1796205383772065 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ764
