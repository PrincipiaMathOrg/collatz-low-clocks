set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1941.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1941, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1941 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1941.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1941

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










/-- Cell 0 at j = 1941: u = 0 + 1941*2 = 3882, B = 2236114, arrivals 145/145. -/
theorem cell0_arrivals :
    iter 145 2236114 = 1 ∧ iter 145 20125025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2236114 ↔ P 20125025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 1316. -/
theorem cell0_meet : iter 109 2236114 = iter 109 20125025 := by
  decide +kernel
/-- Cell 1 at j = 1941: u = 1 + 1941*4 = 7765, B = 4472722, arrivals 81/62. -/
theorem cell1_arrivals :
    iter 81 4472722 = 1 ∧ iter 62 40254497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4472722 ↔ P 40254497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4472722 ≠ iter k 40254497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1941: u = 7 + 1941*8 = 15535, B = 8948242, arrivals 82/185. -/
theorem cell2_arrivals :
    iter 82 8948242 = 1 ∧ iter 185 80534177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8948242 ↔ P 80534177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8948242 ≠ iter k 80534177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1941: u = 11 + 1941*16 = 31067, B = 17894674, arrivals 186/110. -/
theorem cell3_arrivals :
    iter 186 17894674 = 1 ∧ iter 110 161052065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17894674 ↔ P 161052065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 17894674 = iter 185 161052065 := by
  decide +kernel
/-- Cell 4 at j = 1941: u = 19 + 1941*32 = 62131, B = 35787538, arrivals 84/111. -/
theorem cell4_arrivals :
    iter 84 35787538 = 1 ∧ iter 111 322087841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35787538 ↔ P 322087841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35787538 ≠ iter k 322087841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1941: u = 3 + 1941*64 = 124227, B = 71554834, arrivals 161/226. -/
theorem cell5_arrivals :
    iter 161 71554834 = 1 ∧ iter 226 643993505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71554834 ↔ P 643993505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71554834 ≠ iter k 643993505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1941: u = 99 + 1941*128 = 248547, B = 143163154, arrivals 113/151. -/
theorem cell6_arrivals :
    iter 113 143163154 = 1 ∧ iter 151 1288468385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143163154 ↔ P 1288468385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 143163154 = iter 150 1288468385 := by
  decide +kernel
/-- Cell 7 at j = 1941: u = 35 + 1941*256 = 496931, B = 286232338, arrivals 152/190. -/
theorem cell7_arrivals :
    iter 152 286232338 = 1 ∧ iter 190 2576091041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286232338 ↔ P 2576091041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 189, value 2. -/
theorem cell7_meet : iter 189 286232338 = iter 189 2576091041 := by
  decide +kernel
/-- Cell 8 at j = 1941: u = 419 + 1941*512 = 994211, B = 572665618, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 572665618 = 1 ∧ iter 115 5153990561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572665618 ↔ P 5153990561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 24186611. -/
theorem cell8_meet : iter 22 572665618 = iter 22 5153990561 := by
  decide +kernel
/-- Cell 9 at j = 1941: u = 675 + 1941*1024 = 1988259, B = 1145237266, arrivals 92/89. -/
theorem cell9_arrivals :
    iter 92 1145237266 = 1 ∧ iter 89 10307135393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145237266 ↔ P 10307135393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1145237266 ≠ iter k 10307135393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1941: u = 163 + 1941*2048 = 3975331, B = 2289790738, arrivals 155/147. -/
theorem cell10_arrivals :
    iter 155 2289790738 = 1 ∧ iter 147 20608116641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2289790738 ↔ P 20608116641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2289790738 = iter 154 20608116641 := by
  decide +kernel
/-- Cell 11 at j = 1941: u = 1187 + 1941*4096 = 7951523, B = 4580077330, arrivals 121/129. -/
theorem cell11_arrivals :
    iter 121 4580077330 = 1 ∧ iter 129 41220695969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4580077330 ↔ P 41220695969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 128, value 2. -/
theorem cell11_meet : iter 128 4580077330 = iter 128 41220695969 := by
  decide +kernel
/-- Cell 12 at j = 1941: u = 7331 + 1941*8192 = 15908003, B = 9163009810, arrivals 195/241. -/
theorem cell12_arrivals :
    iter 195 9163009810 = 1 ∧ iter 241 82467088289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9163009810 ↔ P 82467088289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 240, value 2. -/
theorem cell12_meet : iter 240 9163009810 = iter 240 82467088289 := by
  decide +kernel
/-- Cell 13 at j = 1941: u = 3235 + 1941*16384 = 31804579, B = 18319437586, arrivals 150/150. -/
theorem cell13_arrivals :
    iter 150 18319437586 = 1 ∧ iter 150 164874938273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18319437586 ↔ P 164874938273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 102242. -/
theorem cell13_meet : iter 65 18319437586 = iter 65 164874938273 := by
  decide +kernel
/-- Cell 14 at j = 1941: u = 11427 + 1941*32768 = 63614115, B = 36641730322, arrivals 208/208. -/
theorem cell14_arrivals :
    iter 208 36641730322 = 1 ∧ iter 208 329775572897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36641730322 ↔ P 329775572897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 90, value 7083011. -/
theorem cell14_meet : iter 90 36641730322 = iter 90 329775572897 := by
  decide +kernel
/-- Cell 16 at j = 1941: u = 27811 + 1941*131072 = 254438563, B = 146556612370, arrivals 99/145. -/
theorem cell16_arrivals :
    iter 99 146556612370 = 1 ∧ iter 145 1319009511329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146556612370 ↔ P 1319009511329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 144, value 2. -/
theorem cell16_meet : iter 144 146556612370 = iter 144 1319009511329 := by
  decide +kernel
/-- Cell 17 at j = 1941: u = 224419 + 1941*262144 = 509045923, B = 293210451730, arrivals 246/173. -/
theorem cell17_arrivals :
    iter 246 293210451730 = 1 ∧ iter 173 2638894065569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293210451730 ↔ P 2638894065569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 293210451730 ≠ iter k 2638894065569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1941: u = 93347 + 1941*524288 = 1017736355, B = 586216140562, arrivals 201/182. -/
theorem cell18_arrivals :
    iter 201 586216140562 = 1 ∧ iter 182 5275945265057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586216140562 ↔ P 5275945265057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 586216140562 ≠ iter k 5275945265057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1941: u = 409824419 + 1941*452984832 = 879653383331, B = 506680348798738, arrivals 252/290. -/
theorem cell28_arrivals :
    iter 252 506680348798738 = 1 ∧ iter 290 4560123139188641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506680348798738 ↔ P 4560123139188641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 289, value 2. -/
theorem cell28_meet : iter 289 506680348798738 = iter 289 4560123139188641 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1941: [1, 2, 4, 5, 9, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4472722 ≠ iter k 40254497 ∧
    iter k 8948242 ≠ iter k 80534177 ∧
    iter k 35787538 ≠ iter k 322087841 ∧
    iter k 71554834 ≠ iter k 643993505 ∧
    iter k 1145237266 ≠ iter k 10307135393 ∧
    iter k 293210451730 ≠ iter k 2638894065569 ∧
    iter k 586216140562 ≠ iter k 5275945265057 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1941
