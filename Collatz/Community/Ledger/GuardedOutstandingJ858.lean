set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 858.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 858, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 858 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 858.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ858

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










/-- Cell 0 at j = 858: u = 0 + 858*2 = 1716, B = 988498, arrivals 128/101. -/
theorem cell0_arrivals :
    iter 128 988498 = 1 ∧ iter 101 8896481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988498 ↔ P 8896481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 988498 ≠ iter k 8896481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 858: u = 1 + 858*4 = 3433, B = 1977490, arrivals 129/167. -/
theorem cell1_arrivals :
    iter 129 1977490 = 1 ∧ iter 167 17797409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1977490 ↔ P 17797409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 166, value 2. -/
theorem cell1_meet : iter 166 1977490 = iter 166 17797409 := by
  decide +kernel
/-- Cell 2 at j = 858: u = 7 + 858*8 = 6871, B = 3957778, arrivals 130/130. -/
theorem cell2_arrivals :
    iter 130 3957778 = 1 ∧ iter 130 35620001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3957778 ↔ P 35620001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 75, value 3827. -/
theorem cell2_meet : iter 75 3957778 = iter 75 35620001 := by
  decide +kernel
/-- Cell 3 at j = 858: u = 11 + 858*16 = 13739, B = 7913746, arrivals 131/142. -/
theorem cell3_arrivals :
    iter 131 7913746 = 1 ∧ iter 142 71223713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7913746 ↔ P 71223713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7913746 ≠ iter k 71223713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 858: u = 19 + 858*32 = 27475, B = 15825682, arrivals 143/162. -/
theorem cell4_arrivals :
    iter 143 15825682 = 1 ∧ iter 162 142431137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15825682 ↔ P 142431137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15825682 ≠ iter k 142431137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 858: u = 3 + 858*64 = 54915, B = 31631122, arrivals 68/133. -/
theorem cell5_arrivals :
    iter 68 31631122 = 1 ∧ iter 133 284680097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31631122 ↔ P 284680097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 31631122 ≠ iter k 284680097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 858: u = 99 + 858*128 = 109923, B = 63315730, arrivals 72/134. -/
theorem cell6_arrivals :
    iter 72 63315730 = 1 ∧ iter 134 569841569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63315730 ↔ P 569841569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 63315730 = iter 133 569841569 := by
  decide +kernel
/-- Cell 7 at j = 858: u = 35 + 858*256 = 219683, B = 126537490, arrivals 103/70. -/
theorem cell7_arrivals :
    iter 103 126537490 = 1 ∧ iter 70 1138837409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126537490 ↔ P 1138837409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 126537490 ≠ iter k 1138837409 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 858: u = 419 + 858*512 = 439715, B = 253275922, arrivals 201/201. -/
theorem cell8_arrivals :
    iter 201 253275922 = 1 ∧ iter 201 2279483297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253275922 ↔ P 2279483297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 144411437. -/
theorem cell8_meet : iter 23 253275922 = iter 23 2279483297 := by
  decide +kernel
/-- Cell 9 at j = 858: u = 675 + 858*1024 = 879267, B = 506457874, arrivals 91/105. -/
theorem cell9_arrivals :
    iter 91 506457874 = 1 ∧ iter 105 4558120865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506457874 ↔ P 4558120865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 104, value 2. -/
theorem cell9_meet : iter 104 506457874 = iter 104 4558120865 := by
  decide +kernel
/-- Cell 10 at j = 858: u = 163 + 858*2048 = 1757347, B = 1012231954, arrivals 130/111. -/
theorem cell10_arrivals :
    iter 130 1012231954 = 1 ∧ iter 111 9110087585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012231954 ↔ P 9110087585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1012231954 ≠ iter k 9110087585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 858: u = 1187 + 858*4096 = 3515555, B = 2024959762, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 2024959762 = 1 ∧ iter 177 18224637857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2024959762 ↔ P 18224637857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 86, value 77321. -/
theorem cell11_meet : iter 86 2024959762 = iter 86 18224637857 := by
  decide +kernel
/-- Cell 12 at j = 858: u = 7331 + 858*8192 = 7036067, B = 4052774674, arrivals 189/124. -/
theorem cell12_arrivals :
    iter 189 4052774674 = 1 ∧ iter 124 36474972065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4052774674 ↔ P 36474972065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4052774674 ≠ iter k 36474972065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 858: u = 3235 + 858*16384 = 14060707, B = 8098967314, arrivals 209/236. -/
theorem cell13_arrivals :
    iter 209 8098967314 = 1 ∧ iter 236 72890705825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8098967314 ↔ P 72890705825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8098967314 ≠ iter k 72890705825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 858: u = 11427 + 858*32768 = 28126371, B = 16200789778, arrivals 207/180. -/
theorem cell14_arrivals :
    iter 207 16200789778 = 1 ∧ iter 180 145807108001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16200789778 ↔ P 145807108001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16200789778 ≠ iter k 145807108001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 858: u = 27811 + 858*131072 = 112487587, B = 64792850194, arrivals 112/112. -/
theorem cell16_arrivals :
    iter 112 64792850194 = 1 ∧ iter 112 583135651745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64792850194 ↔ P 583135651745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 90, value 1910. -/
theorem cell16_meet : iter 90 64792850194 = iter 90 583135651745 := by
  decide +kernel
/-- Cell 17 at j = 858: u = 224419 + 858*262144 = 225143971, B = 129682927378, arrivals 129/137. -/
theorem cell17_arrivals :
    iter 129 129682927378 = 1 ∧ iter 137 1167146346401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129682927378 ↔ P 1167146346401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 136, value 2. -/
theorem cell17_meet : iter 136 129682927378 = iter 136 1167146346401 := by
  decide +kernel
/-- Cell 18 at j = 858: u = 93347 + 858*524288 = 449932451, B = 259161091858, arrivals 203/114. -/
theorem cell18_arrivals :
    iter 203 259161091858 = 1 ∧ iter 114 2332449826721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259161091858 ↔ P 2332449826721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 259161091858 ≠ iter k 2332449826721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 858: u = 409824419 + 858*452984832 = 389070810275, B = 224104786718482, arrivals 135/119. -/
theorem cell28_arrivals :
    iter 135 224104786718482 = 1 ∧ iter 119 2016943080466337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224104786718482 ↔ P 2016943080466337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 134, value 2. -/
theorem cell28_meet : iter 134 224104786718482 = iter 134 2016943080466337 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 858: [0, 3, 4, 5, 7, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 988498 ≠ iter k 8896481 ∧
    iter k 7913746 ≠ iter k 71223713 ∧
    iter k 15825682 ≠ iter k 142431137 ∧
    iter k 31631122 ≠ iter k 284680097 ∧
    iter k 126537490 ≠ iter k 1138837409 ∧
    iter k 1012231954 ≠ iter k 9110087585 ∧
    iter k 4052774674 ≠ iter k 36474972065 ∧
    iter k 8098967314 ≠ iter k 72890705825 ∧
    iter k 16200789778 ≠ iter k 145807108001 ∧
    iter k 259161091858 ≠ iter k 2332449826721 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ858
