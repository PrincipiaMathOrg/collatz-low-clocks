set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 841.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 841, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 841 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 841.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ841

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










/-- Cell 0 at j = 841: u = 0 + 841*2 = 1682, B = 968914, arrivals 74/177. -/
theorem cell0_arrivals :
    iter 74 968914 = 1 ∧ iter 177 8720225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968914 ↔ P 8720225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 968914 ≠ iter k 8720225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 841: u = 1 + 841*4 = 3365, B = 1938322, arrivals 113/102. -/
theorem cell1_arrivals :
    iter 113 1938322 = 1 ∧ iter 102 17444897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1938322 ↔ P 17444897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1938322 ≠ iter k 17444897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 841: u = 7 + 841*8 = 6735, B = 3879442, arrivals 141/152. -/
theorem cell2_arrivals :
    iter 141 3879442 = 1 ∧ iter 152 34914977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3879442 ↔ P 34914977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3879442 ≠ iter k 34914977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 841: u = 11 + 841*16 = 13467, B = 7757074, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 7757074 = 1 ∧ iter 104 69813665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7757074 ↔ P 69813665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 77, value 209. -/
theorem cell3_meet : iter 77 7757074 = iter 77 69813665 := by
  decide +kernel
/-- Cell 4 at j = 841: u = 19 + 841*32 = 26931, B = 15512338, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 15512338 = 1 ∧ iter 135 139611041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15512338 ↔ P 139611041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 668. -/
theorem cell4_meet : iter 89 15512338 = iter 89 139611041 := by
  decide +kernel
/-- Cell 5 at j = 841: u = 3 + 841*64 = 53827, B = 31004434, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 31004434 = 1 ∧ iter 152 279039905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31004434 ↔ P 279039905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 1657307. -/
theorem cell5_meet : iter 28 31004434 = iter 28 279039905 := by
  decide +kernel
/-- Cell 6 at j = 841: u = 99 + 841*128 = 107747, B = 62062354, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 62062354 = 1 ∧ iter 107 558561185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62062354 ↔ P 558561185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 10484849. -/
theorem cell6_meet : iter 20 62062354 = iter 20 558561185 := by
  decide +kernel
/-- Cell 7 at j = 841: u = 35 + 841*256 = 215331, B = 124030738, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 124030738 = 1 ∧ iter 81 1116276641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124030738 ↔ P 1116276641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 18625619. -/
theorem cell7_meet : iter 17 124030738 = iter 17 1116276641 := by
  decide +kernel
/-- Cell 8 at j = 841: u = 419 + 841*512 = 431011, B = 248262418, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 248262418 = 1 ∧ iter 193 2234361761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248262418 ↔ P 2234361761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 13980530. -/
theorem cell8_meet : iter 20 248262418 = iter 20 2234361761 := by
  decide +kernel
/-- Cell 9 at j = 841: u = 675 + 841*1024 = 861859, B = 496430866, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 496430866 = 1 ∧ iter 121 4467877793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496430866 ↔ P 4467877793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 13977884. -/
theorem cell9_meet : iter 21 496430866 = iter 21 4467877793 := by
  decide +kernel
/-- Cell 10 at j = 841: u = 163 + 841*2048 = 1722531, B = 992177938, arrivals 233/84. -/
theorem cell10_arrivals :
    iter 233 992177938 = 1 ∧ iter 84 8929601441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992177938 ↔ P 8929601441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 992177938 ≠ iter k 8929601441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 841: u = 1187 + 841*4096 = 3445923, B = 1984851730, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 1984851730 = 1 ∧ iter 112 17863665569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1984851730 ↔ P 17863665569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 70, value 3116. -/
theorem cell11_meet : iter 70 1984851730 = iter 70 17863665569 := by
  decide +kernel
/-- Cell 12 at j = 841: u = 7331 + 841*8192 = 6896803, B = 3972558610, arrivals 197/254. -/
theorem cell12_arrivals :
    iter 197 3972558610 = 1 ∧ iter 254 35753027489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3972558610 ↔ P 35753027489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3972558610 ≠ iter k 35753027489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 841: u = 3235 + 841*16384 = 13782179, B = 7938535186, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 7938535186 = 1 ∧ iter 152 71446816673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7938535186 ↔ P 71446816673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 134723. -/
theorem cell13_meet : iter 84 7938535186 = iter 84 71446816673 := by
  decide +kernel
/-- Cell 14 at j = 841: u = 11427 + 841*32768 = 27569315, B = 15879925522, arrivals 218/153. -/
theorem cell14_arrivals :
    iter 218 15879925522 = 1 ∧ iter 153 142919329697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15879925522 ↔ P 142919329697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15879925522 ≠ iter k 142919329697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 841: u = 27811 + 841*131072 = 110259363, B = 63509393170, arrivals 136/239. -/
theorem cell16_arrivals :
    iter 136 63509393170 = 1 ∧ iter 239 571584538529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63509393170 ↔ P 571584538529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 63509393170 ≠ iter k 571584538529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 841: u = 224419 + 841*262144 = 220687523, B = 127116013330, arrivals 194/194. -/
theorem cell17_arrivals :
    iter 194 127116013330 = 1 ∧ iter 194 1144044119969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127116013330 ↔ P 1144044119969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 252515. -/
theorem cell17_meet : iter 76 127116013330 = iter 76 1144044119969 := by
  decide +kernel
/-- Cell 18 at j = 841: u = 93347 + 841*524288 = 441019555, B = 254027263762, arrivals 195/195. -/
theorem cell18_arrivals :
    iter 195 254027263762 = 1 ∧ iter 195 2286245373857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254027263762 ↔ P 2286245373857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 66, value 6379418. -/
theorem cell18_meet : iter 66 254027263762 = iter 66 2286245373857 := by
  decide +kernel
/-- Cell 28 at j = 841: u = 409824419 + 841*452984832 = 381370068131, B = 219669159243538, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 219669159243538 = 1 ∧ iter 222 1977022433191841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219669159243538 ↔ P 1977022433191841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 232205820140. -/
theorem cell28_meet : iter 40 219669159243538 = iter 40 1977022433191841 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 841: [0, 1, 2, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 968914 ≠ iter k 8720225 ∧
    iter k 1938322 ≠ iter k 17444897 ∧
    iter k 3879442 ≠ iter k 34914977 ∧
    iter k 992177938 ≠ iter k 8929601441 ∧
    iter k 3972558610 ≠ iter k 35753027489 ∧
    iter k 15879925522 ≠ iter k 142919329697 ∧
    iter k 63509393170 ≠ iter k 571584538529 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ841
