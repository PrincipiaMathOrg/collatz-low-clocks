set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 560.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 560, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 560 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 560.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ560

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










/-- Cell 0 at j = 560: u = 0 + 560*2 = 1120, B = 645202, arrivals 83/121. -/
theorem cell0_arrivals :
    iter 83 645202 = 1 ∧ iter 121 5806817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645202 ↔ P 5806817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 120, value 2. -/
theorem cell0_meet : iter 120 645202 = iter 120 5806817 := by
  decide +kernel
/-- Cell 1 at j = 560: u = 1 + 560*4 = 2241, B = 1290898, arrivals 76/68. -/
theorem cell1_arrivals :
    iter 76 1290898 = 1 ∧ iter 68 11618081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1290898 ↔ P 11618081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 75, value 2. -/
theorem cell1_meet : iter 75 1290898 = iter 75 11618081 := by
  decide +kernel
/-- Cell 2 at j = 560: u = 7 + 560*8 = 4487, B = 2584594, arrivals 42/115. -/
theorem cell2_arrivals :
    iter 42 2584594 = 1 ∧ iter 115 23261345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2584594 ↔ P 23261345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2584594 ≠ iter k 23261345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 560: u = 11 + 560*16 = 8971, B = 5167378, arrivals 70/78. -/
theorem cell3_arrivals :
    iter 70 5167378 = 1 ∧ iter 78 46506401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5167378 ↔ P 46506401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 77, value 2. -/
theorem cell3_meet : iter 77 5167378 = iter 77 46506401 := by
  decide +kernel
/-- Cell 4 at j = 560: u = 19 + 560*32 = 17939, B = 10332946, arrivals 106/228. -/
theorem cell4_arrivals :
    iter 106 10332946 = 1 ∧ iter 228 92996513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10332946 ↔ P 92996513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 227, value 2. -/
theorem cell4_meet : iter 227 10332946 = iter 227 92996513 := by
  decide +kernel
/-- Cell 5 at j = 560: u = 3 + 560*64 = 35843, B = 20645650, arrivals 153/126. -/
theorem cell5_arrivals :
    iter 153 20645650 = 1 ∧ iter 126 185810849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20645650 ↔ P 185810849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 20645650 ≠ iter k 185810849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 560: u = 99 + 560*128 = 71779, B = 41344786, arrivals 127/119. -/
theorem cell6_arrivals :
    iter 127 41344786 = 1 ∧ iter 119 372103073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41344786 ↔ P 372103073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 41344786 = iter 126 372103073 := by
  decide +kernel
/-- Cell 7 at j = 560: u = 35 + 560*256 = 143395, B = 82595602, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 82595602 = 1 ∧ iter 82 743360417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82595602 ↔ P 743360417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8268887. -/
theorem cell7_meet : iter 16 82595602 = iter 16 743360417 := by
  decide +kernel
/-- Cell 8 at j = 560: u = 419 + 560*512 = 287139, B = 165392146, arrivals 213/213. -/
theorem cell8_arrivals :
    iter 213 165392146 = 1 ∧ iter 213 1488529313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165392146 ↔ P 1488529313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 12418418. -/
theorem cell8_meet : iter 18 165392146 = iter 18 1488529313 := by
  decide +kernel
/-- Cell 9 at j = 560: u = 675 + 560*1024 = 574115, B = 330690322, arrivals 122/111. -/
theorem cell9_arrivals :
    iter 122 330690322 = 1 ∧ iter 111 2976212897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330690322 ↔ P 2976212897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 330690322 ≠ iter k 2976212897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 560: u = 163 + 560*2048 = 1147043, B = 660696850, arrivals 93/150. -/
theorem cell10_arrivals :
    iter 93 660696850 = 1 ∧ iter 150 5946271649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660696850 ↔ P 5946271649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 660696850 ≠ iter k 5946271649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 560: u = 1187 + 560*4096 = 2294947, B = 1321889554, arrivals 132/170. -/
theorem cell11_arrivals :
    iter 132 1321889554 = 1 ∧ iter 170 11897005985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1321889554 ↔ P 11897005985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 1321889554 = iter 169 11897005985 := by
  decide +kernel
/-- Cell 12 at j = 560: u = 7331 + 560*8192 = 4594851, B = 2646634258, arrivals 87/190. -/
theorem cell12_arrivals :
    iter 87 2646634258 = 1 ∧ iter 190 23819708321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2646634258 ↔ P 23819708321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2646634258 ≠ iter k 23819708321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 560: u = 3235 + 560*16384 = 9178275, B = 5286686482, arrivals 134/134. -/
theorem cell13_arrivals :
    iter 134 5286686482 = 1 ∧ iter 134 47580178337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5286686482 ↔ P 47580178337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 13427309. -/
theorem cell13_meet : iter 53 5286686482 = iter 53 47580178337 := by
  decide +kernel
/-- Cell 14 at j = 560: u = 11427 + 560*32768 = 18361507, B = 10576228114, arrivals 219/219. -/
theorem cell14_arrivals :
    iter 219 10576228114 = 1 ∧ iter 219 95186053025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10576228114 ↔ P 95186053025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 11938610. -/
theorem cell14_meet : iter 51 10576228114 = iter 51 95186053025 := by
  decide +kernel
/-- Cell 16 at j = 560: u = 27811 + 560*131072 = 73428131, B = 42294603538, arrivals 102/240. -/
theorem cell16_arrivals :
    iter 102 42294603538 = 1 ∧ iter 240 380651431841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42294603538 ↔ P 380651431841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 239, value 2. -/
theorem cell16_meet : iter 239 42294603538 = iter 239 380651431841 := by
  decide +kernel
/-- Cell 17 at j = 560: u = 224419 + 560*262144 = 147025059, B = 84686434066, arrivals 119/157. -/
theorem cell17_arrivals :
    iter 119 84686434066 = 1 ∧ iter 157 762177906593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84686434066 ↔ P 762177906593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 84686434066 = iter 156 762177906593 := by
  decide +kernel
/-- Cell 18 at j = 560: u = 93347 + 560*524288 = 293694627, B = 169168105234, arrivals 150/158. -/
theorem cell18_arrivals :
    iter 150 169168105234 = 1 ∧ iter 158 1522512947105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169168105234 ↔ P 1522512947105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 157, value 2. -/
theorem cell18_meet : iter 157 169168105234 = iter 157 1522512947105 := by
  decide +kernel
/-- Cell 28 at j = 560: u = 409824419 + 560*452984832 = 254081330339, B = 146350846275346, arrivals 209/247. -/
theorem cell28_arrivals :
    iter 209 146350846275346 = 1 ∧ iter 247 1317157616478113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146350846275346 ↔ P 1317157616478113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 146350846275346 = iter 246 1317157616478113 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 560: [2, 5, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2584594 ≠ iter k 23261345 ∧
    iter k 20645650 ≠ iter k 185810849 ∧
    iter k 330690322 ≠ iter k 2976212897 ∧
    iter k 660696850 ≠ iter k 5946271649 ∧
    iter k 2646634258 ≠ iter k 23819708321 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ560
