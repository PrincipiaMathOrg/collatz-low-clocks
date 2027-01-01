set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3316.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3316, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3316 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3316.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3316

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










/-- Cell 0 at j = 3316: u = 0 + 3316*2 = 6632, B = 3820114, arrivals 141/141. -/
theorem cell0_arrivals :
    iter 141 3820114 = 1 ∧ iter 141 34381025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3820114 ↔ P 34381025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 4151. -/
theorem cell0_meet : iter 78 3820114 = iter 78 34381025 := by
  decide +kernel
/-- Cell 1 at j = 3316: u = 1 + 3316*4 = 13265, B = 7640722, arrivals 85/142. -/
theorem cell1_arrivals :
    iter 85 7640722 = 1 ∧ iter 142 68766497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7640722 ↔ P 68766497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7640722 ≠ iter k 68766497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3316: u = 7 + 3316*8 = 26535, B = 15284242, arrivals 200/89. -/
theorem cell2_arrivals :
    iter 200 15284242 = 1 ∧ iter 89 137558177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15284242 ↔ P 137558177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15284242 ≠ iter k 137558177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3316: u = 11 + 3316*16 = 53067, B = 30566674, arrivals 144/106. -/
theorem cell3_arrivals :
    iter 144 30566674 = 1 ∧ iter 106 275100065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30566674 ↔ P 275100065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 30566674 = iter 143 275100065 := by
  decide +kernel
/-- Cell 4 at j = 3316: u = 19 + 3316*32 = 106131, B = 61131538, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 61131538 = 1 ∧ iter 137 550183841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61131538 ↔ P 550183841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 968213. -/
theorem cell4_meet : iter 25 61131538 = iter 25 550183841 := by
  decide +kernel
/-- Cell 5 at j = 3316: u = 3 + 3316*64 = 212227, B = 122242834, arrivals 203/146. -/
theorem cell5_arrivals :
    iter 203 122242834 = 1 ∧ iter 146 1100185505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122242834 ↔ P 1100185505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122242834 ≠ iter k 1100185505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3316: u = 99 + 3316*128 = 424547, B = 244539154, arrivals 109/147. -/
theorem cell6_arrivals :
    iter 109 244539154 = 1 ∧ iter 147 2200852385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244539154 ↔ P 2200852385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 244539154 = iter 146 2200852385 := by
  decide +kernel
/-- Cell 7 at j = 3316: u = 35 + 3316*256 = 848931, B = 488984338, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 488984338 = 1 ∧ iter 167 4400859041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488984338 ↔ P 4400859041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48953648. -/
theorem cell7_meet : iter 16 488984338 = iter 16 4400859041 := by
  decide +kernel
/-- Cell 8 at j = 3316: u = 419 + 3316*512 = 1698211, B = 978169618, arrivals 114/111. -/
theorem cell8_arrivals :
    iter 114 978169618 = 1 ∧ iter 111 8803526561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978169618 ↔ P 8803526561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 978169618 ≠ iter k 8803526561 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3316: u = 675 + 3316*1024 = 3396259, B = 1956245266, arrivals 234/150. -/
theorem cell9_arrivals :
    iter 234 1956245266 = 1 ∧ iter 150 17606207393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1956245266 ↔ P 17606207393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 233, value 2. -/
theorem cell9_meet : iter 233 1956245266 = iter 233 17606207393 := by
  decide +kernel
/-- Cell 10 at j = 3316: u = 163 + 3316*2048 = 6791331, B = 3911806738, arrivals 151/189. -/
theorem cell10_arrivals :
    iter 151 3911806738 = 1 ∧ iter 189 35206260641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3911806738 ↔ P 35206260641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3911806738 = iter 188 35206260641 := by
  decide +kernel
/-- Cell 11 at j = 3316: u = 1187 + 3316*4096 = 13583523, B = 7824109330, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7824109330 = 1 ∧ iter 125 70416983969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7824109330 ↔ P 70416983969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 82613081. -/
theorem cell11_meet : iter 24 7824109330 = iter 24 70416983969 := by
  decide +kernel
/-- Cell 12 at j = 3316: u = 7331 + 3316*8192 = 27172003, B = 15651073810, arrivals 180/191. -/
theorem cell12_arrivals :
    iter 180 15651073810 = 1 ∧ iter 191 140859664289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15651073810 ↔ P 140859664289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15651073810 ≠ iter k 140859664289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3316: u = 3235 + 3316*16384 = 54332579, B = 31295565586, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 31295565586 = 1 ∧ iter 154 281660090273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31295565586 ↔ P 281660090273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 211961459. -/
theorem cell13_meet : iter 50 31295565586 = iter 50 281660090273 := by
  decide +kernel
/-- Cell 14 at j = 3316: u = 11427 + 3316*32768 = 108670115, B = 62593986322, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 62593986322 = 1 ∧ iter 193 563345876897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62593986322 ↔ P 563345876897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 156838556. -/
theorem cell14_meet : iter 34 62593986322 = iter 34 563345876897 := by
  decide +kernel
/-- Cell 16 at j = 3316: u = 27811 + 3316*131072 = 434662563, B = 250365636370, arrivals 298/103. -/
theorem cell16_arrivals :
    iter 298 250365636370 = 1 ∧ iter 103 2253290727329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250365636370 ↔ P 2253290727329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 250365636370 ≠ iter k 2253290727329 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3316: u = 224419 + 3316*262144 = 869493923, B = 500828499730, arrivals 123/158. -/
theorem cell17_arrivals :
    iter 123 500828499730 = 1 ∧ iter 158 4507456497569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500828499730 ↔ P 4507456497569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 500828499730 ≠ iter k 4507456497569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3316: u = 93347 + 3316*524288 = 1738632355, B = 1001452236562, arrivals 124/170. -/
theorem cell18_arrivals :
    iter 124 1001452236562 = 1 ∧ iter 170 9013070129057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001452236562 ↔ P 9013070129057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 1001452236562 = iter 169 9013070129057 := by
  decide +kernel
/-- Cell 28 at j = 3316: u = 409824419 + 3316*452984832 = 1502507527331, B = 865444335742738, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 865444335742738 = 1 ∧ iter 191 7788999021684641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865444335742738 ↔ P 7788999021684641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 123781897460. -/
theorem cell28_meet : iter 73 865444335742738 = iter 73 7788999021684641 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3316: [1, 2, 5, 8, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7640722 ≠ iter k 68766497 ∧
    iter k 15284242 ≠ iter k 137558177 ∧
    iter k 122242834 ≠ iter k 1100185505 ∧
    iter k 978169618 ≠ iter k 8803526561 ∧
    iter k 15651073810 ≠ iter k 140859664289 ∧
    iter k 250365636370 ≠ iter k 2253290727329 ∧
    iter k 500828499730 ≠ iter k 4507456497569 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3316
