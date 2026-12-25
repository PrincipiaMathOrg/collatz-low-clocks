set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1704.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1704, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1704 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1704.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1704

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










/-- Cell 0 at j = 1704: u = 0 + 1704*2 = 3408, B = 1963090, arrivals 64/140. -/
theorem cell0_arrivals :
    iter 64 1963090 = 1 ∧ iter 140 17667809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1963090 ↔ P 17667809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 1963090 = iter 139 17667809 := by
  decide +kernel
/-- Cell 1 at j = 1704: u = 1 + 1704*4 = 6817, B = 3926674, arrivals 103/68. -/
theorem cell1_arrivals :
    iter 103 3926674 = 1 ∧ iter 68 35340065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3926674 ↔ P 35340065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3926674 ≠ iter k 35340065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1704: u = 7 + 1704*8 = 13639, B = 7856146, arrivals 131/188. -/
theorem cell2_arrivals :
    iter 131 7856146 = 1 ∧ iter 188 70705313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7856146 ↔ P 70705313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7856146 ≠ iter k 70705313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1704: u = 11 + 1704*16 = 27275, B = 15710482, arrivals 67/135. -/
theorem cell3_arrivals :
    iter 67 15710482 = 1 ∧ iter 135 141394337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15710482 ↔ P 141394337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 134, value 2. -/
theorem cell3_meet : iter 134 15710482 = iter 134 141394337 := by
  decide +kernel
/-- Cell 4 at j = 1704: u = 19 + 1704*32 = 54547, B = 31419154, arrivals 144/106. -/
theorem cell4_arrivals :
    iter 144 31419154 = 1 ∧ iter 106 282772385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31419154 ↔ P 282772385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 31419154 = iter 143 282772385 := by
  decide +kernel
/-- Cell 5 at j = 1704: u = 3 + 1704*64 = 109059, B = 62818066, arrivals 107/72. -/
theorem cell5_arrivals :
    iter 107 62818066 = 1 ∧ iter 72 565362593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62818066 ↔ P 565362593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 62818066 ≠ iter k 565362593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1704: u = 99 + 1704*128 = 218211, B = 125689618, arrivals 108/165. -/
theorem cell6_arrivals :
    iter 108 125689618 = 1 ∧ iter 165 1131206561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125689618 ↔ P 1131206561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 125689618 ≠ iter k 1131206561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1704: u = 35 + 1704*256 = 436259, B = 251285266, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 251285266 = 1 ∧ iter 136 2261567393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251285266 ↔ P 2261567393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25156901. -/
theorem cell7_meet : iter 16 251285266 = iter 16 2261567393 := by
  decide +kernel
/-- Cell 8 at j = 1704: u = 419 + 1704*512 = 872867, B = 502771474, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 502771474 = 1 ∧ iter 129 4524943265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502771474 ↔ P 4524943265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 37750439. -/
theorem cell8_meet : iter 18 502771474 = iter 18 4524943265 := by
  decide +kernel
/-- Cell 9 at j = 1704: u = 675 + 1704*1024 = 1745571, B = 1005448978, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 1005448978 = 1 ∧ iter 111 9049040801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005448978 ↔ P 9049040801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 71660153. -/
theorem cell9_meet : iter 26 1005448978 = iter 26 9049040801 := by
  decide +kernel
/-- Cell 10 at j = 1704: u = 163 + 1704*2048 = 3489955, B = 2010214162, arrivals 139/169. -/
theorem cell10_arrivals :
    iter 139 2010214162 = 1 ∧ iter 169 18091927457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2010214162 ↔ P 18091927457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 2010214162 = iter 168 18091927457 := by
  decide +kernel
/-- Cell 11 at j = 1704: u = 1187 + 1704*4096 = 6980771, B = 4020924178, arrivals 151/151. -/
theorem cell11_arrivals :
    iter 151 4020924178 = 1 ∧ iter 151 36188317601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4020924178 ↔ P 36188317601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 73, value 2369. -/
theorem cell11_meet : iter 73 4020924178 = iter 73 36188317601 := by
  decide +kernel
/-- Cell 12 at j = 1704: u = 7331 + 1704*8192 = 13966499, B = 8044703506, arrivals 95/133. -/
theorem cell12_arrivals :
    iter 95 8044703506 = 1 ∧ iter 133 72402331553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8044703506 ↔ P 72402331553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 132, value 2. -/
theorem cell12_meet : iter 132 8044703506 = iter 132 72402331553 := by
  decide +kernel
/-- Cell 13 at j = 1704: u = 3235 + 1704*16384 = 27921571, B = 16082824978, arrivals 142/180. -/
theorem cell13_arrivals :
    iter 142 16082824978 = 1 ∧ iter 180 144745424801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16082824978 ↔ P 144745424801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 16082824978 = iter 179 144745424801 := by
  decide +kernel
/-- Cell 14 at j = 1704: u = 11427 + 1704*32768 = 55848099, B = 32168505106, arrivals 173/173. -/
theorem cell14_arrivals :
    iter 173 32168505106 = 1 ∧ iter 173 289516545953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32168505106 ↔ P 289516545953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 66, value 9974. -/
theorem cell14_meet : iter 66 32168505106 = iter 66 289516545953 := by
  decide +kernel
/-- Cell 16 at j = 1704: u = 27811 + 1704*131072 = 223374499, B = 128663711506, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 128663711506 = 1 ∧ iter 175 1157973403553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128663711506 ↔ P 1157973403553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 387300143. -/
theorem cell16_meet : iter 48 128663711506 = iter 48 1157973403553 := by
  decide +kernel
/-- Cell 17 at j = 1704: u = 224419 + 1704*262144 = 446917795, B = 257424650002, arrivals 176/138. -/
theorem cell17_arrivals :
    iter 176 257424650002 = 1 ∧ iter 138 2316821850017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257424650002 ↔ P 2316821850017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 257424650002 = iter 175 2316821850017 := by
  decide +kernel
/-- Cell 18 at j = 1704: u = 93347 + 1704*524288 = 893480099, B = 514644537106, arrivals 177/204. -/
theorem cell18_arrivals :
    iter 177 514644537106 = 1 ∧ iter 204 4631800833953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514644537106 ↔ P 4631800833953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 514644537106 ≠ iter k 4631800833953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1704: u = 409824419 + 1704*452984832 = 772295978147, B = 444842483412754, arrivals 204/190. -/
theorem cell28_arrivals :
    iter 204 444842483412754 = 1 ∧ iter 190 4003582350714785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444842483412754 ↔ P 4003582350714785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 203, value 2. -/
theorem cell28_meet : iter 203 444842483412754 = iter 203 4003582350714785 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1704: [1, 2, 5, 6, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3926674 ≠ iter k 35340065 ∧
    iter k 7856146 ≠ iter k 70705313 ∧
    iter k 62818066 ≠ iter k 565362593 ∧
    iter k 125689618 ≠ iter k 1131206561 ∧
    iter k 514644537106 ≠ iter k 4631800833953 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1704
