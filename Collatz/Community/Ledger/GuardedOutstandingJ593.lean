set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 593.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 593, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 593 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 593.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ593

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










/-- Cell 0 at j = 593: u = 0 + 593*2 = 1186, B = 683218, arrivals 148/167. -/
theorem cell0_arrivals :
    iter 148 683218 = 1 ∧ iter 167 6148961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683218 ↔ P 6148961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 683218 ≠ iter k 6148961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 593: u = 1 + 593*4 = 2373, B = 1366930, arrivals 73/76. -/
theorem cell1_arrivals :
    iter 73 1366930 = 1 ∧ iter 76 12302369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1366930 ↔ P 12302369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1366930 ≠ iter k 12302369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 593: u = 7 + 593*8 = 4751, B = 2736658, arrivals 85/85. -/
theorem cell2_arrivals :
    iter 85 2736658 = 1 ∧ iter 85 24629921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2736658 ↔ P 24629921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 131807. -/
theorem cell2_meet : iter 44 2736658 = iter 44 24629921 := by
  decide +kernel
/-- Cell 3 at j = 593: u = 11 + 593*16 = 9499, B = 5471506, arrivals 94/124. -/
theorem cell3_arrivals :
    iter 94 5471506 = 1 ∧ iter 124 49243553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5471506 ↔ P 49243553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 5471506 = iter 123 49243553 := by
  decide +kernel
/-- Cell 4 at j = 593: u = 19 + 593*32 = 18995, B = 10941202, arrivals 144/76. -/
theorem cell4_arrivals :
    iter 144 10941202 = 1 ∧ iter 76 98470817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10941202 ↔ P 98470817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 10941202 = iter 143 98470817 := by
  decide +kernel
/-- Cell 5 at j = 593: u = 3 + 593*64 = 37955, B = 21862162, arrivals 126/80. -/
theorem cell5_arrivals :
    iter 126 21862162 = 1 ∧ iter 80 196759457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21862162 ↔ P 196759457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 125, value 2. -/
theorem cell5_meet : iter 125 21862162 = iter 125 196759457 := by
  decide +kernel
/-- Cell 6 at j = 593: u = 99 + 593*128 = 76003, B = 43777810, arrivals 219/78. -/
theorem cell6_arrivals :
    iter 219 43777810 = 1 ∧ iter 78 394000289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43777810 ↔ P 394000289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 43777810 ≠ iter k 394000289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 593: u = 35 + 593*256 = 151843, B = 87461650, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 87461650 = 1 ∧ iter 136 787154849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87461650 ↔ P 787154849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 13134062. -/
theorem cell7_meet : iter 17 87461650 = iter 17 787154849 := by
  decide +kernel
/-- Cell 8 at j = 593: u = 419 + 593*512 = 304035, B = 175124242, arrivals 99/121. -/
theorem cell8_arrivals :
    iter 99 175124242 = 1 ∧ iter 121 1576118177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175124242 ↔ P 1576118177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 120, value 2. -/
theorem cell8_meet : iter 120 175124242 = iter 120 1576118177 := by
  decide +kernel
/-- Cell 9 at j = 593: u = 675 + 593*1024 = 607907, B = 350154514, arrivals 119/149. -/
theorem cell9_arrivals :
    iter 119 350154514 = 1 ∧ iter 149 3151390625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350154514 ↔ P 3151390625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 350154514 = iter 148 3151390625 := by
  decide +kernel
/-- Cell 10 at j = 593: u = 163 + 593*2048 = 1214627, B = 699625234, arrivals 131/177. -/
theorem cell10_arrivals :
    iter 131 699625234 = 1 ∧ iter 177 6296627105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699625234 ↔ P 6296627105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 699625234 = iter 176 6296627105 := by
  decide +kernel
/-- Cell 11 at j = 593: u = 1187 + 593*4096 = 2430115, B = 1399746322, arrivals 224/224. -/
theorem cell11_arrivals :
    iter 224 1399746322 = 1 ∧ iter 224 12597716897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1399746322 ↔ P 12597716897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 35995628. -/
theorem cell11_meet : iter 56 1399746322 = iter 56 12597716897 := by
  decide +kernel
/-- Cell 12 at j = 593: u = 7331 + 593*8192 = 4865187, B = 2802347794, arrivals 95/160. -/
theorem cell12_arrivals :
    iter 95 2802347794 = 1 ∧ iter 160 25221130145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2802347794 ↔ P 25221130145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2802347794 ≠ iter k 25221130145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 593: u = 3235 + 593*16384 = 9718947, B = 5598113554, arrivals 142/226. -/
theorem cell13_arrivals :
    iter 142 5598113554 = 1 ∧ iter 226 50383021985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5598113554 ↔ P 50383021985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 225, value 2. -/
theorem cell13_meet : iter 225 5598113554 = iter 225 50383021985 := by
  decide +kernel
/-- Cell 14 at j = 593: u = 11427 + 593*32768 = 19442851, B = 11199082258, arrivals 227/227. -/
theorem cell14_arrivals :
    iter 227 11199082258 = 1 ∧ iter 227 100791740321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11199082258 ↔ P 100791740321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 39953999. -/
theorem cell14_meet : iter 43 11199082258 = iter 43 100791740321 := by
  decide +kernel
/-- Cell 16 at j = 593: u = 27811 + 593*131072 = 77753507, B = 44786020114, arrivals 164/156. -/
theorem cell16_arrivals :
    iter 164 44786020114 = 1 ∧ iter 156 403074181025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44786020114 ↔ P 403074181025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 44786020114 = iter 163 403074181025 := by
  decide +kernel
/-- Cell 17 at j = 593: u = 224419 + 593*262144 = 155675811, B = 89669267218, arrivals 230/108. -/
theorem cell17_arrivals :
    iter 230 89669267218 = 1 ∧ iter 108 807023404961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89669267218 ↔ P 807023404961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 89669267218 = iter 229 807023404961 := by
  decide +kernel
/-- Cell 18 at j = 593: u = 93347 + 593*524288 = 310996131, B = 179133771538, arrivals 139/212. -/
theorem cell18_arrivals :
    iter 139 179133771538 = 1 ∧ iter 212 1612203943841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179133771538 ↔ P 1612203943841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 179133771538 ≠ iter k 1612203943841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 593: u = 409824419 + 593*452984832 = 269029829795, B = 154961181962002, arrivals 133/133. -/
theorem cell28_arrivals :
    iter 133 154961181962002 = 1 ∧ iter 133 1394650637658017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154961181962002 ↔ P 1394650637658017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 6825204866. -/
theorem cell28_meet : iter 43 154961181962002 = iter 43 1394650637658017 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 593: [0, 1, 6, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 683218 ≠ iter k 6148961 ∧
    iter k 1366930 ≠ iter k 12302369 ∧
    iter k 43777810 ≠ iter k 394000289 ∧
    iter k 2802347794 ≠ iter k 25221130145 ∧
    iter k 179133771538 ≠ iter k 1612203943841 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ593
