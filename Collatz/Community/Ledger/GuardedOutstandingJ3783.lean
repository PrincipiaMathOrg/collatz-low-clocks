set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3783.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3783, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3783 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3783.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3783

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










/-- Cell 0 at j = 3783: u = 0 + 3783*2 = 7566, B = 4358098, arrivals 176/84. -/
theorem cell0_arrivals :
    iter 176 4358098 = 1 ∧ iter 84 39222881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4358098 ↔ P 39222881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 4358098 = iter 175 39222881 := by
  decide +kernel
/-- Cell 1 at j = 3783: u = 1 + 3783*4 = 15133, B = 8716690, arrivals 112/150. -/
theorem cell1_arrivals :
    iter 112 8716690 = 1 ∧ iter 150 78450209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8716690 ↔ P 78450209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 8716690 = iter 149 78450209 := by
  decide +kernel
/-- Cell 2 at j = 3783: u = 7 + 3783*8 = 30271, B = 17436178, arrivals 86/121. -/
theorem cell2_arrivals :
    iter 86 17436178 = 1 ∧ iter 121 156925601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17436178 ↔ P 156925601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17436178 ≠ iter k 156925601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3783: u = 11 + 3783*16 = 60539, B = 34870546, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 34870546 = 1 ∧ iter 141 313834913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34870546 ↔ P 313834913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 31529. -/
theorem cell3_meet : iter 64 34870546 = iter 64 313834913 := by
  decide +kernel
/-- Cell 4 at j = 3783: u = 19 + 3783*32 = 121075, B = 69739282, arrivals 85/161. -/
theorem cell4_arrivals :
    iter 85 69739282 = 1 ∧ iter 161 627653537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69739282 ↔ P 627653537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 69739282 = iter 160 627653537 := by
  decide +kernel
/-- Cell 5 at j = 3783: u = 3 + 3783*64 = 242115, B = 139458322, arrivals 151/162. -/
theorem cell5_arrivals :
    iter 151 139458322 = 1 ∧ iter 162 1255124897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139458322 ↔ P 1255124897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 139458322 ≠ iter k 1255124897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3783: u = 99 + 3783*128 = 484323, B = 278970130, arrivals 163/144. -/
theorem cell6_arrivals :
    iter 163 278970130 = 1 ∧ iter 144 2510731169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278970130 ↔ P 2510731169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278970130 ≠ iter k 2510731169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3783: u = 35 + 3783*256 = 968483, B = 557846290, arrivals 164/80. -/
theorem cell7_arrivals :
    iter 164 557846290 = 1 ∧ iter 80 5020616609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557846290 ↔ P 5020616609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 163, value 2. -/
theorem cell7_meet : iter 163 557846290 = iter 163 5020616609 := by
  decide +kernel
/-- Cell 8 at j = 3783: u = 419 + 3783*512 = 1937315, B = 1115893522, arrivals 57/184. -/
theorem cell8_arrivals :
    iter 57 1115893522 = 1 ∧ iter 184 10043041697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115893522 ↔ P 10043041697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1115893522 ≠ iter k 10043041697 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3783: u = 675 + 3783*1024 = 3874467, B = 2231693074, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2231693074 = 1 ∧ iter 147 20085237665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2231693074 ↔ P 20085237665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 22367360. -/
theorem cell9_meet : iter 32 2231693074 = iter 32 20085237665 := by
  decide +kernel
/-- Cell 10 at j = 3783: u = 163 + 3783*2048 = 7747747, B = 4462702354, arrivals 75/129. -/
theorem cell10_arrivals :
    iter 75 4462702354 = 1 ∧ iter 129 40164321185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4462702354 ↔ P 40164321185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 4462702354 = iter 128 40164321185 := by
  decide +kernel
/-- Cell 11 at j = 3783: u = 1187 + 3783*4096 = 15496355, B = 8925900562, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 8925900562 = 1 ∧ iter 157 80333105057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8925900562 ↔ P 80333105057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 13434257. -/
theorem cell11_meet : iter 49 8925900562 = iter 49 80333105057 := by
  decide +kernel
/-- Cell 12 at j = 3783: u = 7331 + 3783*8192 = 30997667, B = 17854656274, arrivals 96/93. -/
theorem cell12_arrivals :
    iter 96 17854656274 = 1 ∧ iter 93 160691906465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17854656274 ↔ P 160691906465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17854656274 ≠ iter k 160691906465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3783: u = 3235 + 3783*16384 = 61983907, B = 35702730514, arrivals 132/159. -/
theorem cell13_arrivals :
    iter 132 35702730514 = 1 ∧ iter 159 321324574625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35702730514 ↔ P 321324574625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35702730514 ≠ iter k 321324574625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3783: u = 11427 + 3783*32768 = 123972771, B = 71408316178, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 71408316178 = 1 ∧ iter 160 642674845601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71408316178 ↔ P 642674845601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 137, value 344. -/
theorem cell14_meet : iter 137 71408316178 = iter 137 642674845601 := by
  decide +kernel
/-- Cell 16 at j = 3783: u = 27811 + 3783*131072 = 495873187, B = 285622955794, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 285622955794 = 1 ∧ iter 162 2570606602145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285622955794 ↔ P 2570606602145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 954227810. -/
theorem cell16_meet : iter 32 285622955794 = iter 32 2570606602145 := by
  decide +kernel
/-- Cell 17 at j = 3783: u = 224419 + 3783*262144 = 991915171, B = 571343138578, arrivals 136/163. -/
theorem cell17_arrivals :
    iter 136 571343138578 = 1 ∧ iter 163 5142088247201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571343138578 ↔ P 5142088247201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 571343138578 ≠ iter k 5142088247201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3783: u = 93347 + 3783*524288 = 1983474851, B = 1142481514258, arrivals 194/164. -/
theorem cell18_arrivals :
    iter 194 1142481514258 = 1 ∧ iter 164 10282333628321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142481514258 ↔ P 10282333628321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1142481514258 = iter 193 10282333628321 := by
  decide +kernel
/-- Cell 28 at j = 3783: u = 409824419 + 3783*452984832 = 1714051443875, B = 987293631672082, arrivals 237/169. -/
theorem cell28_arrivals :
    iter 237 987293631672082 = 1 ∧ iter 169 8885642685048737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987293631672082 ↔ P 8885642685048737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 987293631672082 = iter 236 8885642685048737 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3783: [2, 5, 6, 8, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17436178 ≠ iter k 156925601 ∧
    iter k 139458322 ≠ iter k 1255124897 ∧
    iter k 278970130 ≠ iter k 2510731169 ∧
    iter k 1115893522 ≠ iter k 10043041697 ∧
    iter k 17854656274 ≠ iter k 160691906465 ∧
    iter k 35702730514 ≠ iter k 321324574625 ∧
    iter k 571343138578 ≠ iter k 5142088247201 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3783
