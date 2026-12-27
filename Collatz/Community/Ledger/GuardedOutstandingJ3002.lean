set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3002.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3002, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3002 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3002.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3002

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










/-- Cell 0 at j = 3002: u = 0 + 3002*2 = 6004, B = 3458386, arrivals 120/209. -/
theorem cell0_arrivals :
    iter 120 3458386 = 1 ∧ iter 209 31125473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3458386 ↔ P 31125473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3458386 ≠ iter k 31125473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3002: u = 1 + 3002*4 = 12009, B = 6917266, arrivals 99/72. -/
theorem cell1_arrivals :
    iter 99 6917266 = 1 ∧ iter 72 62255393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6917266 ↔ P 62255393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6917266 ≠ iter k 62255393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3002: u = 7 + 3002*8 = 24023, B = 13837330, arrivals 127/119. -/
theorem cell2_arrivals :
    iter 127 13837330 = 1 ∧ iter 119 124535969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13837330 ↔ P 124535969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13837330 = iter 126 124535969 := by
  decide +kernel
/-- Cell 3 at j = 3002: u = 11 + 3002*16 = 48043, B = 27672850, arrivals 120/123. -/
theorem cell3_arrivals :
    iter 120 27672850 = 1 ∧ iter 123 249055649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27672850 ↔ P 249055649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27672850 ≠ iter k 249055649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3002: u = 19 + 3002*32 = 96083, B = 55343890, arrivals 129/121. -/
theorem cell4_arrivals :
    iter 129 55343890 = 1 ∧ iter 121 498095009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55343890 ↔ P 498095009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 55343890 = iter 128 498095009 := by
  decide +kernel
/-- Cell 5 at j = 3002: u = 3 + 3002*64 = 192131, B = 110667538, arrivals 187/214. -/
theorem cell5_arrivals :
    iter 187 110667538 = 1 ∧ iter 214 996007841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110667538 ↔ P 996007841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 110667538 ≠ iter k 996007841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3002: u = 99 + 3002*128 = 384355, B = 221388562, arrivals 169/142. -/
theorem cell6_arrivals :
    iter 169 221388562 = 1 ∧ iter 142 1992497057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221388562 ↔ P 1992497057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 221388562 ≠ iter k 1992497057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3002: u = 35 + 3002*256 = 768547, B = 442683154, arrivals 216/143. -/
theorem cell7_arrivals :
    iter 216 442683154 = 1 ∧ iter 143 3984148385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442683154 ↔ P 3984148385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 442683154 ≠ iter k 3984148385 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3002: u = 419 + 3002*512 = 1537443, B = 885567250, arrivals 128/171. -/
theorem cell8_arrivals :
    iter 128 885567250 = 1 ∧ iter 171 7970105249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885567250 ↔ P 7970105249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 885567250 ≠ iter k 7970105249 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3002: u = 675 + 3002*1024 = 3074723, B = 1771040530, arrivals 237/145. -/
theorem cell9_arrivals :
    iter 237 1771040530 = 1 ∧ iter 145 15939364769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1771040530 ↔ P 15939364769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 236, value 2. -/
theorem cell9_meet : iter 236 1771040530 = iter 236 15939364769 := by
  decide +kernel
/-- Cell 10 at j = 3002: u = 163 + 3002*2048 = 6148259, B = 3541397266, arrivals 81/219. -/
theorem cell10_arrivals :
    iter 81 3541397266 = 1 ∧ iter 219 31872575393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3541397266 ↔ P 31872575393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3541397266 = iter 218 31872575393 := by
  decide +kernel
/-- Cell 11 at j = 3002: u = 1187 + 3002*4096 = 12297379, B = 7083290386, arrivals 220/128. -/
theorem cell11_arrivals :
    iter 220 7083290386 = 1 ∧ iter 128 63749613473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7083290386 ↔ P 63749613473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 7083290386 = iter 219 63749613473 := by
  decide +kernel
/-- Cell 12 at j = 3002: u = 7331 + 3002*8192 = 24599715, B = 14169435922, arrivals 148/156. -/
theorem cell12_arrivals :
    iter 148 14169435922 = 1 ∧ iter 156 127524923297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14169435922 ↔ P 127524923297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 14169435922 = iter 155 127524923297 := by
  decide +kernel
/-- Cell 13 at j = 3002: u = 3235 + 3002*16384 = 49188003, B = 28332289810, arrivals 149/241. -/
theorem cell13_arrivals :
    iter 149 28332289810 = 1 ∧ iter 241 254990608289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28332289810 ↔ P 254990608289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 240, value 2. -/
theorem cell13_meet : iter 240 28332289810 = iter 240 254990608289 := by
  decide +kernel
/-- Cell 14 at j = 3002: u = 11427 + 3002*32768 = 98380963, B = 56667434770, arrivals 158/166. -/
theorem cell14_arrivals :
    iter 158 56667434770 = 1 ∧ iter 166 510006912929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56667434770 ↔ P 510006912929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 56667434770 = iter 165 510006912929 := by
  decide +kernel
/-- Cell 16 at j = 3002: u = 27811 + 3002*131072 = 393505955, B = 226659430162, arrivals 168/271. -/
theorem cell16_arrivals :
    iter 168 226659430162 = 1 ∧ iter 271 2039934871457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226659430162 ↔ P 2039934871457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 226659430162 ≠ iter k 2039934871457 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3002: u = 224419 + 3002*262144 = 787180707, B = 453416087314, arrivals 153/188. -/
theorem cell17_arrivals :
    iter 153 453416087314 = 1 ∧ iter 188 4080744785825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453416087314 ↔ P 4080744785825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 453416087314 ≠ iter k 4080744785825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3002: u = 93347 + 3002*524288 = 1574005923, B = 906627411730, arrivals 227/227. -/
theorem cell18_arrivals :
    iter 227 906627411730 = 1 ∧ iter 227 8159646705569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906627411730 ↔ P 8159646705569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 47. -/
theorem cell18_meet : iter 161 906627411730 = iter 161 8159646705569 := by
  decide +kernel
/-- Cell 28 at j = 3002: u = 409824419 + 3002*452984832 = 1360270290083, B = 783515687087890, arrivals 243/227. -/
theorem cell28_arrivals :
    iter 243 783515687087890 = 1 ∧ iter 227 7051641183791009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783515687087890 ↔ P 7051641183791009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 242, value 2. -/
theorem cell28_meet : iter 242 783515687087890 = iter 242 7051641183791009 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3002: [0, 1, 3, 5, 6, 7, 8, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3458386 ≠ iter k 31125473 ∧
    iter k 6917266 ≠ iter k 62255393 ∧
    iter k 27672850 ≠ iter k 249055649 ∧
    iter k 110667538 ≠ iter k 996007841 ∧
    iter k 221388562 ≠ iter k 1992497057 ∧
    iter k 442683154 ≠ iter k 3984148385 ∧
    iter k 885567250 ≠ iter k 7970105249 ∧
    iter k 226659430162 ≠ iter k 2039934871457 ∧
    iter k 453416087314 ≠ iter k 4080744785825 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3002
