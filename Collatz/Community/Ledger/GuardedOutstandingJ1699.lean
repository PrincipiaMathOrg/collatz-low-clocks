set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1699.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1699, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1699 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1699.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1699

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










/-- Cell 0 at j = 1699: u = 0 + 1699*2 = 3398, B = 1957330, arrivals 140/102. -/
theorem cell0_arrivals :
    iter 140 1957330 = 1 ∧ iter 102 17615969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1957330 ↔ P 17615969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 1957330 = iter 139 17615969 := by
  decide +kernel
/-- Cell 1 at j = 1699: u = 1 + 1699*4 = 6797, B = 3915154, arrivals 225/114. -/
theorem cell1_arrivals :
    iter 225 3915154 = 1 ∧ iter 114 35236385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3915154 ↔ P 35236385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3915154 ≠ iter k 35236385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1699: u = 7 + 1699*8 = 13599, B = 7833106, arrivals 66/142. -/
theorem cell2_arrivals :
    iter 66 7833106 = 1 ∧ iter 142 70497953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7833106 ↔ P 70497953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 7833106 = iter 141 70497953 := by
  decide +kernel
/-- Cell 3 at j = 1699: u = 11 + 1699*16 = 27195, B = 15664402, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 15664402 = 1 ∧ iter 132 140979617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15664402 ↔ P 140979617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 44759. -/
theorem cell3_meet : iter 56 15664402 = iter 56 140979617 := by
  decide +kernel
/-- Cell 4 at j = 1699: u = 19 + 1699*32 = 54387, B = 31326994, arrivals 68/106. -/
theorem cell4_arrivals :
    iter 68 31326994 = 1 ∧ iter 106 281942945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31326994 ↔ P 281942945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 105, value 2. -/
theorem cell4_meet : iter 105 31326994 = iter 105 281942945 := by
  decide +kernel
/-- Cell 5 at j = 1699: u = 3 + 1699*64 = 108739, B = 62633746, arrivals 134/107. -/
theorem cell5_arrivals :
    iter 134 62633746 = 1 ∧ iter 107 563703713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62633746 ↔ P 563703713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 62633746 ≠ iter k 563703713 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1699: u = 99 + 1699*128 = 217571, B = 125320978, arrivals 138/119. -/
theorem cell6_arrivals :
    iter 138 125320978 = 1 ∧ iter 119 1127888801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125320978 ↔ P 1127888801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 125320978 ≠ iter k 1127888801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1699: u = 35 + 1699*256 = 434979, B = 250547986, arrivals 123/139. -/
theorem cell7_arrivals :
    iter 123 250547986 = 1 ∧ iter 139 2254931873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250547986 ↔ P 2254931873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 138, value 2. -/
theorem cell7_meet : iter 138 250547986 = iter 138 2254931873 := by
  decide +kernel
/-- Cell 8 at j = 1699: u = 419 + 1699*512 = 870307, B = 501296914, arrivals 148/121. -/
theorem cell8_arrivals :
    iter 148 501296914 = 1 ∧ iter 121 4511672225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501296914 ↔ P 4511672225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 501296914 ≠ iter k 4511672225 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1699: u = 675 + 1699*1024 = 1740451, B = 1002499858, arrivals 138/195. -/
theorem cell9_arrivals :
    iter 138 1002499858 = 1 ∧ iter 195 9022498721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002499858 ↔ P 9022498721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1002499858 ≠ iter k 9022498721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1699: u = 163 + 1699*2048 = 3479715, B = 2004315922, arrivals 161/158. -/
theorem cell10_arrivals :
    iter 161 2004315922 = 1 ∧ iter 158 18038843297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2004315922 ↔ P 18038843297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2004315922 ≠ iter k 18038843297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1699: u = 1187 + 1699*4096 = 6960291, B = 4009127698, arrivals 216/197. -/
theorem cell11_arrivals :
    iter 216 4009127698 = 1 ∧ iter 197 36082149281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4009127698 ↔ P 36082149281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4009127698 ≠ iter k 36082149281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1699: u = 7331 + 1699*8192 = 13925539, B = 8021110546, arrivals 160/144. -/
theorem cell12_arrivals :
    iter 160 8021110546 = 1 ∧ iter 144 72189994913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8021110546 ↔ P 72189994913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 8021110546 = iter 159 72189994913 := by
  decide +kernel
/-- Cell 13 at j = 1699: u = 3235 + 1699*16384 = 27839651, B = 16035639058, arrivals 164/164. -/
theorem cell13_arrivals :
    iter 164 16035639058 = 1 ∧ iter 164 144320751521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16035639058 ↔ P 144320751521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 98, value 36326. -/
theorem cell13_meet : iter 98 16035639058 = iter 98 144320751521 := by
  decide +kernel
/-- Cell 14 at j = 1699: u = 11427 + 1699*32768 = 55684259, B = 32074133266, arrivals 165/154. -/
theorem cell14_arrivals :
    iter 165 32074133266 = 1 ∧ iter 154 288667199393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32074133266 ↔ P 288667199393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32074133266 ≠ iter k 288667199393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1699: u = 27811 + 1699*131072 = 222719139, B = 128286224146, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 128286224146 = 1 ∧ iter 175 1154576017313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128286224146 ↔ P 1154576017313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 380966213. -/
theorem cell16_meet : iter 29 128286224146 = iter 29 1154576017313 := by
  decide +kernel
/-- Cell 17 at j = 1699: u = 224419 + 1699*262144 = 445607075, B = 256669675282, arrivals 119/119. -/
theorem cell17_arrivals :
    iter 119 256669675282 = 1 ∧ iter 119 2310027077537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256669675282 ↔ P 2310027077537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 96, value 1064. -/
theorem cell17_meet : iter 96 256669675282 = iter 96 2310027077537 := by
  decide +kernel
/-- Cell 18 at j = 1699: u = 93347 + 1699*524288 = 890858659, B = 513134587666, arrivals 120/169. -/
theorem cell18_arrivals :
    iter 120 513134587666 = 1 ∧ iter 169 4618211288993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513134587666 ↔ P 4618211288993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 513134587666 ≠ iter k 4618211288993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1699: u = 409824419 + 1699*452984832 = 770031053987, B = 443537887096594, arrivals 274/209. -/
theorem cell28_arrivals :
    iter 274 443537887096594 = 1 ∧ iter 209 3991840983869345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443537887096594 ↔ P 3991840983869345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 443537887096594 ≠ iter k 3991840983869345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1699: [1, 5, 6, 8, 9, 10, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3915154 ≠ iter k 35236385 ∧
    iter k 62633746 ≠ iter k 563703713 ∧
    iter k 125320978 ≠ iter k 1127888801 ∧
    iter k 501296914 ≠ iter k 4511672225 ∧
    iter k 1002499858 ≠ iter k 9022498721 ∧
    iter k 2004315922 ≠ iter k 18038843297 ∧
    iter k 4009127698 ≠ iter k 36082149281 ∧
    iter k 32074133266 ≠ iter k 288667199393 ∧
    iter k 513134587666 ≠ iter k 4618211288993 ∧
    iter k 443537887096594 ≠ iter k 3991840983869345 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1699
