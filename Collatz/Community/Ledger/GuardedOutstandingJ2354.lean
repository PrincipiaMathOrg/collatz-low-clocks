set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2354.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2354, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2354 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2354.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2354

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










/-- Cell 0 at j = 2354: u = 0 + 2354*2 = 4708, B = 2711890, arrivals 85/169. -/
theorem cell0_arrivals :
    iter 85 2711890 = 1 ∧ iter 169 24407009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2711890 ↔ P 24407009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2711890 = iter 168 24407009 := by
  decide +kernel
/-- Cell 1 at j = 2354: u = 1 + 2354*4 = 9417, B = 5424274, arrivals 78/94. -/
theorem cell1_arrivals :
    iter 78 5424274 = 1 ∧ iter 94 48818465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5424274 ↔ P 48818465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 5424274 = iter 93 48818465 := by
  decide +kernel
/-- Cell 2 at j = 2354: u = 7 + 2354*8 = 18839, B = 10851346, arrivals 95/152. -/
theorem cell2_arrivals :
    iter 95 10851346 = 1 ∧ iter 152 97662113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10851346 ↔ P 97662113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10851346 ≠ iter k 97662113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2354: u = 11 + 2354*16 = 37675, B = 21700882, arrivals 161/161. -/
theorem cell3_arrivals :
    iter 161 21700882 = 1 ∧ iter 161 195307937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21700882 ↔ P 195307937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 99, value 17921. -/
theorem cell3_meet : iter 99 21700882 = iter 99 195307937 := by
  decide +kernel
/-- Cell 4 at j = 2354: u = 19 + 2354*32 = 75347, B = 43399954, arrivals 154/135. -/
theorem cell4_arrivals :
    iter 154 43399954 = 1 ∧ iter 135 390599585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43399954 ↔ P 390599585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43399954 ≠ iter k 390599585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2354: u = 3 + 2354*64 = 150659, B = 86779666, arrivals 90/90. -/
theorem cell5_arrivals :
    iter 90 86779666 = 1 ∧ iter 90 781016993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86779666 ↔ P 781016993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 23483459. -/
theorem cell5_meet : iter 32 86779666 = iter 32 781016993 := by
  decide +kernel
/-- Cell 6 at j = 2354: u = 99 + 2354*128 = 301411, B = 173612818, arrivals 129/137. -/
theorem cell6_arrivals :
    iter 129 173612818 = 1 ∧ iter 137 1562515361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173612818 ↔ P 1562515361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 173612818 = iter 136 1562515361 := by
  decide +kernel
/-- Cell 7 at j = 2354: u = 35 + 2354*256 = 602659, B = 347131666, arrivals 176/138. -/
theorem cell7_arrivals :
    iter 176 347131666 = 1 ∧ iter 138 3124184993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347131666 ↔ P 3124184993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 175, value 2. -/
theorem cell7_meet : iter 175 347131666 = iter 175 3124184993 := by
  decide +kernel
/-- Cell 8 at j = 2354: u = 419 + 2354*512 = 1205667, B = 694464274, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 694464274 = 1 ∧ iter 150 6250178465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694464274 ↔ P 6250178465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 117323174. -/
theorem cell8_meet : iter 20 694464274 = iter 20 6250178465 := by
  decide +kernel
/-- Cell 9 at j = 2354: u = 675 + 2354*1024 = 2411171, B = 1388834578, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 1388834578 = 1 ∧ iter 102 12499511201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1388834578 ↔ P 12499511201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 62638778. -/
theorem cell9_meet : iter 33 1388834578 = iter 33 12499511201 := by
  decide +kernel
/-- Cell 10 at j = 2354: u = 163 + 2354*2048 = 4821155, B = 2776985362, arrivals 179/179. -/
theorem cell10_arrivals :
    iter 179 2776985362 = 1 ∧ iter 179 24992868257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2776985362 ↔ P 24992868257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 49, value 1393202. -/
theorem cell10_meet : iter 49 2776985362 = iter 49 24992868257 := by
  decide +kernel
/-- Cell 11 at j = 2354: u = 1187 + 2354*4096 = 9643171, B = 5554466578, arrivals 180/104. -/
theorem cell11_arrivals :
    iter 180 5554466578 = 1 ∧ iter 104 49990199201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5554466578 ↔ P 49990199201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 179, value 2. -/
theorem cell11_meet : iter 179 5554466578 = iter 179 49990199201 := by
  decide +kernel
/-- Cell 12 at j = 2354: u = 7331 + 2354*8192 = 19291299, B = 11111788306, arrivals 181/181. -/
theorem cell12_arrivals :
    iter 181 11111788306 = 1 ∧ iter 181 100006094753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11111788306 ↔ P 100006094753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 78, value 5519. -/
theorem cell12_meet : iter 78 11111788306 = iter 78 100006094753 := by
  decide +kernel
/-- Cell 13 at j = 2354: u = 3235 + 2354*16384 = 38571171, B = 22216994578, arrivals 266/144. -/
theorem cell13_arrivals :
    iter 266 22216994578 = 1 ∧ iter 144 199952951201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22216994578 ↔ P 199952951201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 265, value 2. -/
theorem cell13_meet : iter 265 22216994578 = iter 265 199952951201 := by
  decide +kernel
/-- Cell 14 at j = 2354: u = 11427 + 2354*32768 = 77147299, B = 44436844306, arrivals 145/145. -/
theorem cell14_arrivals :
    iter 145 44436844306 = 1 ∧ iter 145 399931598753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44436844306 ↔ P 399931598753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 41753675. -/
theorem cell14_meet : iter 37 44436844306 = iter 37 399931598753 := by
  decide +kernel
/-- Cell 16 at j = 2354: u = 27811 + 2354*131072 = 308571299, B = 177737068306, arrivals 109/131. -/
theorem cell16_arrivals :
    iter 109 177737068306 = 1 ∧ iter 131 1599633614753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177737068306 ↔ P 1599633614753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 130, value 2. -/
theorem cell16_meet : iter 130 177737068306 = iter 130 1599633614753 := by
  decide +kernel
/-- Cell 17 at j = 2354: u = 224419 + 2354*262144 = 617311395, B = 355571363602, arrivals 159/194. -/
theorem cell17_arrivals :
    iter 159 355571363602 = 1 ∧ iter 194 3200142272417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355571363602 ↔ P 3200142272417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 355571363602 ≠ iter k 3200142272417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2354: u = 93347 + 2354*524288 = 1234267299, B = 710937964306, arrivals 149/271. -/
theorem cell18_arrivals :
    iter 149 710937964306 = 1 ∧ iter 271 6398441678753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710937964306 ↔ P 6398441678753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 270, value 2. -/
theorem cell18_meet : iter 270 710937964306 = iter 270 6398441678753 := by
  decide +kernel
/-- Cell 28 at j = 2354: u = 409824419 + 2354*452984832 = 1066736118947, B = 614440004513554, arrivals 276/184. -/
theorem cell28_arrivals :
    iter 276 614440004513554 = 1 ∧ iter 184 5529960040621985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614440004513554 ↔ P 5529960040621985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 275, value 2. -/
theorem cell28_meet : iter 275 614440004513554 = iter 275 5529960040621985 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2354: [2, 4, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10851346 ≠ iter k 97662113 ∧
    iter k 43399954 ≠ iter k 390599585 ∧
    iter k 355571363602 ≠ iter k 3200142272417 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2354
