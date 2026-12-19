set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 603.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 603, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 603 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 603.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ603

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










/-- Cell 0 at j = 603: u = 0 + 603*2 = 1206, B = 694738, arrivals 53/75. -/
theorem cell0_arrivals :
    iter 53 694738 = 1 ∧ iter 75 6252641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694738 ↔ P 6252641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 2. -/
theorem cell0_meet : iter 74 694738 = iter 74 6252641 := by
  decide +kernel
/-- Cell 1 at j = 603: u = 1 + 603*4 = 2413, B = 1389970, arrivals 149/76. -/
theorem cell1_arrivals :
    iter 149 1389970 = 1 ∧ iter 76 12509729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1389970 ↔ P 12509729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1389970 ≠ iter k 12509729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 603: u = 7 + 603*8 = 4831, B = 2782738, arrivals 139/131. -/
theorem cell2_arrivals :
    iter 139 2782738 = 1 ∧ iter 131 25044641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2782738 ↔ P 25044641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 2782738 = iter 138 25044641 := by
  decide +kernel
/-- Cell 3 at j = 603: u = 11 + 603*16 = 9659, B = 5563666, arrivals 75/121. -/
theorem cell3_arrivals :
    iter 75 5563666 = 1 ∧ iter 121 50072993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5563666 ↔ P 50072993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 5563666 = iter 120 50072993 := by
  decide +kernel
/-- Cell 4 at j = 603: u = 19 + 603*32 = 19315, B = 11125522, arrivals 95/171. -/
theorem cell4_arrivals :
    iter 95 11125522 = 1 ∧ iter 171 100129697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11125522 ↔ P 100129697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 170, value 2. -/
theorem cell4_meet : iter 170 11125522 = iter 170 100129697 := by
  decide +kernel
/-- Cell 5 at j = 603: u = 3 + 603*64 = 38595, B = 22230802, arrivals 180/134. -/
theorem cell5_arrivals :
    iter 180 22230802 = 1 ∧ iter 134 200077217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22230802 ↔ P 200077217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 179, value 2. -/
theorem cell5_meet : iter 179 22230802 = iter 179 200077217 := by
  decide +kernel
/-- Cell 6 at j = 603: u = 99 + 603*128 = 77283, B = 44515090, arrivals 162/162. -/
theorem cell6_arrivals :
    iter 162 44515090 = 1 ∧ iter 162 400635809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44515090 ↔ P 400635809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 97, value 5447. -/
theorem cell6_meet : iter 97 44515090 = iter 97 400635809 := by
  decide +kernel
/-- Cell 7 at j = 603: u = 35 + 603*256 = 154403, B = 88936210, arrivals 98/112. -/
theorem cell7_arrivals :
    iter 98 88936210 = 1 ∧ iter 112 800425889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88936210 ↔ P 800425889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 111, value 2. -/
theorem cell7_meet : iter 111 88936210 = iter 111 800425889 := by
  decide +kernel
/-- Cell 8 at j = 603: u = 419 + 603*512 = 309155, B = 178073362, arrivals 137/221. -/
theorem cell8_arrivals :
    iter 137 178073362 = 1 ∧ iter 221 1602660257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178073362 ↔ P 1602660257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 220, value 2. -/
theorem cell8_meet : iter 220 178073362 = iter 220 1602660257 := by
  decide +kernel
/-- Cell 9 at j = 603: u = 675 + 603*1024 = 618147, B = 356052754, arrivals 81/130. -/
theorem cell9_arrivals :
    iter 81 356052754 = 1 ∧ iter 130 3204474785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356052754 ↔ P 3204474785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 356052754 ≠ iter k 3204474785 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 603: u = 163 + 603*2048 = 1235107, B = 711421714, arrivals 85/131. -/
theorem cell10_arrivals :
    iter 85 711421714 = 1 ∧ iter 131 6402795425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711421714 ↔ P 6402795425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 130, value 2. -/
theorem cell10_meet : iter 130 711421714 = iter 130 6402795425 := by
  decide +kernel
/-- Cell 11 at j = 603: u = 1187 + 603*4096 = 2471075, B = 1423339282, arrivals 83/159. -/
theorem cell11_arrivals :
    iter 83 1423339282 = 1 ∧ iter 159 12810053537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1423339282 ↔ P 12810053537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 2. -/
theorem cell11_meet : iter 158 1423339282 = iter 158 12810053537 := by
  decide +kernel
/-- Cell 12 at j = 603: u = 7331 + 603*8192 = 4947107, B = 2849533714, arrivals 149/149. -/
theorem cell12_arrivals :
    iter 149 2849533714 = 1 ∧ iter 149 25645803425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2849533714 ↔ P 25645803425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 106, value 2045. -/
theorem cell12_meet : iter 106 2849533714 = iter 106 25645803425 := by
  decide +kernel
/-- Cell 13 at j = 603: u = 3235 + 603*16384 = 9882787, B = 5692485394, arrivals 150/172. -/
theorem cell13_arrivals :
    iter 150 5692485394 = 1 ∧ iter 172 51232368545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5692485394 ↔ P 51232368545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 5692485394 = iter 171 51232368545 := by
  decide +kernel
/-- Cell 14 at j = 603: u = 11427 + 603*32768 = 19770531, B = 11387825938, arrivals 135/246. -/
theorem cell14_arrivals :
    iter 135 11387825938 = 1 ∧ iter 246 102490433441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11387825938 ↔ P 102490433441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11387825938 ≠ iter k 102490433441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 603: u = 27811 + 603*131072 = 79064227, B = 45540994834, arrivals 137/137. -/
theorem cell16_arrivals :
    iter 137 45540994834 = 1 ∧ iter 137 409868953505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45540994834 ↔ P 409868953505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 90160787. -/
theorem cell16_meet : iter 28 45540994834 = iter 28 409868953505 := by
  decide +kernel
/-- Cell 17 at j = 603: u = 224419 + 603*262144 = 158297251, B = 91179216658, arrivals 173/192. -/
theorem cell17_arrivals :
    iter 173 91179216658 = 1 ∧ iter 192 820612949921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91179216658 ↔ P 820612949921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 91179216658 ≠ iter k 820612949921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 603: u = 93347 + 603*524288 = 316239011, B = 182153670418, arrivals 220/123. -/
theorem cell18_arrivals :
    iter 220 182153670418 = 1 ∧ iter 123 1639383033761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182153670418 ↔ P 1639383033761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 182153670418 ≠ iter k 1639383033761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 603: u = 409824419 + 603*452984832 = 273559678115, B = 157570374594322, arrivals 160/160. -/
theorem cell28_arrivals :
    iter 160 157570374594322 = 1 ∧ iter 160 1418133371348897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157570374594322 ↔ P 1418133371348897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 29644638653. -/
theorem cell28_meet : iter 52 157570374594322 = iter 52 1418133371348897 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 603: [1, 9, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1389970 ≠ iter k 12509729 ∧
    iter k 356052754 ≠ iter k 3204474785 ∧
    iter k 11387825938 ≠ iter k 102490433441 ∧
    iter k 91179216658 ≠ iter k 820612949921 ∧
    iter k 182153670418 ≠ iter k 1639383033761 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ603
