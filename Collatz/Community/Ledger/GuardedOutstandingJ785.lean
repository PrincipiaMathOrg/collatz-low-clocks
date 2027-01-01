set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 785.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 785, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 785 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 785.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ785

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










/-- Cell 0 at j = 785: u = 0 + 785*2 = 1570, B = 904402, arrivals 112/112. -/
theorem cell0_arrivals :
    iter 112 904402 = 1 ∧ iter 112 8139617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904402 ↔ P 8139617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 8606. -/
theorem cell0_meet : iter 40 904402 = iter 40 8139617 := by
  decide +kernel
/-- Cell 1 at j = 785: u = 1 + 785*4 = 3141, B = 1809298, arrivals 94/105. -/
theorem cell1_arrivals :
    iter 94 1809298 = 1 ∧ iter 105 16283681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1809298 ↔ P 16283681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1809298 ≠ iter k 16283681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 785: u = 7 + 785*8 = 6287, B = 3621394, arrivals 106/95. -/
theorem cell2_arrivals :
    iter 106 3621394 = 1 ∧ iter 95 32592545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3621394 ↔ P 32592545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3621394 ≠ iter k 32592545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 785: u = 11 + 785*16 = 12571, B = 7240978, arrivals 153/153. -/
theorem cell3_arrivals :
    iter 153 7240978 = 1 ∧ iter 153 65168801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7240978 ↔ P 65168801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 50, value 49043. -/
theorem cell3_meet : iter 50 7240978 = iter 50 65168801 := by
  decide +kernel
/-- Cell 4 at j = 785: u = 19 + 785*32 = 25139, B = 14480146, arrivals 154/97. -/
theorem cell4_arrivals :
    iter 154 14480146 = 1 ∧ iter 97 130321313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14480146 ↔ P 130321313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14480146 ≠ iter k 130321313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 785: u = 3 + 785*64 = 50243, B = 28940050, arrivals 136/98. -/
theorem cell5_arrivals :
    iter 136 28940050 = 1 ∧ iter 98 260460449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28940050 ↔ P 260460449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 135, value 2. -/
theorem cell5_meet : iter 135 28940050 = iter 135 260460449 := by
  decide +kernel
/-- Cell 6 at j = 785: u = 99 + 785*128 = 100579, B = 57933586, arrivals 99/156. -/
theorem cell6_arrivals :
    iter 99 57933586 = 1 ∧ iter 156 521402273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57933586 ↔ P 521402273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 57933586 ≠ iter k 521402273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 785: u = 35 + 785*256 = 200995, B = 115773202, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 115773202 = 1 ∧ iter 100 1041958817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115773202 ↔ P 1041958817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 17385590. -/
theorem cell7_meet : iter 17 115773202 = iter 17 1041958817 := by
  decide +kernel
/-- Cell 8 at j = 785: u = 419 + 785*512 = 402339, B = 231747346, arrivals 204/158. -/
theorem cell8_arrivals :
    iter 204 231747346 = 1 ∧ iter 158 2085726113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231747346 ↔ P 2085726113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 203, value 2. -/
theorem cell8_meet : iter 203 231747346 = iter 203 2085726113 := by
  decide +kernel
/-- Cell 9 at j = 785: u = 675 + 785*1024 = 804515, B = 463400722, arrivals 140/121. -/
theorem cell9_arrivals :
    iter 140 463400722 = 1 ∧ iter 121 4170606497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463400722 ↔ P 4170606497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 463400722 ≠ iter k 4170606497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 785: u = 163 + 785*2048 = 1607843, B = 926117650, arrivals 71/141. -/
theorem cell10_arrivals :
    iter 71 926117650 = 1 ∧ iter 141 8335058849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926117650 ↔ P 8335058849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 2. -/
theorem cell10_meet : iter 140 926117650 = iter 140 8335058849 := by
  decide +kernel
/-- Cell 11 at j = 785: u = 1187 + 785*4096 = 3216547, B = 1852731154, arrivals 77/180. -/
theorem cell11_arrivals :
    iter 77 1852731154 = 1 ∧ iter 180 16674580385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1852731154 ↔ P 16674580385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1852731154 ≠ iter k 16674580385 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 785: u = 7331 + 785*8192 = 6438051, B = 3708317458, arrivals 124/154. -/
theorem cell12_arrivals :
    iter 124 3708317458 = 1 ∧ iter 154 33374857121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3708317458 ↔ P 33374857121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 3708317458 = iter 153 33374857121 := by
  decide +kernel
/-- Cell 13 at j = 785: u = 3235 + 785*16384 = 12864675, B = 7410052882, arrivals 190/193. -/
theorem cell13_arrivals :
    iter 190 7410052882 = 1 ∧ iter 193 66690475937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7410052882 ↔ P 66690475937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7410052882 ≠ iter k 66690475937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 785: u = 11427 + 785*32768 = 25734307, B = 14822960914, arrivals 145/145. -/
theorem cell14_arrivals :
    iter 145 14822960914 = 1 ∧ iter 145 133406648225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14822960914 ↔ P 133406648225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 23503376. -/
theorem cell14_meet : iter 41 14822960914 = iter 41 133406648225 := by
  decide +kernel
/-- Cell 16 at j = 785: u = 27811 + 785*131072 = 102919331, B = 59281534738, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 59281534738 = 1 ∧ iter 109 533533812641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59281534738 ↔ P 533533812641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 31332386. -/
theorem cell16_meet : iter 41 59281534738 = iter 41 533533812641 := by
  decide +kernel
/-- Cell 17 at j = 785: u = 224419 + 785*262144 = 206007459, B = 118660296466, arrivals 159/129. -/
theorem cell17_arrivals :
    iter 159 118660296466 = 1 ∧ iter 129 1067942668193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118660296466 ↔ P 1067942668193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 118660296466 = iter 158 1067942668193 := by
  decide +kernel
/-- Cell 18 at j = 785: u = 93347 + 785*524288 = 411659427, B = 237115830034, arrivals 130/176. -/
theorem cell18_arrivals :
    iter 130 237115830034 = 1 ∧ iter 176 2134042470305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237115830034 ↔ P 2134042470305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 237115830034 = iter 175 2134042470305 := by
  decide +kernel
/-- Cell 28 at j = 785: u = 409824419 + 785*452984832 = 356002917539, B = 205057680502546, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 205057680502546 = 1 ∧ iter 192 1845519124522913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205057680502546 ↔ P 1845519124522913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 190727237. -/
theorem cell28_meet : iter 66 205057680502546 = iter 66 1845519124522913 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 785: [1, 2, 4, 6, 9, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1809298 ≠ iter k 16283681 ∧
    iter k 3621394 ≠ iter k 32592545 ∧
    iter k 14480146 ≠ iter k 130321313 ∧
    iter k 57933586 ≠ iter k 521402273 ∧
    iter k 463400722 ≠ iter k 4170606497 ∧
    iter k 1852731154 ≠ iter k 16674580385 ∧
    iter k 7410052882 ≠ iter k 66690475937 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ785
