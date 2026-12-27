set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3171.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3171, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3171 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3171.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3171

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










/-- Cell 0 at j = 3171: u = 0 + 3171*2 = 6342, B = 3653074, arrivals 133/225. -/
theorem cell0_arrivals :
    iter 133 3653074 = 1 ∧ iter 225 32877665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3653074 ↔ P 32877665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 224, value 2. -/
theorem cell0_meet : iter 224 3653074 = iter 224 32877665 := by
  decide +kernel
/-- Cell 1 at j = 3171: u = 1 + 3171*4 = 12685, B = 7306642, arrivals 134/145. -/
theorem cell1_arrivals :
    iter 134 7306642 = 1 ∧ iter 145 65759777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7306642 ↔ P 65759777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7306642 ≠ iter k 65759777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3171: u = 7 + 3171*8 = 25375, B = 14616082, arrivals 135/81. -/
theorem cell2_arrivals :
    iter 135 14616082 = 1 ∧ iter 81 131544737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14616082 ↔ P 131544737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14616082 = iter 134 131544737 := by
  decide +kernel
/-- Cell 3 at j = 3171: u = 11 + 3171*16 = 50747, B = 29230354, arrivals 82/247. -/
theorem cell3_arrivals :
    iter 82 29230354 = 1 ∧ iter 247 263073185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29230354 ↔ P 263073185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29230354 ≠ iter k 263073185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3171: u = 19 + 3171*32 = 101491, B = 58458898, arrivals 118/137. -/
theorem cell4_arrivals :
    iter 118 58458898 = 1 ∧ iter 137 526130081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58458898 ↔ P 526130081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58458898 ≠ iter k 526130081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3171: u = 3 + 3171*64 = 202947, B = 116897554, arrivals 100/165. -/
theorem cell5_arrivals :
    iter 100 116897554 = 1 ∧ iter 165 1052077985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116897554 ↔ P 1052077985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 116897554 ≠ iter k 1052077985 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3171: u = 99 + 3171*128 = 405987, B = 233848594, arrivals 166/150. -/
theorem cell6_arrivals :
    iter 166 233848594 = 1 ∧ iter 150 2104637345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233848594 ↔ P 2104637345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 233848594 = iter 165 2104637345 := by
  decide +kernel
/-- Cell 7 at j = 3171: u = 35 + 3171*256 = 811811, B = 467603218, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 467603218 = 1 ∧ iter 121 4208428961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467603218 ↔ P 4208428961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 4686599. -/
theorem cell7_meet : iter 32 467603218 = iter 32 4208428961 := by
  decide +kernel
/-- Cell 8 at j = 3171: u = 419 + 3171*512 = 1623971, B = 935407378, arrivals 122/103. -/
theorem cell8_arrivals :
    iter 122 935407378 = 1 ∧ iter 103 8418666401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935407378 ↔ P 8418666401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 935407378 ≠ iter k 8418666401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3171: u = 675 + 3171*1024 = 3247779, B = 1870720786, arrivals 104/123. -/
theorem cell9_arrivals :
    iter 104 1870720786 = 1 ∧ iter 123 16836487073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1870720786 ↔ P 16836487073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1870720786 ≠ iter k 16836487073 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3171: u = 163 + 3171*2048 = 6494371, B = 3740757778, arrivals 124/246. -/
theorem cell10_arrivals :
    iter 124 3740757778 = 1 ∧ iter 246 33666820001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3740757778 ↔ P 33666820001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 245, value 2. -/
theorem cell10_meet : iter 245 3740757778 = iter 245 33666820001 := by
  decide +kernel
/-- Cell 11 at j = 3171: u = 1187 + 3171*4096 = 12989603, B = 7482011410, arrivals 155/228. -/
theorem cell11_arrivals :
    iter 155 7482011410 = 1 ∧ iter 228 67338102689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7482011410 ↔ P 67338102689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7482011410 ≠ iter k 67338102689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3171: u = 7331 + 3171*8192 = 25984163, B = 14966877970, arrivals 91/172. -/
theorem cell12_arrivals :
    iter 91 14966877970 = 1 ∧ iter 172 134701901729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14966877970 ↔ P 134701901729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14966877970 ≠ iter k 134701901729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3171: u = 3235 + 3171*16384 = 51956899, B = 29927173906, arrivals 127/268. -/
theorem cell13_arrivals :
    iter 127 29927173906 = 1 ∧ iter 268 269344565153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29927173906 ↔ P 269344565153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29927173906 ≠ iter k 269344565153 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3171: u = 11427 + 3171*32768 = 103918755, B = 59857202962, arrivals 315/269. -/
theorem cell14_arrivals :
    iter 315 59857202962 = 1 ∧ iter 269 538714826657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59857202962 ↔ P 538714826657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 314, value 2. -/
theorem cell14_meet : iter 314 59857202962 = iter 314 538714826657 := by
  decide +kernel
/-- Cell 16 at j = 3171: u = 27811 + 3171*131072 = 415657123, B = 239418502930, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 239418502930 = 1 ∧ iter 160 2154766526369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239418502930 ↔ P 2154766526369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 710991074. -/
theorem cell16_meet : iter 29 239418502930 = iter 29 2154766526369 := by
  decide +kernel
/-- Cell 17 at j = 3171: u = 224419 + 3171*262144 = 831483043, B = 478934232850, arrivals 112/161. -/
theorem cell17_arrivals :
    iter 112 478934232850 = 1 ∧ iter 161 4310408095649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478934232850 ↔ P 4310408095649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 478934232850 ≠ iter k 4310408095649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3171: u = 93347 + 3171*524288 = 1662610595, B = 957663702802, arrivals 132/146. -/
theorem cell18_arrivals :
    iter 132 957663702802 = 1 ∧ iter 146 8618973325217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957663702802 ↔ P 8618973325217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 2. -/
theorem cell18_meet : iter 145 957663702802 = iter 145 8618973325217 := by
  decide +kernel
/-- Cell 28 at j = 3171: u = 409824419 + 3171*452984832 = 1436824726691, B = 827611042574098, arrivals 137/240. -/
theorem cell28_arrivals :
    iter 137 827611042574098 = 1 ∧ iter 240 7448499383166881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827611042574098 ↔ P 7448499383166881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 827611042574098 ≠ iter k 7448499383166881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3171: [1, 3, 4, 5, 8, 9, 11, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7306642 ≠ iter k 65759777 ∧
    iter k 29230354 ≠ iter k 263073185 ∧
    iter k 58458898 ≠ iter k 526130081 ∧
    iter k 116897554 ≠ iter k 1052077985 ∧
    iter k 935407378 ≠ iter k 8418666401 ∧
    iter k 1870720786 ≠ iter k 16836487073 ∧
    iter k 7482011410 ≠ iter k 67338102689 ∧
    iter k 14966877970 ≠ iter k 134701901729 ∧
    iter k 29927173906 ≠ iter k 269344565153 ∧
    iter k 478934232850 ≠ iter k 4310408095649 ∧
    iter k 827611042574098 ≠ iter k 7448499383166881 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3171
