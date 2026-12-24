set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 862.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 862, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 862 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 862.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ862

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










/-- Cell 0 at j = 862: u = 0 + 862*2 = 1724, B = 993106, arrivals 139/85. -/
theorem cell0_arrivals :
    iter 139 993106 = 1 ∧ iter 85 8937953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993106 ↔ P 8937953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 993106 = iter 138 8937953 := by
  decide +kernel
/-- Cell 1 at j = 862: u = 1 + 862*4 = 3449, B = 1986706, arrivals 121/83. -/
theorem cell1_arrivals :
    iter 121 1986706 = 1 ∧ iter 83 17880353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1986706 ↔ P 17880353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 1986706 = iter 120 17880353 := by
  decide +kernel
/-- Cell 2 at j = 862: u = 7 + 862*8 = 6903, B = 3976210, arrivals 84/309. -/
theorem cell2_arrivals :
    iter 84 3976210 = 1 ∧ iter 309 35785889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3976210 ↔ P 35785889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3976210 ≠ iter k 35785889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 862: u = 11 + 862*16 = 13803, B = 7950610, arrivals 96/161. -/
theorem cell3_arrivals :
    iter 96 7950610 = 1 ∧ iter 161 71555489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7950610 ↔ P 71555489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7950610 ≠ iter k 71555489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 862: u = 19 + 862*32 = 27603, B = 15899410, arrivals 86/116. -/
theorem cell4_arrivals :
    iter 86 15899410 = 1 ∧ iter 116 143094689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15899410 ↔ P 143094689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 15899410 = iter 115 143094689 := by
  decide +kernel
/-- Cell 5 at j = 862: u = 3 + 862*64 = 55171, B = 31778578, arrivals 144/87. -/
theorem cell5_arrivals :
    iter 144 31778578 = 1 ∧ iter 87 286007201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31778578 ↔ P 286007201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 31778578 ≠ iter k 286007201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 862: u = 99 + 862*128 = 110435, B = 63610642, arrivals 164/91. -/
theorem cell6_arrivals :
    iter 164 63610642 = 1 ∧ iter 91 572495777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63610642 ↔ P 572495777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 63610642 ≠ iter k 572495777 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 862: u = 35 + 862*256 = 220707, B = 127127314, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 127127314 = 1 ∧ iter 100 1144145825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127127314 ↔ P 1144145825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 39818. -/
theorem cell7_meet : iter 37 127127314 = iter 37 1144145825 := by
  decide +kernel
/-- Cell 8 at j = 862: u = 419 + 862*512 = 441763, B = 254455570, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 254455570 = 1 ∧ iter 117 2290100129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254455570 ↔ P 2290100129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 28658576. -/
theorem cell8_meet : iter 19 254455570 = iter 19 2290100129 := by
  decide +kernel
/-- Cell 9 at j = 862: u = 675 + 862*1024 = 883363, B = 508817170, arrivals 148/129. -/
theorem cell9_arrivals :
    iter 148 508817170 = 1 ∧ iter 129 4579354529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508817170 ↔ P 4579354529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 508817170 ≠ iter k 4579354529 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 862: u = 163 + 862*2048 = 1765539, B = 1016950546, arrivals 149/195. -/
theorem cell10_arrivals :
    iter 149 1016950546 = 1 ∧ iter 195 9152554913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016950546 ↔ P 9152554913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 1016950546 = iter 194 9152554913 := by
  decide +kernel
/-- Cell 11 at j = 862: u = 1187 + 862*4096 = 3531939, B = 2034396946, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 2034396946 = 1 ∧ iter 131 18309572513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2034396946 ↔ P 18309572513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 16110569. -/
theorem cell11_meet : iter 26 2034396946 = iter 26 18309572513 := by
  decide +kernel
/-- Cell 12 at j = 862: u = 7331 + 862*8192 = 7068835, B = 4071649042, arrivals 94/189. -/
theorem cell12_arrivals :
    iter 94 4071649042 = 1 ∧ iter 189 36644841377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4071649042 ↔ P 36644841377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4071649042 ≠ iter k 36644841377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 862: u = 3235 + 862*16384 = 14126243, B = 8136716050, arrivals 133/198. -/
theorem cell13_arrivals :
    iter 133 8136716050 = 1 ∧ iter 198 73230444449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8136716050 ↔ P 73230444449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8136716050 ≠ iter k 73230444449 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 862: u = 11427 + 862*32768 = 28257443, B = 16276287250, arrivals 96/126. -/
theorem cell14_arrivals :
    iter 96 16276287250 = 1 ∧ iter 126 146486585249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16276287250 ↔ P 146486585249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 2. -/
theorem cell14_meet : iter 125 16276287250 = iter 125 146486585249 := by
  decide +kernel
/-- Cell 16 at j = 862: u = 27811 + 862*131072 = 113011875, B = 65094840082, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 65094840082 = 1 ∧ iter 163 585853560737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65094840082 ↔ P 585853560737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 209. -/
theorem cell16_meet : iter 136 65094840082 = iter 136 585853560737 := by
  decide +kernel
/-- Cell 17 at j = 862: u = 224419 + 862*262144 = 226192547, B = 130286907154, arrivals 175/148. -/
theorem cell17_arrivals :
    iter 175 130286907154 = 1 ∧ iter 148 1172582164385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130286907154 ↔ P 1172582164385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 130286907154 ≠ iter k 1172582164385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 862: u = 93347 + 862*524288 = 452029603, B = 260369051410, arrivals 211/268. -/
theorem cell18_arrivals :
    iter 211 260369051410 = 1 ∧ iter 268 2343321462689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260369051410 ↔ P 2343321462689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 260369051410 ≠ iter k 2343321462689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 862: u = 409824419 + 862*452984832 = 390882749603, B = 225148463771410, arrivals 219/170. -/
theorem cell28_arrivals :
    iter 219 225148463771410 = 1 ∧ iter 170 2026336173942689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225148463771410 ↔ P 2026336173942689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 225148463771410 ≠ iter k 2026336173942689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 862: [2, 3, 5, 6, 9, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3976210 ≠ iter k 35785889 ∧
    iter k 7950610 ≠ iter k 71555489 ∧
    iter k 31778578 ≠ iter k 286007201 ∧
    iter k 63610642 ≠ iter k 572495777 ∧
    iter k 508817170 ≠ iter k 4579354529 ∧
    iter k 4071649042 ≠ iter k 36644841377 ∧
    iter k 8136716050 ≠ iter k 73230444449 ∧
    iter k 130286907154 ≠ iter k 1172582164385 ∧
    iter k 260369051410 ≠ iter k 2343321462689 ∧
    iter k 225148463771410 ≠ iter k 2026336173942689 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ862
