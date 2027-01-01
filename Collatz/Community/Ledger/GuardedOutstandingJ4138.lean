set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4138.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4138, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4138 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4138.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4138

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










/-- Cell 0 at j = 4138: u = 0 + 4138*2 = 8276, B = 4767058, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4767058 = 1 ∧ iter 119 42903521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4767058 ↔ P 42903521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 1146680. -/
theorem cell0_meet : iter 29 4767058 = iter 29 42903521 := by
  decide +kernel
/-- Cell 1 at j = 4138: u = 1 + 4138*4 = 16553, B = 9534610, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 9534610 = 1 ∧ iter 85 85811489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9534610 ↔ P 85811489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 50, value 581195. -/
theorem cell1_meet : iter 50 9534610 = iter 50 85811489 := by
  decide +kernel
/-- Cell 2 at j = 4138: u = 7 + 4138*8 = 33111, B = 19072018, arrivals 99/118. -/
theorem cell2_arrivals :
    iter 99 19072018 = 1 ∧ iter 118 171648161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19072018 ↔ P 171648161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19072018 ≠ iter k 171648161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4138: u = 11 + 4138*16 = 66219, B = 38142226, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 38142226 = 1 ∧ iter 111 343280033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38142226 ↔ P 343280033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 322553. -/
theorem cell3_meet : iter 37 38142226 = iter 37 343280033 := by
  decide +kernel
/-- Cell 4 at j = 4138: u = 19 + 4138*32 = 132435, B = 76282642, arrivals 196/88. -/
theorem cell4_arrivals :
    iter 196 76282642 = 1 ∧ iter 88 686543777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76282642 ↔ P 686543777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 76282642 = iter 195 686543777 := by
  decide +kernel
/-- Cell 5 at j = 4138: u = 3 + 4138*64 = 264835, B = 152545042, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 152545042 = 1 ∧ iter 124 1372905377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152545042 ↔ P 1372905377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 573338. -/
theorem cell5_meet : iter 35 152545042 = iter 35 1372905377 := by
  decide +kernel
/-- Cell 6 at j = 4138: u = 99 + 4138*128 = 529763, B = 305143570, arrivals 198/198. -/
theorem cell6_arrivals :
    iter 198 305143570 = 1 ∧ iter 198 2746292129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305143570 ↔ P 2746292129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 25775561. -/
theorem cell6_meet : iter 21 305143570 = iter 21 2746292129 := by
  decide +kernel
/-- Cell 7 at j = 4138: u = 35 + 4138*256 = 1059363, B = 610193170, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 610193170 = 1 ∧ iter 115 5491738529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610193170 ↔ P 5491738529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 4832174. -/
theorem cell7_meet : iter 26 610193170 = iter 26 5491738529 := by
  decide +kernel
/-- Cell 8 at j = 4138: u = 419 + 4138*512 = 2119075, B = 1220587282, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 1220587282 = 1 ∧ iter 124 10985285537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220587282 ↔ P 10985285537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 309310022. -/
theorem cell8_meet : iter 21 1220587282 = iter 21 10985285537 := by
  decide +kernel
/-- Cell 9 at j = 4138: u = 675 + 4138*1024 = 4237987, B = 2441080594, arrivals 163/163. -/
theorem cell9_arrivals :
    iter 163 2441080594 = 1 ∧ iter 163 21969725345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2441080594 ↔ P 21969725345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 110096840. -/
theorem cell9_meet : iter 33 2441080594 = iter 33 21969725345 := by
  decide +kernel
/-- Cell 10 at j = 4138: u = 163 + 4138*2048 = 8474787, B = 4881477394, arrivals 110/191. -/
theorem cell10_arrivals :
    iter 110 4881477394 = 1 ∧ iter 191 43933296545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4881477394 ↔ P 43933296545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4881477394 ≠ iter k 43933296545 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4138: u = 1187 + 4138*4096 = 16950435, B = 9763450642, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 9763450642 = 1 ∧ iter 184 87871055777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9763450642 ↔ P 87871055777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 20. -/
theorem cell11_meet : iter 178 9763450642 = iter 178 87871055777 := by
  decide +kernel
/-- Cell 12 at j = 4138: u = 7331 + 4138*8192 = 33905827, B = 19529756434, arrivals 112/131. -/
theorem cell12_arrivals :
    iter 112 19529756434 = 1 ∧ iter 131 175767807905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19529756434 ↔ P 175767807905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19529756434 ≠ iter k 175767807905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4138: u = 3235 + 4138*16384 = 67800227, B = 39052930834, arrivals 132/121. -/
theorem cell13_arrivals :
    iter 132 39052930834 = 1 ∧ iter 121 351476377505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39052930834 ↔ P 351476377505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39052930834 ≠ iter k 351476377505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4138: u = 11427 + 4138*32768 = 135605411, B = 78108716818, arrivals 141/168. -/
theorem cell14_arrivals :
    iter 141 78108716818 = 1 ∧ iter 168 702978451361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78108716818 ↔ P 702978451361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78108716818 ≠ iter k 702978451361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4138: u = 27811 + 4138*131072 = 542403747, B = 312424558354, arrivals 143/124. -/
theorem cell16_arrivals :
    iter 143 312424558354 = 1 ∧ iter 124 2811821025185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312424558354 ↔ P 2811821025185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 312424558354 ≠ iter k 2811821025185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4138: u = 224419 + 4138*262144 = 1084976291, B = 624946343698, arrivals 209/339. -/
theorem cell17_arrivals :
    iter 209 624946343698 = 1 ∧ iter 339 5624517093281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624946343698 ↔ P 5624517093281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 338, value 2. -/
theorem cell17_meet : iter 338 624946343698 = iter 338 5624517093281 := by
  decide +kernel
/-- Cell 18 at j = 4138: u = 93347 + 4138*524288 = 2169597091, B = 1249687924498, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1249687924498 = 1 ∧ iter 175 11247191320481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1249687924498 ↔ P 11247191320481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 470222237. -/
theorem cell18_meet : iter 51 1249687924498 = iter 51 11247191320481 := by
  decide +kernel
/-- Cell 28 at j = 4138: u = 409824419 + 4138*452984832 = 1874861059235, B = 1079919970119442, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1079919970119442 = 1 ∧ iter 177 9719279731074977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079919970119442 ↔ P 9719279731074977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 134, value 18920. -/
theorem cell28_meet : iter 134 1079919970119442 = iter 134 9719279731074977 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4138: [2, 10, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19072018 ≠ iter k 171648161 ∧
    iter k 4881477394 ≠ iter k 43933296545 ∧
    iter k 19529756434 ≠ iter k 175767807905 ∧
    iter k 39052930834 ≠ iter k 351476377505 ∧
    iter k 78108716818 ≠ iter k 702978451361 ∧
    iter k 312424558354 ≠ iter k 2811821025185 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4138
