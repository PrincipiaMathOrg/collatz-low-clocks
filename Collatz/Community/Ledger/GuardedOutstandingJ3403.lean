set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3403.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3403, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3403 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3403.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3403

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










/-- Cell 0 at j = 3403: u = 0 + 3403*2 = 6806, B = 3920338, arrivals 114/160. -/
theorem cell0_arrivals :
    iter 114 3920338 = 1 ∧ iter 160 35283041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3920338 ↔ P 35283041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3920338 = iter 159 35283041 := by
  decide +kernel
/-- Cell 1 at j = 3403: u = 1 + 3403*4 = 13613, B = 7841170, arrivals 66/104. -/
theorem cell1_arrivals :
    iter 66 7841170 = 1 ∧ iter 104 70570529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7841170 ↔ P 70570529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 7841170 = iter 103 70570529 := by
  decide +kernel
/-- Cell 2 at j = 3403: u = 7 + 3403*8 = 27231, B = 15685138, arrivals 105/135. -/
theorem cell2_arrivals :
    iter 105 15685138 = 1 ∧ iter 135 141166241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15685138 ↔ P 141166241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 15685138 = iter 134 141166241 := by
  decide +kernel
/-- Cell 3 at j = 3403: u = 11 + 3403*16 = 54459, B = 31368466, arrivals 125/106. -/
theorem cell3_arrivals :
    iter 125 31368466 = 1 ∧ iter 106 282316193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31368466 ↔ P 282316193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31368466 ≠ iter k 282316193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3403: u = 19 + 3403*32 = 108915, B = 62735122, arrivals 183/256. -/
theorem cell4_arrivals :
    iter 183 62735122 = 1 ∧ iter 256 564616097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62735122 ↔ P 564616097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62735122 ≠ iter k 564616097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3403: u = 3 + 3403*64 = 217795, B = 125450002, arrivals 184/165. -/
theorem cell5_arrivals :
    iter 184 125450002 = 1 ∧ iter 165 1129050017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125450002 ↔ P 1129050017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 125450002 ≠ iter k 1129050017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3403: u = 99 + 3403*128 = 435683, B = 250953490, arrivals 90/109. -/
theorem cell6_arrivals :
    iter 90 250953490 = 1 ∧ iter 109 2258581409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250953490 ↔ P 2258581409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 250953490 ≠ iter k 2258581409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3403: u = 35 + 3403*256 = 871203, B = 501813010, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 501813010 = 1 ∧ iter 167 4516317089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501813010 ↔ P 4516317089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 85, value 4259. -/
theorem cell7_meet : iter 85 501813010 = iter 85 4516317089 := by
  decide +kernel
/-- Cell 8 at j = 3403: u = 419 + 3403*512 = 1742755, B = 1003826962, arrivals 187/111. -/
theorem cell8_arrivals :
    iter 187 1003826962 = 1 ∧ iter 111 9034442657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003826962 ↔ P 9034442657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 1003826962 = iter 186 9034442657 := by
  decide +kernel
/-- Cell 9 at j = 3403: u = 675 + 3403*1024 = 3485347, B = 2007559954, arrivals 112/77. -/
theorem cell9_arrivals :
    iter 112 2007559954 = 1 ∧ iter 77 18068039585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2007559954 ↔ P 18068039585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2007559954 ≠ iter k 18068039585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3403: u = 163 + 3403*2048 = 6969507, B = 4014436114, arrivals 170/113. -/
theorem cell10_arrivals :
    iter 170 4014436114 = 1 ∧ iter 113 36129925025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4014436114 ↔ P 36129925025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4014436114 ≠ iter k 36129925025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3403: u = 1187 + 3403*4096 = 13939875, B = 8029368082, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 8029368082 = 1 ∧ iter 152 72264312737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8029368082 ↔ P 72264312737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 93, value 194015. -/
theorem cell11_meet : iter 93 8029368082 = iter 93 72264312737 := by
  decide +kernel
/-- Cell 12 at j = 3403: u = 7331 + 3403*8192 = 27884707, B = 16061591314, arrivals 115/218. -/
theorem cell12_arrivals :
    iter 115 16061591314 = 1 ∧ iter 218 144554321825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16061591314 ↔ P 144554321825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16061591314 ≠ iter k 144554321825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3403: u = 3235 + 3403*16384 = 55757987, B = 32116600594, arrivals 116/146. -/
theorem cell13_arrivals :
    iter 116 32116600594 = 1 ∧ iter 146 289049405345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32116600594 ↔ P 289049405345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 32116600594 = iter 145 289049405345 := by
  decide +kernel
/-- Cell 14 at j = 3403: u = 11427 + 3403*32768 = 111520931, B = 64236056338, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 64236056338 = 1 ∧ iter 193 578124507041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64236056338 ↔ P 578124507041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 130, value 1460. -/
theorem cell14_meet : iter 130 64236056338 = iter 130 578124507041 := by
  decide +kernel
/-- Cell 16 at j = 3403: u = 27811 + 3403*131072 = 446065827, B = 256933916434, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 256933916434 = 1 ∧ iter 119 2312405247905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256933916434 ↔ P 2312405247905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 104, value 38. -/
theorem cell16_meet : iter 104 256933916434 = iter 104 2312405247905 := by
  decide +kernel
/-- Cell 17 at j = 3403: u = 224419 + 3403*262144 = 892300451, B = 513965059858, arrivals 120/158. -/
theorem cell17_arrivals :
    iter 120 513965059858 = 1 ∧ iter 158 4625685538721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513965059858 ↔ P 4625685538721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 513965059858 = iter 157 4625685538721 := by
  decide +kernel
/-- Cell 18 at j = 3403: u = 93347 + 3403*524288 = 1784245411, B = 1027725356818, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1027725356818 = 1 ∧ iter 148 9249528211361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027725356818 ↔ P 9249528211361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 76646. -/
theorem cell18_meet : iter 95 1027725356818 = iter 95 9249528211361 := by
  decide +kernel
/-- Cell 28 at j = 3403: u = 409824419 + 3403*452984832 = 1541917207715, B = 888144311643922, arrivals 229/191. -/
theorem cell28_arrivals :
    iter 229 888144311643922 = 1 ∧ iter 191 7993298804795297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888144311643922 ↔ P 7993298804795297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 888144311643922 = iter 228 7993298804795297 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3403: [3, 4, 5, 6, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31368466 ≠ iter k 282316193 ∧
    iter k 62735122 ≠ iter k 564616097 ∧
    iter k 125450002 ≠ iter k 1129050017 ∧
    iter k 250953490 ≠ iter k 2258581409 ∧
    iter k 2007559954 ≠ iter k 18068039585 ∧
    iter k 4014436114 ≠ iter k 36129925025 ∧
    iter k 16061591314 ≠ iter k 144554321825 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3403
