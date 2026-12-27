set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1792.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1792, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1792 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1792.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1792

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










/-- Cell 0 at j = 1792: u = 0 + 1792*2 = 3584, B = 2064466, arrivals 91/110. -/
theorem cell0_arrivals :
    iter 91 2064466 = 1 ∧ iter 110 18580193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2064466 ↔ P 18580193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2064466 ≠ iter k 18580193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1792: u = 1 + 1792*4 = 7169, B = 4129426, arrivals 73/92. -/
theorem cell1_arrivals :
    iter 73 4129426 = 1 ∧ iter 92 37164833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4129426 ↔ P 37164833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4129426 ≠ iter k 37164833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1792: u = 7 + 1792*8 = 14343, B = 8261650, arrivals 123/112. -/
theorem cell2_arrivals :
    iter 123 8261650 = 1 ∧ iter 112 74354849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8261650 ↔ P 74354849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8261650 ≠ iter k 74354849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1792: u = 11 + 1792*16 = 28683, B = 16521490, arrivals 113/113. -/
theorem cell3_arrivals :
    iter 113 16521490 = 1 ∧ iter 113 148693409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16521490 ↔ P 148693409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 993530. -/
theorem cell3_meet : iter 31 16521490 = iter 31 148693409 := by
  decide +kernel
/-- Cell 4 at j = 1792: u = 19 + 1792*32 = 57363, B = 33041170, arrivals 114/125. -/
theorem cell4_arrivals :
    iter 114 33041170 = 1 ∧ iter 125 297370529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33041170 ↔ P 297370529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33041170 ≠ iter k 297370529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1792: u = 3 + 1792*64 = 114691, B = 66062098, arrivals 115/218. -/
theorem cell5_arrivals :
    iter 115 66062098 = 1 ∧ iter 218 594558881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66062098 ↔ P 594558881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 66062098 ≠ iter k 594558881 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1792: u = 99 + 1792*128 = 229475, B = 132177682, arrivals 154/173. -/
theorem cell6_arrivals :
    iter 154 132177682 = 1 ∧ iter 173 1189599137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132177682 ↔ P 1189599137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 132177682 ≠ iter k 1189599137 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1792: u = 35 + 1792*256 = 458787, B = 264261394, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 264261394 = 1 ∧ iter 98 2378352545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264261394 ↔ P 2378352545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26455979. -/
theorem cell7_meet : iter 16 264261394 = iter 16 2378352545 := by
  decide +kernel
/-- Cell 8 at j = 1792: u = 419 + 1792*512 = 917923, B = 528723730, arrivals 175/175. -/
theorem cell8_arrivals :
    iter 175 528723730 = 1 ∧ iter 175 4758513569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528723730 ↔ P 4758513569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 39699056. -/
theorem cell8_meet : iter 18 528723730 = iter 18 4758513569 := by
  decide +kernel
/-- Cell 9 at j = 1792: u = 675 + 1792*1024 = 1835683, B = 1057353490, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 1057353490 = 1 ∧ iter 119 9516181409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057353490 ↔ P 9516181409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 86, value 1496. -/
theorem cell9_meet : iter 86 1057353490 = iter 86 9516181409 := by
  decide +kernel
/-- Cell 10 at j = 1792: u = 163 + 1792*2048 = 3670179, B = 2114023186, arrivals 139/158. -/
theorem cell10_arrivals :
    iter 139 2114023186 = 1 ∧ iter 158 19026208673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2114023186 ↔ P 19026208673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2114023186 ≠ iter k 19026208673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1792: u = 1187 + 1792*4096 = 7341219, B = 4228542226, arrivals 159/178. -/
theorem cell11_arrivals :
    iter 159 4228542226 = 1 ∧ iter 178 38056880033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4228542226 ↔ P 38056880033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4228542226 ≠ iter k 38056880033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1792: u = 7331 + 1792*8192 = 14687395, B = 8459939602, arrivals 141/122. -/
theorem cell12_arrivals :
    iter 141 8459939602 = 1 ∧ iter 122 76139456417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8459939602 ↔ P 76139456417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8459939602 ≠ iter k 76139456417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1792: u = 3235 + 1792*16384 = 29363363, B = 16913297170, arrivals 161/188. -/
theorem cell13_arrivals :
    iter 161 16913297170 = 1 ∧ iter 188 152219674529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16913297170 ↔ P 152219674529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16913297170 ≠ iter k 152219674529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1792: u = 11427 + 1792*32768 = 58731683, B = 33829449490, arrivals 124/124. -/
theorem cell14_arrivals :
    iter 124 33829449490 = 1 ∧ iter 124 304465045409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33829449490 ↔ P 304465045409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 143040473. -/
theorem cell14_meet : iter 38 33829449490 = iter 38 304465045409 := by
  decide +kernel
/-- Cell 16 at j = 1792: u = 27811 + 1792*131072 = 234908835, B = 135307489042, arrivals 191/191. -/
theorem cell16_arrivals :
    iter 191 135307489042 = 1 ∧ iter 191 1217767401377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135307489042 ↔ P 1217767401377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 209. -/
theorem cell16_meet : iter 164 135307489042 = iter 164 1217767401377 := by
  decide +kernel
/-- Cell 17 at j = 1792: u = 224419 + 1792*262144 = 469986467, B = 270712205074, arrivals 146/211. -/
theorem cell17_arrivals :
    iter 146 270712205074 = 1 ∧ iter 211 2436409845665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270712205074 ↔ P 2436409845665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 270712205074 ≠ iter k 2436409845665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1792: u = 93347 + 1792*524288 = 939617443, B = 541219647250, arrivals 147/204. -/
theorem cell18_arrivals :
    iter 147 541219647250 = 1 ∧ iter 204 4870976825249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541219647250 ↔ P 4870976825249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 541219647250 ≠ iter k 4870976825249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1792: u = 409824419 + 1792*452984832 = 812158643363, B = 467803378577170, arrivals 217/282. -/
theorem cell28_arrivals :
    iter 217 467803378577170 = 1 ∧ iter 282 4210230407194529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467803378577170 ↔ P 4210230407194529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 467803378577170 ≠ iter k 4210230407194529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 1792: [0, 1, 2, 4, 5, 6, 10, 11, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2064466 ≠ iter k 18580193 ∧
    iter k 4129426 ≠ iter k 37164833 ∧
    iter k 8261650 ≠ iter k 74354849 ∧
    iter k 33041170 ≠ iter k 297370529 ∧
    iter k 66062098 ≠ iter k 594558881 ∧
    iter k 132177682 ≠ iter k 1189599137 ∧
    iter k 2114023186 ≠ iter k 19026208673 ∧
    iter k 4228542226 ≠ iter k 38056880033 ∧
    iter k 8459939602 ≠ iter k 76139456417 ∧
    iter k 16913297170 ≠ iter k 152219674529 ∧
    iter k 270712205074 ≠ iter k 2436409845665 ∧
    iter k 541219647250 ≠ iter k 4870976825249 ∧
    iter k 467803378577170 ≠ iter k 4210230407194529 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1792
