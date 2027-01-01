set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3580.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3580, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3580 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3580.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3580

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










/-- Cell 0 at j = 3580: u = 0 + 3580*2 = 7160, B = 4124242, arrivals 73/111. -/
theorem cell0_arrivals :
    iter 73 4124242 = 1 ∧ iter 111 37118177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4124242 ↔ P 37118177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 4124242 = iter 110 37118177 := by
  decide +kernel
/-- Cell 1 at j = 3580: u = 1 + 3580*4 = 14321, B = 8248978, arrivals 123/139. -/
theorem cell1_arrivals :
    iter 123 8248978 = 1 ∧ iter 139 74240801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8248978 ↔ P 74240801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8248978 = iter 138 74240801 := by
  decide +kernel
/-- Cell 2 at j = 3580: u = 7 + 3580*8 = 28647, B = 16500754, arrivals 132/124. -/
theorem cell2_arrivals :
    iter 132 16500754 = 1 ∧ iter 124 148506785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16500754 ↔ P 148506785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16500754 = iter 131 148506785 := by
  decide +kernel
/-- Cell 3 at j = 3580: u = 11 + 3580*16 = 57291, B = 32999698, arrivals 152/141. -/
theorem cell3_arrivals :
    iter 152 32999698 = 1 ∧ iter 141 296997281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32999698 ↔ P 296997281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32999698 ≠ iter k 296997281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3580: u = 19 + 3580*32 = 114579, B = 65997586, arrivals 126/115. -/
theorem cell4_arrivals :
    iter 126 65997586 = 1 ∧ iter 115 593978273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65997586 ↔ P 593978273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65997586 ≠ iter k 593978273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3580: u = 3 + 3580*64 = 229123, B = 131974930, arrivals 276/116. -/
theorem cell5_arrivals :
    iter 276 131974930 = 1 ∧ iter 116 1187774369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131974930 ↔ P 1187774369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 275, value 2. -/
theorem cell5_meet : iter 275 131974930 = iter 275 1187774369 := by
  decide +kernel
/-- Cell 6 at j = 3580: u = 99 + 3580*128 = 458339, B = 264003346, arrivals 79/201. -/
theorem cell6_arrivals :
    iter 79 264003346 = 1 ∧ iter 201 2376030113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264003346 ↔ P 2376030113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 264003346 = iter 200 2376030113 := by
  decide +kernel
/-- Cell 7 at j = 3580: u = 35 + 3580*256 = 916515, B = 527912722, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 527912722 = 1 ∧ iter 156 4751214497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527912722 ↔ P 4751214497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52850882. -/
theorem cell7_meet : iter 16 527912722 = iter 16 4751214497 := by
  decide +kernel
/-- Cell 8 at j = 3580: u = 419 + 3580*512 = 1833379, B = 1056026386, arrivals 130/81. -/
theorem cell8_arrivals :
    iter 130 1056026386 = 1 ∧ iter 81 9504237473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056026386 ↔ P 9504237473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1056026386 ≠ iter k 9504237473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3580: u = 675 + 3580*1024 = 3666595, B = 2111958802, arrivals 131/150. -/
theorem cell9_arrivals :
    iter 131 2111958802 = 1 ∧ iter 150 19007629217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2111958802 ↔ P 19007629217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2111958802 ≠ iter k 19007629217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3580: u = 163 + 3580*2048 = 7332003, B = 4223233810, arrivals 83/121. -/
theorem cell10_arrivals :
    iter 83 4223233810 = 1 ∧ iter 121 38009104289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4223233810 ↔ P 38009104289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 120, value 2. -/
theorem cell10_meet : iter 120 4223233810 = iter 120 38009104289 := by
  decide +kernel
/-- Cell 11 at j = 3580: u = 1187 + 3580*4096 = 14664867, B = 8446963474, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8446963474 = 1 ∧ iter 149 76022671265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8446963474 ↔ P 76022671265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 507963008. -/
theorem cell11_meet : iter 31 8446963474 = iter 31 76022671265 := by
  decide +kernel
/-- Cell 12 at j = 3580: u = 7331 + 3580*8192 = 29334691, B = 16896782098, arrivals 134/169. -/
theorem cell12_arrivals :
    iter 134 16896782098 = 1 ∧ iter 169 152071038881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16896782098 ↔ P 152071038881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16896782098 ≠ iter k 152071038881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3580: u = 3235 + 3580*16384 = 58657955, B = 33786982162, arrivals 235/246. -/
theorem cell13_arrivals :
    iter 235 33786982162 = 1 ∧ iter 246 304082839457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33786982162 ↔ P 304082839457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33786982162 ≠ iter k 304082839457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3580: u = 11427 + 3580*32768 = 117320867, B = 67576819474, arrivals 155/209. -/
theorem cell14_arrivals :
    iter 155 67576819474 = 1 ∧ iter 209 608191375265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67576819474 ↔ P 608191375265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 67576819474 = iter 208 608191375265 := by
  decide +kernel
/-- Cell 16 at j = 3580: u = 27811 + 3580*131072 = 469265571, B = 270296968978, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 270296968978 = 1 ∧ iter 141 2432672720801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270296968978 ↔ P 2432672720801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 706286. -/
theorem cell16_meet : iter 55 270296968978 = iter 55 2432672720801 := by
  decide +kernel
/-- Cell 17 at j = 3580: u = 224419 + 3580*262144 = 938699939, B = 540691164946, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 540691164946 = 1 ∧ iter 139 4866220484513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540691164946 ↔ P 4866220484513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 1589429. -/
theorem cell17_meet : iter 58 540691164946 = iter 58 4866220484513 := by
  decide +kernel
/-- Cell 18 at j = 3580: u = 93347 + 3580*524288 = 1877044387, B = 1081177566994, arrivals 186/159. -/
theorem cell18_arrivals :
    iter 186 1081177566994 = 1 ∧ iter 159 9730598102945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081177566994 ↔ P 9730598102945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1081177566994 ≠ iter k 9730598102945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3580: u = 409824419 + 3580*452984832 = 1622095522979, B = 934327021235986, arrivals 332/332. -/
theorem cell28_arrivals :
    iter 332 934327021235986 = 1 ∧ iter 332 8408943191123873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934327021235986 ↔ P 8408943191123873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 740737251155. -/
theorem cell28_meet : iter 42 934327021235986 = iter 42 8408943191123873 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3580: [3, 4, 8, 9, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32999698 ≠ iter k 296997281 ∧
    iter k 65997586 ≠ iter k 593978273 ∧
    iter k 1056026386 ≠ iter k 9504237473 ∧
    iter k 2111958802 ≠ iter k 19007629217 ∧
    iter k 16896782098 ≠ iter k 152071038881 ∧
    iter k 33786982162 ≠ iter k 304082839457 ∧
    iter k 1081177566994 ≠ iter k 9730598102945 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3580
