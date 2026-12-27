set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3542.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3542, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3542 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3542.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3542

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










/-- Cell 0 at j = 3542: u = 0 + 3542*2 = 7084, B = 4080466, arrivals 76/95. -/
theorem cell0_arrivals :
    iter 76 4080466 = 1 ∧ iter 95 36724193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4080466 ↔ P 36724193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4080466 ≠ iter k 36724193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3542: u = 1 + 3542*4 = 14169, B = 8161426, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 8161426 = 1 ∧ iter 77 73452833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8161426 ↔ P 73452833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 1838396. -/
theorem cell1_meet : iter 18 8161426 = iter 18 73452833 := by
  decide +kernel
/-- Cell 2 at j = 3542: u = 7 + 3542*8 = 28343, B = 16325650, arrivals 124/151. -/
theorem cell2_arrivals :
    iter 124 16325650 = 1 ∧ iter 151 146930849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16325650 ↔ P 146930849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16325650 ≠ iter k 146930849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3542: u = 11 + 3542*16 = 56683, B = 32649490, arrivals 152/190. -/
theorem cell3_arrivals :
    iter 152 32649490 = 1 ∧ iter 190 293845409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32649490 ↔ P 293845409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 32649490 = iter 189 293845409 := by
  decide +kernel
/-- Cell 4 at j = 3542: u = 19 + 3542*32 = 113363, B = 65297170, arrivals 153/134. -/
theorem cell4_arrivals :
    iter 153 65297170 = 1 ∧ iter 134 587674529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65297170 ↔ P 587674529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65297170 ≠ iter k 587674529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3542: u = 3 + 3542*64 = 226691, B = 130574098, arrivals 127/100. -/
theorem cell5_arrivals :
    iter 127 130574098 = 1 ∧ iter 100 1175166881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130574098 ↔ P 1175166881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 130574098 ≠ iter k 1175166881 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3542: u = 99 + 3542*128 = 453475, B = 261201682, arrivals 163/155. -/
theorem cell6_arrivals :
    iter 163 261201682 = 1 ∧ iter 155 2350815137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261201682 ↔ P 2350815137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 261201682 = iter 162 2350815137 := by
  decide +kernel
/-- Cell 7 at j = 3542: u = 35 + 3542*256 = 906787, B = 522309394, arrivals 102/83. -/
theorem cell7_arrivals :
    iter 102 522309394 = 1 ∧ iter 83 4700784545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522309394 ↔ P 4700784545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 522309394 ≠ iter k 4700784545 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3542: u = 419 + 3542*512 = 1813923, B = 1044819730, arrivals 165/157. -/
theorem cell8_arrivals :
    iter 165 1044819730 = 1 ∧ iter 157 9403377569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044819730 ↔ P 9403377569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1044819730 = iter 164 9403377569 := by
  decide +kernel
/-- Cell 9 at j = 3542: u = 675 + 3542*1024 = 3627683, B = 2089545490, arrivals 158/196. -/
theorem cell9_arrivals :
    iter 158 2089545490 = 1 ∧ iter 196 18805909409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2089545490 ↔ P 18805909409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 195, value 2. -/
theorem cell9_meet : iter 195 2089545490 = iter 195 18805909409 := by
  decide +kernel
/-- Cell 10 at j = 3542: u = 163 + 3542*2048 = 7254179, B = 4178407186, arrivals 132/140. -/
theorem cell10_arrivals :
    iter 132 4178407186 = 1 ∧ iter 140 37605664673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4178407186 ↔ P 37605664673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4178407186 = iter 139 37605664673 := by
  decide +kernel
/-- Cell 11 at j = 3542: u = 1187 + 3542*4096 = 14509219, B = 8357310226, arrivals 95/95. -/
theorem cell11_arrivals :
    iter 95 8357310226 = 1 ∧ iter 95 75215792033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8357310226 ↔ P 75215792033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 5235122. -/
theorem cell11_meet : iter 36 8357310226 = iter 36 75215792033 := by
  decide +kernel
/-- Cell 12 at j = 3542: u = 7331 + 3542*8192 = 29023395, B = 16717475602, arrivals 161/153. -/
theorem cell12_arrivals :
    iter 161 16717475602 = 1 ∧ iter 153 150457280417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16717475602 ↔ P 150457280417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 16717475602 = iter 160 150457280417 := by
  decide +kernel
/-- Cell 13 at j = 3542: u = 3235 + 3542*16384 = 58035363, B = 33428369170, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 33428369170 = 1 ∧ iter 181 300855322529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33428369170 ↔ P 300855322529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 5036942. -/
theorem cell13_meet : iter 65 33428369170 = iter 65 300855322529 := by
  decide +kernel
/-- Cell 14 at j = 3542: u = 11427 + 3542*32768 = 116075683, B = 66859593490, arrivals 201/201. -/
theorem cell14_arrivals :
    iter 201 66859593490 = 1 ∧ iter 201 601736341409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66859593490 ↔ P 601736341409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 132, value 380. -/
theorem cell14_meet : iter 132 66859593490 = iter 132 601736341409 := by
  decide +kernel
/-- Cell 16 at j = 3542: u = 27811 + 3542*131072 = 464284835, B = 267428065042, arrivals 230/230. -/
theorem cell16_arrivals :
    iter 230 267428065042 = 1 ∧ iter 230 2406852585377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267428065042 ↔ P 2406852585377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 14907503. -/
theorem cell16_meet : iter 49 267428065042 = iter 49 2406852585377 := by
  decide +kernel
/-- Cell 17 at j = 3542: u = 224419 + 3542*262144 = 928738467, B = 534953357074, arrivals 166/204. -/
theorem cell17_arrivals :
    iter 166 534953357074 = 1 ∧ iter 204 4814580213665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534953357074 ↔ P 4814580213665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 534953357074 = iter 203 4814580213665 := by
  decide +kernel
/-- Cell 18 at j = 3542: u = 93347 + 3542*524288 = 1857121443, B = 1069701951250, arrivals 186/289. -/
theorem cell18_arrivals :
    iter 186 1069701951250 = 1 ∧ iter 289 9627317561249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069701951250 ↔ P 9627317561249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1069701951250 ≠ iter k 9627317561249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3542: u = 409824419 + 3542*452984832 = 1604882099363, B = 924412089233170, arrivals 232/210. -/
theorem cell28_arrivals :
    iter 232 924412089233170 = 1 ∧ iter 210 8319708803098529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924412089233170 ↔ P 8319708803098529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 924412089233170 = iter 231 8319708803098529 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3542: [0, 2, 4, 5, 7, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4080466 ≠ iter k 36724193 ∧
    iter k 16325650 ≠ iter k 146930849 ∧
    iter k 65297170 ≠ iter k 587674529 ∧
    iter k 130574098 ≠ iter k 1175166881 ∧
    iter k 522309394 ≠ iter k 4700784545 ∧
    iter k 1069701951250 ≠ iter k 9627317561249 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3542
