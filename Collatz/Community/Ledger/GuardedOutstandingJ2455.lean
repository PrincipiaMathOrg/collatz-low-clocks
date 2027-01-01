set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2455.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2455, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2455 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2455.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2455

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










/-- Cell 0 at j = 2455: u = 0 + 2455*2 = 4910, B = 2828242, arrivals 112/177. -/
theorem cell0_arrivals :
    iter 112 2828242 = 1 ∧ iter 177 25454177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2828242 ↔ P 25454177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2828242 ≠ iter k 25454177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2455: u = 1 + 2455*4 = 9821, B = 5656978, arrivals 78/78. -/
theorem cell1_arrivals :
    iter 78 5656978 = 1 ∧ iter 78 50912801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5656978 ↔ P 50912801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 49, value 25544. -/
theorem cell1_meet : iter 49 5656978 = iter 49 50912801 := by
  decide +kernel
/-- Cell 2 at j = 2455: u = 7 + 2455*8 = 19647, B = 11316754, arrivals 114/133. -/
theorem cell2_arrivals :
    iter 114 11316754 = 1 ∧ iter 133 101850785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11316754 ↔ P 101850785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11316754 ≠ iter k 101850785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2455: u = 11 + 2455*16 = 39291, B = 22631698, arrivals 142/161. -/
theorem cell3_arrivals :
    iter 142 22631698 = 1 ∧ iter 161 203685281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22631698 ↔ P 203685281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22631698 ≠ iter k 203685281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2455: u = 19 + 2455*32 = 78579, B = 45261586, arrivals 78/181. -/
theorem cell4_arrivals :
    iter 78 45261586 = 1 ∧ iter 181 407354273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45261586 ↔ P 407354273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45261586 ≠ iter k 407354273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2455: u = 3 + 2455*64 = 157123, B = 90502930, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 90502930 = 1 ∧ iter 155 814526369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90502930 ↔ P 814526369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 17200817. -/
theorem cell5_meet : iter 23 90502930 = iter 23 814526369 := by
  decide +kernel
/-- Cell 6 at j = 2455: u = 99 + 2455*128 = 314339, B = 181059346, arrivals 156/118. -/
theorem cell6_arrivals :
    iter 156 181059346 = 1 ∧ iter 118 1629534113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181059346 ↔ P 1629534113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 155, value 2. -/
theorem cell6_meet : iter 155 181059346 = iter 155 1629534113 := by
  decide +kernel
/-- Cell 7 at j = 2455: u = 35 + 2455*256 = 628515, B = 362024722, arrivals 165/84. -/
theorem cell7_arrivals :
    iter 165 362024722 = 1 ∧ iter 84 3258222497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362024722 ↔ P 3258222497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 362024722 ≠ iter k 3258222497 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2455: u = 419 + 2455*512 = 1257379, B = 724250386, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 724250386 = 1 ∧ iter 120 6518253473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724250386 ↔ P 6518253473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 38713970. -/
theorem cell8_meet : iter 28 724250386 = iter 28 6518253473 := by
  decide +kernel
/-- Cell 9 at j = 2455: u = 675 + 2455*1024 = 2514595, B = 1448406802, arrivals 140/148. -/
theorem cell9_arrivals :
    iter 140 1448406802 = 1 ∧ iter 148 13035661217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1448406802 ↔ P 13035661217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 1448406802 = iter 147 13035661217 := by
  decide +kernel
/-- Cell 10 at j = 2455: u = 163 + 2455*2048 = 5028003, B = 2896129810, arrivals 187/160. -/
theorem cell10_arrivals :
    iter 187 2896129810 = 1 ∧ iter 160 26065168289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2896129810 ↔ P 26065168289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2896129810 ≠ iter k 26065168289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2455: u = 1187 + 2455*4096 = 10056867, B = 5792755474, arrivals 226/150. -/
theorem cell11_arrivals :
    iter 226 5792755474 = 1 ∧ iter 150 52134799265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5792755474 ↔ P 52134799265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 225, value 2. -/
theorem cell11_meet : iter 225 5792755474 = iter 225 52134799265 := by
  decide +kernel
/-- Cell 12 at j = 2455: u = 7331 + 2455*8192 = 20118691, B = 11588366098, arrivals 124/151. -/
theorem cell12_arrivals :
    iter 124 11588366098 = 1 ∧ iter 151 104295294881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11588366098 ↔ P 104295294881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11588366098 ≠ iter k 104295294881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2455: u = 3235 + 2455*16384 = 40225955, B = 23170150162, arrivals 171/171. -/
theorem cell13_arrivals :
    iter 171 23170150162 = 1 ∧ iter 171 208531351457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23170150162 ↔ P 208531351457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 38. -/
theorem cell13_meet : iter 156 23170150162 = iter 156 208531351457 := by
  decide +kernel
/-- Cell 14 at j = 2455: u = 11427 + 2455*32768 = 80456867, B = 46343155474, arrivals 229/153. -/
theorem cell14_arrivals :
    iter 229 46343155474 = 1 ∧ iter 153 417088399265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46343155474 ↔ P 417088399265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 46343155474 = iter 228 417088399265 := by
  decide +kernel
/-- Cell 16 at j = 2455: u = 27811 + 2455*131072 = 321809571, B = 185362312978, arrivals 166/174. -/
theorem cell16_arrivals :
    iter 166 185362312978 = 1 ∧ iter 174 1668260816801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185362312978 ↔ P 1668260816801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 185362312978 = iter 173 1668260816801 := by
  decide +kernel
/-- Cell 17 at j = 2455: u = 224419 + 2455*262144 = 643787939, B = 370821852946, arrivals 121/278. -/
theorem cell17_arrivals :
    iter 121 370821852946 = 1 ∧ iter 278 3337396676513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370821852946 ↔ P 3337396676513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 370821852946 ≠ iter k 3337396676513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2455: u = 93347 + 2455*524288 = 1287220387, B = 741438942994, arrivals 168/195. -/
theorem cell18_arrivals :
    iter 168 741438942994 = 1 ∧ iter 195 6672950486945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741438942994 ↔ P 6672950486945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 741438942994 ≠ iter k 6672950486945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2455: u = 409824419 + 2455*452984832 = 1112487586979, B = 640792850099986, arrivals 219/219. -/
theorem cell28_arrivals :
    iter 219 640792850099986 = 1 ∧ iter 219 5767135650899873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640792850099986 ↔ P 5767135650899873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 98, value 53762204. -/
theorem cell28_meet : iter 98 640792850099986 = iter 98 5767135650899873 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2455: [0, 2, 3, 4, 7, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2828242 ≠ iter k 25454177 ∧
    iter k 11316754 ≠ iter k 101850785 ∧
    iter k 22631698 ≠ iter k 203685281 ∧
    iter k 45261586 ≠ iter k 407354273 ∧
    iter k 362024722 ≠ iter k 3258222497 ∧
    iter k 2896129810 ≠ iter k 26065168289 ∧
    iter k 11588366098 ≠ iter k 104295294881 ∧
    iter k 370821852946 ≠ iter k 3337396676513 ∧
    iter k 741438942994 ≠ iter k 6672950486945 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2455
