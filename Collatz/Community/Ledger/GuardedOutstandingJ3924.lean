set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3924.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3924, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3924 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3924.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3924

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










/-- Cell 0 at j = 3924: u = 0 + 3924*2 = 7848, B = 4520530, arrivals 146/165. -/
theorem cell0_arrivals :
    iter 146 4520530 = 1 ∧ iter 165 40684769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4520530 ↔ P 40684769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4520530 ≠ iter k 40684769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3924: u = 1 + 3924*4 = 15697, B = 9041554, arrivals 63/109. -/
theorem cell1_arrivals :
    iter 63 9041554 = 1 ∧ iter 109 81373985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9041554 ↔ P 81373985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 9041554 = iter 108 81373985 := by
  decide +kernel
/-- Cell 2 at j = 3924: u = 7 + 3924*8 = 31399, B = 18085906, arrivals 94/159. -/
theorem cell2_arrivals :
    iter 94 18085906 = 1 ∧ iter 159 162773153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18085906 ↔ P 162773153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18085906 ≠ iter k 162773153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3924: u = 11 + 3924*16 = 62795, B = 36170002, arrivals 160/214. -/
theorem cell3_arrivals :
    iter 160 36170002 = 1 ∧ iter 214 325530017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36170002 ↔ P 325530017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 213, value 2. -/
theorem cell3_meet : iter 213 36170002 = iter 213 325530017 := by
  decide +kernel
/-- Cell 4 at j = 3924: u = 19 + 3924*32 = 125587, B = 72338194, arrivals 96/112. -/
theorem cell4_arrivals :
    iter 96 72338194 = 1 ∧ iter 112 651043745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72338194 ↔ P 651043745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 72338194 = iter 111 651043745 := by
  decide +kernel
/-- Cell 5 at j = 3924: u = 3 + 3924*64 = 251139, B = 144656146, arrivals 254/151. -/
theorem cell5_arrivals :
    iter 254 144656146 = 1 ∧ iter 151 1301905313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144656146 ↔ P 1301905313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144656146 ≠ iter k 1301905313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3924: u = 99 + 3924*128 = 502371, B = 289365778, arrivals 98/163. -/
theorem cell6_arrivals :
    iter 98 289365778 = 1 ∧ iter 163 2604292001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289365778 ↔ P 2604292001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 289365778 ≠ iter k 2604292001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3924: u = 35 + 3924*256 = 1004579, B = 578637586, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 578637586 = 1 ∧ iter 115 5207738273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578637586 ↔ P 5207738273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57929096. -/
theorem cell7_meet : iter 16 578637586 = iter 16 5207738273 := by
  decide +kernel
/-- Cell 8 at j = 3924: u = 419 + 3924*512 = 2009507, B = 1157476114, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1157476114 = 1 ∧ iter 100 10417285025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157476114 ↔ P 10417285025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 15467888. -/
theorem cell8_meet : iter 30 1157476114 = iter 30 10417285025 := by
  decide +kernel
/-- Cell 9 at j = 3924: u = 675 + 3924*1024 = 4018851, B = 2314858258, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 2314858258 = 1 ∧ iter 158 20833724321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2314858258 ↔ P 20833724321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 83, value 6364055. -/
theorem cell9_meet : iter 83 2314858258 = iter 83 20833724321 := by
  decide +kernel
/-- Cell 10 at j = 3924: u = 163 + 3924*2048 = 8036515, B = 4629032722, arrivals 213/175. -/
theorem cell10_arrivals :
    iter 213 4629032722 = 1 ∧ iter 175 41661294497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4629032722 ↔ P 41661294497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4629032722 = iter 212 41661294497 := by
  decide +kernel
/-- Cell 11 at j = 3924: u = 1187 + 3924*4096 = 16073891, B = 9258561298, arrivals 160/119. -/
theorem cell11_arrivals :
    iter 160 9258561298 = 1 ∧ iter 119 83327051681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9258561298 ↔ P 83327051681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9258561298 ≠ iter k 83327051681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3924: u = 7331 + 3924*8192 = 32152739, B = 18519977746, arrivals 120/139. -/
theorem cell12_arrivals :
    iter 120 18519977746 = 1 ∧ iter 139 166679799713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18519977746 ↔ P 166679799713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18519977746 ≠ iter k 166679799713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3924: u = 3235 + 3924*16384 = 64294051, B = 37033373458, arrivals 159/178. -/
theorem cell13_arrivals :
    iter 159 37033373458 = 1 ∧ iter 178 333300361121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37033373458 ↔ P 333300361121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37033373458 ≠ iter k 333300361121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3924: u = 11427 + 3924*32768 = 128593059, B = 74069602066, arrivals 141/174. -/
theorem cell14_arrivals :
    iter 141 74069602066 = 1 ∧ iter 174 666626418593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74069602066 ↔ P 666626418593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74069602066 ≠ iter k 666626418593 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3924: u = 27811 + 3924*131072 = 514354339, B = 296268099346, arrivals 238/238. -/
theorem cell16_arrivals :
    iter 238 296268099346 = 1 ∧ iter 238 2666412894113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296268099346 ↔ P 2666412894113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 83, value 10055630. -/
theorem cell16_meet : iter 83 296268099346 = iter 83 2666412894113 := by
  decide +kernel
/-- Cell 17 at j = 3924: u = 224419 + 3924*262144 = 1028877475, B = 592633425682, arrivals 174/166. -/
theorem cell17_arrivals :
    iter 174 592633425682 = 1 ∧ iter 166 5333700831137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592633425682 ↔ P 5333700831137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 592633425682 = iter 173 5333700831137 := by
  decide +kernel
/-- Cell 18 at j = 3924: u = 93347 + 3924*524288 = 2057399459, B = 1185062088466, arrivals 145/164. -/
theorem cell18_arrivals :
    iter 145 1185062088466 = 1 ∧ iter 164 10665558796193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185062088466 ↔ P 10665558796193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1185062088466 ≠ iter k 10665558796193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3924: u = 409824419 + 3924*452984832 = 1777922305187, B = 1024083247787794, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 1024083247787794 = 1 ∧ iter 207 9216749230090145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024083247787794 ↔ P 9216749230090145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 1217844383195. -/
theorem cell28_meet : iter 43 1024083247787794 = iter 43 9216749230090145 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3924: [0, 2, 5, 6, 11, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4520530 ≠ iter k 40684769 ∧
    iter k 18085906 ≠ iter k 162773153 ∧
    iter k 144656146 ≠ iter k 1301905313 ∧
    iter k 289365778 ≠ iter k 2604292001 ∧
    iter k 9258561298 ≠ iter k 83327051681 ∧
    iter k 18519977746 ≠ iter k 166679799713 ∧
    iter k 37033373458 ≠ iter k 333300361121 ∧
    iter k 74069602066 ≠ iter k 666626418593 ∧
    iter k 1185062088466 ≠ iter k 10665558796193 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3924
