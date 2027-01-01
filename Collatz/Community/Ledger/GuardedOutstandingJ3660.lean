set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3660.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3660, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3660 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3660.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3660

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










/-- Cell 0 at j = 3660: u = 0 + 3660*2 = 7320, B = 4216402, arrivals 73/241. -/
theorem cell0_arrivals :
    iter 73 4216402 = 1 ∧ iter 241 37947617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4216402 ↔ P 37947617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 240, value 2. -/
theorem cell0_meet : iter 240 4216402 = iter 240 37947617 := by
  decide +kernel
/-- Cell 1 at j = 3660: u = 1 + 3660*4 = 14641, B = 8433298, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 8433298 = 1 ∧ iter 74 75899681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8433298 ↔ P 75899681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 5015. -/
theorem cell1_meet : iter 44 8433298 = iter 44 75899681 := by
  decide +kernel
/-- Cell 2 at j = 3660: u = 7 + 3660*8 = 29287, B = 16869394, arrivals 78/75. -/
theorem cell2_arrivals :
    iter 78 16869394 = 1 ∧ iter 75 151824545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16869394 ↔ P 151824545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16869394 ≠ iter k 151824545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3660: u = 11 + 3660*16 = 58571, B = 33736978, arrivals 122/179. -/
theorem cell3_arrivals :
    iter 122 33736978 = 1 ∧ iter 179 303632801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33736978 ↔ P 303632801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33736978 ≠ iter k 303632801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3660: u = 19 + 3660*32 = 117139, B = 67472146, arrivals 107/80. -/
theorem cell4_arrivals :
    iter 107 67472146 = 1 ∧ iter 80 607249313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67472146 ↔ P 607249313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67472146 ≠ iter k 607249313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3660: u = 3 + 3660*64 = 234243, B = 134924050, arrivals 208/81. -/
theorem cell5_arrivals :
    iter 208 134924050 = 1 ∧ iter 81 1214316449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134924050 ↔ P 1214316449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 134924050 ≠ iter k 1214316449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3660: u = 99 + 3660*128 = 468579, B = 269901586, arrivals 125/82. -/
theorem cell6_arrivals :
    iter 125 269901586 = 1 ∧ iter 82 2429114273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269901586 ↔ P 2429114273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 269901586 ≠ iter k 2429114273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3660: u = 35 + 3660*256 = 936995, B = 539709202, arrivals 213/213. -/
theorem cell7_arrivals :
    iter 213 539709202 = 1 ∧ iter 213 4857382817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539709202 ↔ P 4857382817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54031862. -/
theorem cell7_meet : iter 16 539709202 = iter 16 4857382817 := by
  decide +kernel
/-- Cell 8 at j = 3660: u = 419 + 3660*512 = 1874339, B = 1079619346, arrivals 184/111. -/
theorem cell8_arrivals :
    iter 184 1079619346 = 1 ∧ iter 111 9716574113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079619346 ↔ P 9716574113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1079619346 ≠ iter k 9716574113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3660: u = 675 + 3660*1024 = 3748515, B = 2159144722, arrivals 150/128. -/
theorem cell9_arrivals :
    iter 150 2159144722 = 1 ∧ iter 128 19432302497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2159144722 ↔ P 19432302497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 2159144722 = iter 149 19432302497 := by
  decide +kernel
/-- Cell 10 at j = 3660: u = 163 + 3660*2048 = 7495843, B = 4317605650, arrivals 113/186. -/
theorem cell10_arrivals :
    iter 113 4317605650 = 1 ∧ iter 186 38858450849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4317605650 ↔ P 38858450849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4317605650 ≠ iter k 38858450849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3660: u = 1187 + 3660*4096 = 14992547, B = 8635707154, arrivals 84/130. -/
theorem cell11_arrivals :
    iter 84 8635707154 = 1 ∧ iter 130 77721364385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8635707154 ↔ P 77721364385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 8635707154 = iter 129 77721364385 := by
  decide +kernel
/-- Cell 12 at j = 3660: u = 7331 + 3660*8192 = 29990051, B = 17274269458, arrivals 131/188. -/
theorem cell12_arrivals :
    iter 131 17274269458 = 1 ∧ iter 188 155468425121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17274269458 ↔ P 155468425121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17274269458 ≠ iter k 155468425121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3660: u = 3235 + 3660*16384 = 59968675, B = 34541956882, arrivals 124/200. -/
theorem cell13_arrivals :
    iter 124 34541956882 = 1 ∧ iter 200 310877611937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34541956882 ↔ P 310877611937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 34541956882 = iter 199 310877611937 := by
  decide +kernel
/-- Cell 14 at j = 3660: u = 11427 + 3660*32768 = 119942307, B = 69086768914, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 69086768914 = 1 ∧ iter 133 621780920225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69086768914 ↔ P 621780920225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 69321062. -/
theorem cell14_meet : iter 48 69086768914 = iter 48 621780920225 := by
  decide +kernel
/-- Cell 16 at j = 3660: u = 27811 + 3660*131072 = 479751331, B = 276336766738, arrivals 276/127. -/
theorem cell16_arrivals :
    iter 276 276336766738 = 1 ∧ iter 127 2487030900641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276336766738 ↔ P 2487030900641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 276336766738 ≠ iter k 2487030900641 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3660: u = 224419 + 3660*262144 = 959671459, B = 552770760466, arrivals 136/277. -/
theorem cell17_arrivals :
    iter 136 552770760466 = 1 ∧ iter 277 4974936844193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552770760466 ↔ P 4974936844193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 552770760466 ≠ iter k 4974936844193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3660: u = 93347 + 3660*524288 = 1918987427, B = 1105336758034, arrivals 129/316. -/
theorem cell18_arrivals :
    iter 129 1105336758034 = 1 ∧ iter 316 9948030822305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105336758034 ↔ P 9948030822305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1105336758034 ≠ iter k 9948030822305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3660: u = 409824419 + 3660*452984832 = 1658334309539, B = 955200562294546, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 955200562294546 = 1 ∧ iter 264 8596805060650913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955200562294546 ↔ P 8596805060650913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 134780612699. -/
theorem cell28_meet : iter 54 955200562294546 = iter 54 8596805060650913 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3660: [2, 3, 4, 5, 6, 8, 10, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16869394 ≠ iter k 151824545 ∧
    iter k 33736978 ≠ iter k 303632801 ∧
    iter k 67472146 ≠ iter k 607249313 ∧
    iter k 134924050 ≠ iter k 1214316449 ∧
    iter k 269901586 ≠ iter k 2429114273 ∧
    iter k 1079619346 ≠ iter k 9716574113 ∧
    iter k 4317605650 ≠ iter k 38858450849 ∧
    iter k 17274269458 ≠ iter k 155468425121 ∧
    iter k 276336766738 ≠ iter k 2487030900641 ∧
    iter k 552770760466 ≠ iter k 4974936844193 ∧
    iter k 1105336758034 ≠ iter k 9948030822305 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3660
