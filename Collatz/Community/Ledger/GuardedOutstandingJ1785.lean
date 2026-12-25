set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1785.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1785, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1785 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1785.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1785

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










/-- Cell 0 at j = 1785: u = 0 + 1785*2 = 3570, B = 2056402, arrivals 129/156. -/
theorem cell0_arrivals :
    iter 129 2056402 = 1 ∧ iter 156 18507617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2056402 ↔ P 18507617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2056402 ≠ iter k 18507617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1785: u = 1 + 1785*4 = 7141, B = 4113298, arrivals 130/168. -/
theorem cell1_arrivals :
    iter 130 4113298 = 1 ∧ iter 168 37019681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4113298 ↔ P 37019681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 167, value 2. -/
theorem cell1_meet : iter 167 4113298 = iter 167 37019681 := by
  decide +kernel
/-- Cell 2 at j = 1785: u = 7 + 1785*8 = 14287, B = 8229394, arrivals 74/234. -/
theorem cell2_arrivals :
    iter 74 8229394 = 1 ∧ iter 234 74064545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8229394 ↔ P 74064545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 233, value 2. -/
theorem cell2_meet : iter 233 8229394 = iter 233 74064545 := by
  decide +kernel
/-- Cell 3 at j = 1785: u = 11 + 1785*16 = 28571, B = 16456978, arrivals 113/113. -/
theorem cell3_arrivals :
    iter 113 16456978 = 1 ∧ iter 113 148112801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16456978 ↔ P 148112801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 4961. -/
theorem cell3_meet : iter 64 16456978 = iter 64 148112801 := by
  decide +kernel
/-- Cell 4 at j = 1785: u = 19 + 1785*32 = 57139, B = 32912146, arrivals 171/144. -/
theorem cell4_arrivals :
    iter 171 32912146 = 1 ∧ iter 144 296209313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32912146 ↔ P 296209313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32912146 ≠ iter k 296209313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1785: u = 3 + 1785*64 = 114243, B = 65804050, arrivals 161/99. -/
theorem cell5_arrivals :
    iter 161 65804050 = 1 ∧ iter 99 592236449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65804050 ↔ P 592236449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 65804050 = iter 160 592236449 := by
  decide +kernel
/-- Cell 6 at j = 1785: u = 99 + 1785*128 = 228579, B = 131661586, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 131661586 = 1 ∧ iter 146 1184954273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131661586 ↔ P 1184954273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 14828654. -/
theorem cell6_meet : iter 19 131661586 = iter 19 1184954273 := by
  decide +kernel
/-- Cell 7 at j = 1785: u = 35 + 1785*256 = 456995, B = 263229202, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 263229202 = 1 ∧ iter 163 2369062817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263229202 ↔ P 2369062817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 39528965. -/
theorem cell7_meet : iter 17 263229202 = iter 17 2369062817 := by
  decide +kernel
/-- Cell 8 at j = 1785: u = 419 + 1785*512 = 914339, B = 526659346, arrivals 213/118. -/
theorem cell8_arrivals :
    iter 213 526659346 = 1 ∧ iter 118 4739934113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526659346 ↔ P 4739934113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 526659346 ≠ iter k 4739934113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1785: u = 675 + 1785*1024 = 1828515, B = 1053224722, arrivals 203/119. -/
theorem cell9_arrivals :
    iter 203 1053224722 = 1 ∧ iter 119 9479022497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053224722 ↔ P 9479022497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 202, value 2. -/
theorem cell9_meet : iter 202 1053224722 = iter 202 9479022497 := by
  decide +kernel
/-- Cell 10 at j = 1785: u = 163 + 1785*2048 = 3655843, B = 2105765650, arrivals 166/166. -/
theorem cell10_arrivals :
    iter 166 2105765650 = 1 ∧ iter 166 18951890849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2105765650 ↔ P 18951890849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 22537676. -/
theorem cell10_meet : iter 43 2105765650 = iter 43 18951890849 := by
  decide +kernel
/-- Cell 11 at j = 1785: u = 1187 + 1785*4096 = 7312547, B = 4212027154, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 4212027154 = 1 ∧ iter 167 37908244385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4212027154 ↔ P 37908244385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 66710828. -/
theorem cell11_meet : iter 25 4212027154 = iter 25 37908244385 := by
  decide +kernel
/-- Cell 12 at j = 1785: u = 7331 + 1785*8192 = 14630051, B = 8426909458, arrivals 68/206. -/
theorem cell12_arrivals :
    iter 68 8426909458 = 1 ∧ iter 206 75842185121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8426909458 ↔ P 75842185121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 205, value 2. -/
theorem cell12_meet : iter 205 8426909458 = iter 205 75842185121 := by
  decide +kernel
/-- Cell 13 at j = 1785: u = 3235 + 1785*16384 = 29248675, B = 16847236882, arrivals 107/169. -/
theorem cell13_arrivals :
    iter 107 16847236882 = 1 ∧ iter 169 151625131937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16847236882 ↔ P 151625131937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 16847236882 = iter 168 151625131937 := by
  decide +kernel
/-- Cell 14 at j = 1785: u = 11427 + 1785*32768 = 58502307, B = 33697328914, arrivals 124/154. -/
theorem cell14_arrivals :
    iter 124 33697328914 = 1 ∧ iter 154 303275960225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33697328914 ↔ P 303275960225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 33697328914 = iter 153 303275960225 := by
  decide +kernel
/-- Cell 16 at j = 1785: u = 27811 + 1785*131072 = 233991331, B = 134779006738, arrivals 172/172. -/
theorem cell16_arrivals :
    iter 172 134779006738 = 1 ∧ iter 172 1213011060641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134779006738 ↔ P 1213011060641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 692. -/
theorem cell16_meet : iter 148 134779006738 = iter 148 1213011060641 := by
  decide +kernel
/-- Cell 17 at j = 1785: u = 224419 + 1785*262144 = 468151459, B = 269655240466, arrivals 157/211. -/
theorem cell17_arrivals :
    iter 157 269655240466 = 1 ∧ iter 211 2426897164193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269655240466 ↔ P 2426897164193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 210, value 2. -/
theorem cell17_meet : iter 210 269655240466 = iter 210 2426897164193 := by
  decide +kernel
/-- Cell 18 at j = 1785: u = 93347 + 1785*524288 = 935947427, B = 539105718034, arrivals 174/174. -/
theorem cell18_arrivals :
    iter 174 539105718034 = 1 ∧ iter 174 4851951462305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539105718034 ↔ P 4851951462305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 152, value 173. -/
theorem cell18_meet : iter 152 539105718034 = iter 152 4851951462305 := by
  decide +kernel
/-- Cell 28 at j = 1785: u = 409824419 + 1785*452984832 = 808987749539, B = 465976943734546, arrivals 255/263. -/
theorem cell28_arrivals :
    iter 255 465976943734546 = 1 ∧ iter 263 4193792493610913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465976943734546 ↔ P 4193792493610913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 262, value 2. -/
theorem cell28_meet : iter 262 465976943734546 = iter 262 4193792493610913 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1785: [0, 4, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2056402 ≠ iter k 18507617 ∧
    iter k 32912146 ≠ iter k 296209313 ∧
    iter k 526659346 ≠ iter k 4739934113 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ1785
