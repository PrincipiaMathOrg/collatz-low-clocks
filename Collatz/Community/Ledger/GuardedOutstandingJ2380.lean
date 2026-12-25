set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2380.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2380, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2380 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2380.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2380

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










/-- Cell 0 at j = 2380: u = 0 + 2380*2 = 4760, B = 2741842, arrivals 131/180. -/
theorem cell0_arrivals :
    iter 131 2741842 = 1 ∧ iter 180 24676577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2741842 ↔ P 24676577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2741842 ≠ iter k 24676577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2380: u = 1 + 2380*4 = 9521, B = 5484178, arrivals 132/97. -/
theorem cell1_arrivals :
    iter 132 5484178 = 1 ∧ iter 97 49357601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5484178 ↔ P 49357601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5484178 ≠ iter k 49357601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2380: u = 7 + 2380*8 = 19047, B = 10971154, arrivals 60/98. -/
theorem cell2_arrivals :
    iter 60 10971154 = 1 ∧ iter 98 98740385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10971154 ↔ P 98740385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 10971154 = iter 97 98740385 := by
  decide +kernel
/-- Cell 3 at j = 2380: u = 11 + 2380*16 = 38091, B = 21940498, arrivals 99/172. -/
theorem cell3_arrivals :
    iter 99 21940498 = 1 ∧ iter 172 197464481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21940498 ↔ P 197464481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21940498 ≠ iter k 197464481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2380: u = 19 + 2380*32 = 76179, B = 43879186, arrivals 62/100. -/
theorem cell4_arrivals :
    iter 62 43879186 = 1 ∧ iter 100 394912673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43879186 ↔ P 394912673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 43879186 = iter 99 394912673 := by
  decide +kernel
/-- Cell 5 at j = 2380: u = 3 + 2380*64 = 152323, B = 87738130, arrivals 163/136. -/
theorem cell5_arrivals :
    iter 163 87738130 = 1 ∧ iter 136 789643169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87738130 ↔ P 789643169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 87738130 ≠ iter k 789643169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2380: u = 99 + 2380*128 = 304739, B = 175529746, arrivals 259/64. -/
theorem cell6_arrivals :
    iter 259 175529746 = 1 ∧ iter 64 1579767713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175529746 ↔ P 1579767713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 175529746 ≠ iter k 1579767713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2380: u = 35 + 2380*256 = 609315, B = 350965522, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 350965522 = 1 ∧ iter 103 3158689697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350965522 ↔ P 3158689697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35136182. -/
theorem cell7_meet : iter 16 350965522 = iter 16 3158689697 := by
  decide +kernel
/-- Cell 8 at j = 2380: u = 419 + 2380*512 = 1218979, B = 702131986, arrivals 120/139. -/
theorem cell8_arrivals :
    iter 120 702131986 = 1 ∧ iter 139 6319187873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702131986 ↔ P 6319187873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 702131986 ≠ iter k 6319187873 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2380: u = 675 + 2380*1024 = 2437795, B = 1404170002, arrivals 105/178. -/
theorem cell9_arrivals :
    iter 105 1404170002 = 1 ∧ iter 178 12637530017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1404170002 ↔ P 12637530017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1404170002 ≠ iter k 12637530017 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2380: u = 163 + 2380*2048 = 4874403, B = 2807656210, arrivals 141/106. -/
theorem cell10_arrivals :
    iter 141 2807656210 = 1 ∧ iter 106 25268905889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2807656210 ↔ P 25268905889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2807656210 ≠ iter k 25268905889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2380: u = 1187 + 2380*4096 = 9749667, B = 5615808274, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 5615808274 = 1 ∧ iter 169 50542274465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5615808274 ↔ P 50542274465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 4226141. -/
theorem cell11_meet : iter 50 5615808274 = iter 50 50542274465 := by
  decide +kernel
/-- Cell 12 at j = 2380: u = 7331 + 2380*8192 = 19504291, B = 11234471698, arrivals 181/138. -/
theorem cell12_arrivals :
    iter 181 11234471698 = 1 ∧ iter 138 101110245281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11234471698 ↔ P 101110245281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11234471698 ≠ iter k 101110245281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2380: u = 3235 + 2380*16384 = 38997155, B = 22462361362, arrivals 163/171. -/
theorem cell13_arrivals :
    iter 163 22462361362 = 1 ∧ iter 171 202161252257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22462361362 ↔ P 202161252257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 22462361362 = iter 170 202161252257 := by
  decide +kernel
/-- Cell 14 at j = 2380: u = 11427 + 2380*32768 = 77999267, B = 44927577874, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 44927577874 = 1 ∧ iter 172 404348200865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44927577874 ↔ P 404348200865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 173. -/
theorem cell14_meet : iter 150 44927577874 = iter 150 404348200865 := by
  decide +kernel
/-- Cell 16 at j = 2380: u = 27811 + 2380*131072 = 311979171, B = 179700002578, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 179700002578 = 1 ∧ iter 142 1617300023201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179700002578 ↔ P 1617300023201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 115, value 20378. -/
theorem cell16_meet : iter 115 179700002578 = iter 115 1617300023201 := by
  decide +kernel
/-- Cell 17 at j = 2380: u = 224419 + 2380*262144 = 624127139, B = 359497232146, arrivals 129/243. -/
theorem cell17_arrivals :
    iter 129 359497232146 = 1 ∧ iter 243 3235475089313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359497232146 ↔ P 3235475089313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 242, value 2. -/
theorem cell17_meet : iter 242 359497232146 = iter 242 3235475089313 := by
  decide +kernel
/-- Cell 18 at j = 2380: u = 93347 + 2380*524288 = 1247898787, B = 718789701394, arrivals 160/214. -/
theorem cell18_arrivals :
    iter 160 718789701394 = 1 ∧ iter 214 6469107312545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718789701394 ↔ P 6469107312545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 718789701394 = iter 213 6469107312545 := by
  decide +kernel
/-- Cell 28 at j = 2380: u = 409824419 + 2380*452984832 = 1078513724579, B = 621223905357586, arrivals 368/149. -/
theorem cell28_arrivals :
    iter 368 621223905357586 = 1 ∧ iter 149 5591015148218273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621223905357586 ↔ P 5591015148218273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 621223905357586 ≠ iter k 5591015148218273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2380: [0, 1, 3, 5, 6, 8, 9, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2741842 ≠ iter k 24676577 ∧
    iter k 5484178 ≠ iter k 49357601 ∧
    iter k 21940498 ≠ iter k 197464481 ∧
    iter k 87738130 ≠ iter k 789643169 ∧
    iter k 175529746 ≠ iter k 1579767713 ∧
    iter k 702131986 ≠ iter k 6319187873 ∧
    iter k 1404170002 ≠ iter k 12637530017 ∧
    iter k 2807656210 ≠ iter k 25268905889 ∧
    iter k 11234471698 ≠ iter k 101110245281 ∧
    iter k 621223905357586 ≠ iter k 5591015148218273 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2380
