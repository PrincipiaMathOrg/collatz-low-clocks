set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2371.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2371, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2371 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2371.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2371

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










/-- Cell 0 at j = 2371: u = 0 + 2371*2 = 4742, B = 2731474, arrivals 131/142. -/
theorem cell0_arrivals :
    iter 131 2731474 = 1 ∧ iter 142 24583265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2731474 ↔ P 24583265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2731474 ≠ iter k 24583265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2371: u = 1 + 2371*4 = 9485, B = 5463442, arrivals 132/132. -/
theorem cell1_arrivals :
    iter 132 5463442 = 1 ∧ iter 132 49170977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5463442 ↔ P 49170977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 173063. -/
theorem cell1_meet : iter 24 5463442 = iter 24 49170977 := by
  decide +kernel
/-- Cell 2 at j = 2371: u = 7 + 2371*8 = 18975, B = 10929682, arrivals 133/133. -/
theorem cell2_arrivals :
    iter 133 10929682 = 1 ∧ iter 133 98367137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10929682 ↔ P 98367137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 20540. -/
theorem cell2_meet : iter 36 10929682 = iter 36 98367137 := by
  decide +kernel
/-- Cell 3 at j = 2371: u = 11 + 2371*16 = 37947, B = 21857554, arrivals 172/172. -/
theorem cell3_arrivals :
    iter 172 21857554 = 1 ∧ iter 172 196717985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21857554 ↔ P 196717985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 84, value 3341. -/
theorem cell3_meet : iter 84 21857554 = iter 84 196717985 := by
  decide +kernel
/-- Cell 4 at j = 2371: u = 19 + 2371*32 = 75891, B = 43713298, arrivals 116/173. -/
theorem cell4_arrivals :
    iter 116 43713298 = 1 ∧ iter 173 393419681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43713298 ↔ P 393419681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43713298 ≠ iter k 393419681 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2371: u = 3 + 2371*64 = 151747, B = 87406354, arrivals 147/147. -/
theorem cell5_arrivals :
    iter 147 87406354 = 1 ∧ iter 147 786657185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87406354 ↔ P 786657185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 2104868. -/
theorem cell5_meet : iter 45 87406354 = iter 45 786657185 := by
  decide +kernel
/-- Cell 6 at j = 2371: u = 99 + 2371*128 = 303587, B = 174866194, arrivals 167/148. -/
theorem cell6_arrivals :
    iter 167 174866194 = 1 ∧ iter 148 1573795745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174866194 ↔ P 1573795745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 174866194 ≠ iter k 1573795745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2371: u = 35 + 2371*256 = 607011, B = 349638418, arrivals 133/81. -/
theorem cell7_arrivals :
    iter 133 349638418 = 1 ∧ iter 81 3146745761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349638418 ↔ P 3146745761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 132, value 2. -/
theorem cell7_meet : iter 132 349638418 = iter 132 3146745761 := by
  decide +kernel
/-- Cell 8 at j = 2371: u = 419 + 2371*512 = 1214371, B = 699477778, arrivals 177/150. -/
theorem cell8_arrivals :
    iter 177 699477778 = 1 ∧ iter 150 6295300001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699477778 ↔ P 6295300001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 699477778 ≠ iter k 6295300001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2371: u = 675 + 2371*1024 = 2428579, B = 1398861586, arrivals 140/151. -/
theorem cell9_arrivals :
    iter 140 1398861586 = 1 ∧ iter 151 12589754273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1398861586 ↔ P 12589754273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1398861586 ≠ iter k 12589754273 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2371: u = 163 + 2371*2048 = 4855971, B = 2797039378, arrivals 179/87. -/
theorem cell10_arrivals :
    iter 179 2797039378 = 1 ∧ iter 87 25173354401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2797039378 ↔ P 25173354401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2797039378 = iter 178 25173354401 := by
  decide +kernel
/-- Cell 11 at j = 2371: u = 1187 + 2371*4096 = 9712803, B = 5594574610, arrivals 137/207. -/
theorem cell11_arrivals :
    iter 137 5594574610 = 1 ∧ iter 207 50351171489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5594574610 ↔ P 50351171489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 5594574610 = iter 206 50351171489 := by
  decide +kernel
/-- Cell 12 at j = 2371: u = 7331 + 2371*8192 = 19430563, B = 11192004370, arrivals 135/143. -/
theorem cell12_arrivals :
    iter 135 11192004370 = 1 ∧ iter 143 100728039329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11192004370 ↔ P 100728039329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 11192004370 = iter 142 100728039329 := by
  decide +kernel
/-- Cell 13 at j = 2371: u = 3235 + 2371*16384 = 38849699, B = 22377426706, arrivals 139/163. -/
theorem cell13_arrivals :
    iter 139 22377426706 = 1 ∧ iter 163 201396840353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22377426706 ↔ P 201396840353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 162, value 2. -/
theorem cell13_meet : iter 162 22377426706 = iter 162 201396840353 := by
  decide +kernel
/-- Cell 14 at j = 2371: u = 11427 + 2371*32768 = 77704355, B = 44757708562, arrivals 164/156. -/
theorem cell14_arrivals :
    iter 164 44757708562 = 1 ∧ iter 156 402819377057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44757708562 ↔ P 402819377057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 44757708562 = iter 163 402819377057 := by
  decide +kernel
/-- Cell 16 at j = 2371: u = 27811 + 2371*131072 = 310799523, B = 179020525330, arrivals 174/158. -/
theorem cell16_arrivals :
    iter 174 179020525330 = 1 ∧ iter 158 1611184727969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179020525330 ↔ P 1611184727969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 179020525330 = iter 173 1611184727969 := by
  decide +kernel
/-- Cell 17 at j = 2371: u = 224419 + 2371*262144 = 621767843, B = 358138277650, arrivals 143/194. -/
theorem cell17_arrivals :
    iter 143 358138277650 = 1 ∧ iter 194 3223244498849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358138277650 ↔ P 3223244498849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 358138277650 ≠ iter k 3223244498849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2371: u = 93347 + 2371*524288 = 1243180195, B = 716071792402, arrivals 160/176. -/
theorem cell18_arrivals :
    iter 160 716071792402 = 1 ∧ iter 176 6444646131617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716071792402 ↔ P 6444646131617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 716071792402 = iter 175 6444646131617 := by
  decide +kernel
/-- Cell 28 at j = 2371: u = 409824419 + 2371*452984832 = 1074436861091, B = 618875631988498, arrivals 184/233. -/
theorem cell28_arrivals :
    iter 184 618875631988498 = 1 ∧ iter 233 5569880687896481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618875631988498 ↔ P 5569880687896481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 618875631988498 ≠ iter k 5569880687896481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2371: [0, 4, 6, 8, 9, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2731474 ≠ iter k 24583265 ∧
    iter k 43713298 ≠ iter k 393419681 ∧
    iter k 174866194 ≠ iter k 1573795745 ∧
    iter k 699477778 ≠ iter k 6295300001 ∧
    iter k 1398861586 ≠ iter k 12589754273 ∧
    iter k 358138277650 ≠ iter k 3223244498849 ∧
    iter k 618875631988498 ≠ iter k 5569880687896481 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2371
