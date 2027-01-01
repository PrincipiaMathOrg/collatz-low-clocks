set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4194.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4194, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4194 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4194.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4194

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










/-- Cell 0 at j = 4194: u = 0 + 4194*2 = 8388, B = 4831570, arrivals 100/100. -/
theorem cell0_arrivals :
    iter 100 4831570 = 1 ∧ iter 100 43484129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4831570 ↔ P 43484129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 68951. -/
theorem cell0_meet : iter 41 4831570 = iter 41 43484129 := by
  decide +kernel
/-- Cell 1 at j = 4194: u = 1 + 4194*4 = 16777, B = 9663634, arrivals 82/136. -/
theorem cell1_arrivals :
    iter 82 9663634 = 1 ∧ iter 136 86972705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9663634 ↔ P 86972705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 9663634 = iter 135 86972705 := by
  decide +kernel
/-- Cell 2 at j = 4194: u = 7 + 4194*8 = 33559, B = 19330066, arrivals 67/175. -/
theorem cell2_arrivals :
    iter 67 19330066 = 1 ∧ iter 175 173970593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19330066 ↔ P 173970593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 19330066 = iter 174 173970593 := by
  decide +kernel
/-- Cell 3 at j = 4194: u = 11 + 4194*16 = 67115, B = 38658322, arrivals 92/68. -/
theorem cell3_arrivals :
    iter 92 38658322 = 1 ∧ iter 68 347924897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38658322 ↔ P 347924897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 91, value 2. -/
theorem cell3_meet : iter 91 38658322 = iter 91 347924897 := by
  decide +kernel
/-- Cell 4 at j = 4194: u = 19 + 4194*32 = 134227, B = 77314834, arrivals 158/166. -/
theorem cell4_arrivals :
    iter 158 77314834 = 1 ∧ iter 166 695833505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77314834 ↔ P 695833505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 165, value 2. -/
theorem cell4_meet : iter 165 77314834 = iter 165 695833505 := by
  decide +kernel
/-- Cell 5 at j = 4194: u = 3 + 4194*64 = 268419, B = 154609426, arrivals 140/167. -/
theorem cell5_arrivals :
    iter 140 154609426 = 1 ∧ iter 167 1391484833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154609426 ↔ P 1391484833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 154609426 ≠ iter k 1391484833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4194: u = 99 + 4194*128 = 536931, B = 309272338, arrivals 106/244. -/
theorem cell6_arrivals :
    iter 106 309272338 = 1 ∧ iter 244 2783451041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309272338 ↔ P 2783451041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 243, value 2. -/
theorem cell6_meet : iter 243 309272338 = iter 243 2783451041 := by
  decide +kernel
/-- Cell 7 at j = 4194: u = 35 + 4194*256 = 1073699, B = 618450706, arrivals 161/88. -/
theorem cell7_arrivals :
    iter 161 618450706 = 1 ∧ iter 88 5566056353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618450706 ↔ P 5566056353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 618450706 ≠ iter k 5566056353 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4194: u = 419 + 4194*512 = 2147747, B = 1237102354, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 1237102354 = 1 ∧ iter 143 11133921185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237102354 ↔ P 11133921185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 29390168. -/
theorem cell8_meet : iter 26 1237102354 = iter 26 11133921185 := by
  decide +kernel
/-- Cell 9 at j = 4194: u = 675 + 4194*1024 = 4295331, B = 2474110738, arrivals 144/98. -/
theorem cell9_arrivals :
    iter 144 2474110738 = 1 ∧ iter 98 22266996641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2474110738 ↔ P 22266996641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 2. -/
theorem cell9_meet : iter 143 2474110738 = iter 143 22266996641 := by
  decide +kernel
/-- Cell 10 at j = 4194: u = 163 + 4194*2048 = 8589475, B = 4947537682, arrivals 110/110. -/
theorem cell10_arrivals :
    iter 110 4947537682 = 1 ∧ iter 110 44527839137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4947537682 ↔ P 44527839137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 86, value 2333. -/
theorem cell10_meet : iter 86 4947537682 = iter 86 44527839137 := by
  decide +kernel
/-- Cell 11 at j = 4194: u = 1187 + 4194*4096 = 17179811, B = 9895571218, arrivals 211/211. -/
theorem cell11_arrivals :
    iter 211 9895571218 = 1 ∧ iter 211 89060140961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9895571218 ↔ P 89060140961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 317732159. -/
theorem cell11_meet : iter 43 9895571218 = iter 43 89060140961 := by
  decide +kernel
/-- Cell 12 at j = 4194: u = 7331 + 4194*8192 = 34364579, B = 19793997586, arrivals 166/166. -/
theorem cell12_arrivals :
    iter 166 19793997586 = 1 ∧ iter 166 178145978273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19793997586 ↔ P 178145978273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 124274. -/
theorem cell12_meet : iter 68 19793997586 = iter 68 178145978273 := by
  decide +kernel
/-- Cell 13 at j = 4194: u = 3235 + 4194*16384 = 68717731, B = 39581413138, arrivals 148/224. -/
theorem cell13_arrivals :
    iter 148 39581413138 = 1 ∧ iter 224 356232718241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39581413138 ↔ P 356232718241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 39581413138 = iter 223 356232718241 := by
  decide +kernel
/-- Cell 14 at j = 4194: u = 11427 + 4194*32768 = 137440419, B = 79165681426, arrivals 225/149. -/
theorem cell14_arrivals :
    iter 225 79165681426 = 1 ∧ iter 149 712491132833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79165681426 ↔ P 712491132833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 79165681426 = iter 224 712491132833 := by
  decide +kernel
/-- Cell 16 at j = 4194: u = 27811 + 4194*131072 = 549743779, B = 316652416786, arrivals 170/116. -/
theorem cell16_arrivals :
    iter 170 316652416786 = 1 ∧ iter 116 2849871751073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316652416786 ↔ P 2849871751073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 316652416786 = iter 169 2849871751073 := by
  decide +kernel
/-- Cell 17 at j = 4194: u = 224419 + 4194*262144 = 1099656355, B = 633402060562, arrivals 179/179. -/
theorem cell17_arrivals :
    iter 179 633402060562 = 1 ∧ iter 179 5700618545057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633402060562 ↔ P 5700618545057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 70, value 331391. -/
theorem cell17_meet : iter 70 633402060562 = iter 70 5700618545057 := by
  decide +kernel
/-- Cell 18 at j = 4194: u = 93347 + 4194*524288 = 2198957219, B = 1266599358226, arrivals 210/153. -/
theorem cell18_arrivals :
    iter 210 1266599358226 = 1 ∧ iter 153 11399394224033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1266599358226 ↔ P 11399394224033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1266599358226 ≠ iter k 11399394224033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4194: u = 409824419 + 4194*452984832 = 1900228209827, B = 1094531448860434, arrivals 345/326. -/
theorem cell28_arrivals :
    iter 345 1094531448860434 = 1 ∧ iter 326 9850783039743905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094531448860434 ↔ P 9850783039743905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1094531448860434 ≠ iter k 9850783039743905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 4194: [5, 7, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 154609426 ≠ iter k 1391484833 ∧
    iter k 618450706 ≠ iter k 5566056353 ∧
    iter k 1266599358226 ≠ iter k 11399394224033 ∧
    iter k 1094531448860434 ≠ iter k 9850783039743905 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4194
