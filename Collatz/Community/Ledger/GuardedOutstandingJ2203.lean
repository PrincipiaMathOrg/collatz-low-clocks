set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2203.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2203, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2203 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2203.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2203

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










/-- Cell 0 at j = 2203: u = 0 + 2203*2 = 4406, B = 2537938, arrivals 88/72. -/
theorem cell0_arrivals :
    iter 88 2537938 = 1 ∧ iter 72 22841441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2537938 ↔ P 22841441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 87, value 2. -/
theorem cell0_meet : iter 87 2537938 = iter 87 22841441 := by
  decide +kernel
/-- Cell 1 at j = 2203: u = 1 + 2203*4 = 8813, B = 5076370, arrivals 59/73. -/
theorem cell1_arrivals :
    iter 59 5076370 = 1 ∧ iter 73 45687329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5076370 ↔ P 45687329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 72, value 2. -/
theorem cell1_meet : iter 72 5076370 = iter 72 45687329 := by
  decide +kernel
/-- Cell 2 at j = 2203: u = 7 + 2203*8 = 17631, B = 10155538, arrivals 74/98. -/
theorem cell2_arrivals :
    iter 74 10155538 = 1 ∧ iter 98 91399841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10155538 ↔ P 91399841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 10155538 = iter 97 91399841 := by
  decide +kernel
/-- Cell 3 at j = 2203: u = 11 + 2203*16 = 35259, B = 20309266, arrivals 99/129. -/
theorem cell3_arrivals :
    iter 99 20309266 = 1 ∧ iter 129 182783393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20309266 ↔ P 182783393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 20309266 = iter 128 182783393 := by
  decide +kernel
/-- Cell 4 at j = 2203: u = 19 + 2203*32 = 70515, B = 40616722, arrivals 76/76. -/
theorem cell4_arrivals :
    iter 76 40616722 = 1 ∧ iter 76 365550497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40616722 ↔ P 365550497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 171740. -/
theorem cell4_meet : iter 38 40616722 = iter 38 365550497 := by
  decide +kernel
/-- Cell 5 at j = 2203: u = 3 + 2203*64 = 140995, B = 81213202, arrivals 77/204. -/
theorem cell5_arrivals :
    iter 77 81213202 = 1 ∧ iter 204 730918817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81213202 ↔ P 730918817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81213202 ≠ iter k 730918817 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2203: u = 99 + 2203*128 = 282083, B = 162479890, arrivals 178/102. -/
theorem cell6_arrivals :
    iter 178 162479890 = 1 ∧ iter 102 1462319009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162479890 ↔ P 1462319009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 177, value 2. -/
theorem cell6_meet : iter 177 162479890 = iter 177 1462319009 := by
  decide +kernel
/-- Cell 7 at j = 2203: u = 35 + 2203*256 = 564003, B = 324865810, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 324865810 = 1 ∧ iter 149 2923792289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324865810 ↔ P 2923792289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 4219774400. -/
theorem cell7_meet : iter 28 324865810 = iter 28 2923792289 := by
  decide +kernel
/-- Cell 8 at j = 2203: u = 419 + 2203*512 = 1128355, B = 649932562, arrivals 104/161. -/
theorem cell8_arrivals :
    iter 104 649932562 = 1 ∧ iter 161 5849393057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649932562 ↔ P 5849393057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 649932562 ≠ iter k 5849393057 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2203: u = 675 + 2203*1024 = 2256547, B = 1299771154, arrivals 113/113. -/
theorem cell9_arrivals :
    iter 113 1299771154 = 1 ∧ iter 113 11697940385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1299771154 ↔ P 11697940385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 89, value 692. -/
theorem cell9_meet : iter 89 1299771154 = iter 89 11697940385 := by
  decide +kernel
/-- Cell 10 at j = 2203: u = 163 + 2203*2048 = 4511907, B = 2598858514, arrivals 171/182. -/
theorem cell10_arrivals :
    iter 171 2598858514 = 1 ∧ iter 182 23389726625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2598858514 ↔ P 23389726625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2598858514 ≠ iter k 23389726625 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2203: u = 1187 + 2203*4096 = 9024675, B = 5198212882, arrivals 118/153. -/
theorem cell11_arrivals :
    iter 118 5198212882 = 1 ∧ iter 153 46783915937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5198212882 ↔ P 46783915937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5198212882 ≠ iter k 46783915937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2203: u = 7331 + 2203*8192 = 18054307, B = 10399280914, arrivals 203/154. -/
theorem cell12_arrivals :
    iter 203 10399280914 = 1 ∧ iter 154 93593528225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10399280914 ↔ P 93593528225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10399280914 ≠ iter k 93593528225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2203: u = 3235 + 2203*16384 = 36097187, B = 20791979794, arrivals 182/250. -/
theorem cell13_arrivals :
    iter 182 20791979794 = 1 ∧ iter 250 187127818145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20791979794 ↔ P 187127818145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 249, value 2. -/
theorem cell13_meet : iter 249 20791979794 = iter 249 187127818145 := by
  decide +kernel
/-- Cell 14 at j = 2203: u = 11427 + 2203*32768 = 72199331, B = 41586814738, arrivals 118/186. -/
theorem cell14_arrivals :
    iter 118 41586814738 = 1 ∧ iter 186 374281332641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41586814738 ↔ P 374281332641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 185, value 2. -/
theorem cell14_meet : iter 185 41586814738 = iter 185 374281332641 := by
  decide +kernel
/-- Cell 16 at j = 2203: u = 27811 + 2203*131072 = 288779427, B = 166336950034, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 166336950034 = 1 ∧ iter 177 1497032550305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166336950034 ↔ P 1497032550305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 329309237. -/
theorem cell16_meet : iter 28 166336950034 = iter 28 1497032550305 := by
  decide +kernel
/-- Cell 17 at j = 2203: u = 224419 + 2203*262144 = 577727651, B = 332771127058, arrivals 189/262. -/
theorem cell17_arrivals :
    iter 189 332771127058 = 1 ∧ iter 262 2994940143521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332771127058 ↔ P 2994940143521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 332771127058 ≠ iter k 2994940143521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2203: u = 93347 + 2203*524288 = 1155099811, B = 665337491218, arrivals 122/190. -/
theorem cell18_arrivals :
    iter 122 665337491218 = 1 ∧ iter 190 5988037420961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665337491218 ↔ P 5988037420961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 665337491218 = iter 189 5988037420961 := by
  decide +kernel
/-- Cell 28 at j = 2203: u = 409824419 + 2203*452984832 = 998335409315, B = 575041195765522, arrivals 195/214. -/
theorem cell28_arrivals :
    iter 195 575041195765522 = 1 ∧ iter 214 5175370761889697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575041195765522 ↔ P 5175370761889697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 575041195765522 ≠ iter k 5175370761889697 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2203: [5, 8, 10, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 81213202 ≠ iter k 730918817 ∧
    iter k 649932562 ≠ iter k 5849393057 ∧
    iter k 2598858514 ≠ iter k 23389726625 ∧
    iter k 5198212882 ≠ iter k 46783915937 ∧
    iter k 10399280914 ≠ iter k 93593528225 ∧
    iter k 332771127058 ≠ iter k 2994940143521 ∧
    iter k 575041195765522 ≠ iter k 5175370761889697 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2203
