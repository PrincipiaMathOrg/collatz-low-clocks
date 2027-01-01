set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1593.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1593, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1593 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1593.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1593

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










/-- Cell 0 at j = 1593: u = 0 + 1593*2 = 3186, B = 1835218, arrivals 75/116. -/
theorem cell0_arrivals :
    iter 75 1835218 = 1 ∧ iter 116 16516961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1835218 ↔ P 16516961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1835218 ≠ iter k 16516961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1593: u = 1 + 1593*4 = 6373, B = 3670930, arrivals 133/133. -/
theorem cell1_arrivals :
    iter 133 3670930 = 1 ∧ iter 133 33038369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3670930 ↔ P 33038369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 36794. -/
theorem cell1_meet : iter 32 3670930 = iter 32 33038369 := by
  decide +kernel
/-- Cell 2 at j = 1593: u = 7 + 1593*8 = 12751, B = 7344658, arrivals 115/180. -/
theorem cell2_arrivals :
    iter 115 7344658 = 1 ∧ iter 180 66101921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7344658 ↔ P 66101921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7344658 ≠ iter k 66101921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1593: u = 11 + 1593*16 = 25499, B = 14687506, arrivals 135/116. -/
theorem cell3_arrivals :
    iter 135 14687506 = 1 ∧ iter 116 132187553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14687506 ↔ P 132187553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14687506 ≠ iter k 132187553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1593: u = 19 + 1593*32 = 50995, B = 29373202, arrivals 155/166. -/
theorem cell4_arrivals :
    iter 155 29373202 = 1 ∧ iter 166 264358817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29373202 ↔ P 264358817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29373202 ≠ iter k 264358817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1593: u = 3 + 1593*64 = 101955, B = 58726162, arrivals 99/121. -/
theorem cell5_arrivals :
    iter 99 58726162 = 1 ∧ iter 121 528535457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58726162 ↔ P 528535457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 120, value 2. -/
theorem cell5_meet : iter 120 58726162 = iter 120 528535457 := by
  decide +kernel
/-- Cell 6 at j = 1593: u = 99 + 1593*128 = 204003, B = 117505810, arrivals 149/149. -/
theorem cell6_arrivals :
    iter 149 117505810 = 1 ∧ iter 149 1057552289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117505810 ↔ P 1057552289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 13234331. -/
theorem cell6_meet : iter 19 117505810 = iter 19 1057552289 := by
  decide +kernel
/-- Cell 7 at j = 1593: u = 35 + 1593*256 = 407843, B = 234917650, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 234917650 = 1 ∧ iter 101 2114258849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234917650 ↔ P 2114258849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 35277437. -/
theorem cell7_meet : iter 17 234917650 = iter 17 2114258849 := by
  decide +kernel
/-- Cell 8 at j = 1593: u = 419 + 1593*512 = 816035, B = 470036242, arrivals 121/86. -/
theorem cell8_arrivals :
    iter 121 470036242 = 1 ∧ iter 86 4230326177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470036242 ↔ P 4230326177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 470036242 ≠ iter k 4230326177 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1593: u = 675 + 1593*1024 = 1631907, B = 939978514, arrivals 122/141. -/
theorem cell9_arrivals :
    iter 122 939978514 = 1 ∧ iter 141 8459806625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939978514 ↔ P 8459806625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 939978514 ≠ iter k 8459806625 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1593: u = 163 + 1593*2048 = 3262627, B = 1879273234, arrivals 126/126. -/
theorem cell10_arrivals :
    iter 126 1879273234 = 1 ∧ iter 126 16913459105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1879273234 ↔ P 16913459105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 53, value 4773044. -/
theorem cell10_meet : iter 53 1879273234 = iter 53 16913459105 := by
  decide +kernel
/-- Cell 11 at j = 1593: u = 1187 + 1593*4096 = 6526115, B = 3759042322, arrivals 135/154. -/
theorem cell11_arrivals :
    iter 135 3759042322 = 1 ∧ iter 154 33831380897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3759042322 ↔ P 33831380897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3759042322 ≠ iter k 33831380897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1593: u = 7331 + 1593*8192 = 13057187, B = 7520939794, arrivals 79/266. -/
theorem cell12_arrivals :
    iter 79 7520939794 = 1 ∧ iter 266 67688458145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7520939794 ↔ P 67688458145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7520939794 ≠ iter k 67688458145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1593: u = 3235 + 1593*16384 = 26102947, B = 15035297554, arrivals 129/202. -/
theorem cell13_arrivals :
    iter 129 15035297554 = 1 ∧ iter 202 135317677985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15035297554 ↔ P 135317677985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15035297554 ≠ iter k 135317677985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1593: u = 11427 + 1593*32768 = 52210851, B = 30073450258, arrivals 184/184. -/
theorem cell14_arrivals :
    iter 184 30073450258 = 1 ∧ iter 184 270661052321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30073450258 ↔ P 270661052321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 58, value 64446956. -/
theorem cell14_meet : iter 58 30073450258 = iter 58 270661052321 := by
  decide +kernel
/-- Cell 16 at j = 1593: u = 27811 + 1593*131072 = 208825507, B = 120283492114, arrivals 186/186. -/
theorem cell16_arrivals :
    iter 186 120283492114 = 1 ∧ iter 186 1082551429025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120283492114 ↔ P 1082551429025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 133950314. -/
theorem cell16_meet : iter 32 120283492114 = iter 32 1082551429025 := by
  decide +kernel
/-- Cell 17 at j = 1593: u = 224419 + 1593*262144 = 417819811, B = 240664211218, arrivals 95/168. -/
theorem cell17_arrivals :
    iter 95 240664211218 = 1 ∧ iter 168 2165977900961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240664211218 ↔ P 2165977900961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 240664211218 ≠ iter k 2165977900961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1593: u = 93347 + 1593*524288 = 835284131, B = 481123659538, arrivals 134/207. -/
theorem cell18_arrivals :
    iter 134 481123659538 = 1 ∧ iter 207 4330112935841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481123659538 ↔ P 4330112935841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 481123659538 ≠ iter k 4330112935841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1593: u = 409824419 + 1593*452984832 = 722014661795, B = 415880445194002, arrivals 174/304. -/
theorem cell28_arrivals :
    iter 174 415880445194002 = 1 ∧ iter 304 3742924006746017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415880445194002 ↔ P 3742924006746017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 303, value 2. -/
theorem cell28_meet : iter 303 415880445194002 = iter 303 3742924006746017 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1593: [0, 2, 3, 4, 8, 9, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1835218 ≠ iter k 16516961 ∧
    iter k 7344658 ≠ iter k 66101921 ∧
    iter k 14687506 ≠ iter k 132187553 ∧
    iter k 29373202 ≠ iter k 264358817 ∧
    iter k 470036242 ≠ iter k 4230326177 ∧
    iter k 939978514 ≠ iter k 8459806625 ∧
    iter k 3759042322 ≠ iter k 33831380897 ∧
    iter k 7520939794 ≠ iter k 67688458145 ∧
    iter k 15035297554 ≠ iter k 135317677985 ∧
    iter k 240664211218 ≠ iter k 2165977900961 ∧
    iter k 481123659538 ≠ iter k 4330112935841 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1593
