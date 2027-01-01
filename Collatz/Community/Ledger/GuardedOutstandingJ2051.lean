set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2051.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2051, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2051 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2051.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2051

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










/-- Cell 0 at j = 2051: u = 0 + 2051*2 = 4102, B = 2362834, arrivals 69/115. -/
theorem cell0_arrivals :
    iter 69 2362834 = 1 ∧ iter 115 21265505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2362834 ↔ P 21265505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2362834 = iter 114 21265505 := by
  decide +kernel
/-- Cell 1 at j = 2051: u = 1 + 2051*4 = 8205, B = 4726162, arrivals 62/154. -/
theorem cell1_arrivals :
    iter 62 4726162 = 1 ∧ iter 154 42535457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4726162 ↔ P 42535457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4726162 = iter 153 42535457 := by
  decide +kernel
/-- Cell 2 at j = 2051: u = 7 + 2051*8 = 16415, B = 9455122, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 9455122 = 1 ∧ iter 101 85096097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9455122 ↔ P 85096097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 20. -/
theorem cell2_meet : iter 95 9455122 = iter 95 85096097 := by
  decide +kernel
/-- Cell 3 at j = 2051: u = 11 + 2051*16 = 32827, B = 18908434, arrivals 91/213. -/
theorem cell3_arrivals :
    iter 91 18908434 = 1 ∧ iter 213 170175905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18908434 ↔ P 170175905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 212, value 2. -/
theorem cell3_meet : iter 212 18908434 = iter 212 170175905 := by
  decide +kernel
/-- Cell 4 at j = 2051: u = 19 + 2051*32 = 65651, B = 37815058, arrivals 176/111. -/
theorem cell4_arrivals :
    iter 176 37815058 = 1 ∧ iter 111 340335521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37815058 ↔ P 340335521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37815058 ≠ iter k 340335521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2051: u = 3 + 2051*64 = 131267, B = 75609874, arrivals 158/123. -/
theorem cell5_arrivals :
    iter 158 75609874 = 1 ∧ iter 123 680488865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75609874 ↔ P 680488865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75609874 ≠ iter k 680488865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2051: u = 99 + 2051*128 = 262627, B = 151273234, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 151273234 = 1 ∧ iter 170 1361459105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151273234 ↔ P 1361459105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 23026538. -/
theorem cell6_meet : iter 36 151273234 = iter 36 1361459105 := by
  decide +kernel
/-- Cell 7 at j = 2051: u = 35 + 2051*256 = 525091, B = 302452498, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 302452498 = 1 ∧ iter 125 2722072481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302452498 ↔ P 2722072481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 71, value 173036. -/
theorem cell7_meet : iter 71 302452498 = iter 71 2722072481 := by
  decide +kernel
/-- Cell 8 at j = 2051: u = 419 + 2051*512 = 1050531, B = 605105938, arrivals 91/153. -/
theorem cell8_arrivals :
    iter 91 605105938 = 1 ∧ iter 153 5445953441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605105938 ↔ P 5445953441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 605105938 = iter 152 5445953441 := by
  decide +kernel
/-- Cell 9 at j = 2051: u = 675 + 2051*1024 = 2100899, B = 1210117906, arrivals 116/92. -/
theorem cell9_arrivals :
    iter 116 1210117906 = 1 ∧ iter 92 10891061153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210117906 ↔ P 10891061153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 115, value 2. -/
theorem cell9_meet : iter 115 1210117906 = iter 115 10891061153 := by
  decide +kernel
/-- Cell 10 at j = 2051: u = 163 + 2051*2048 = 4200611, B = 2419552018, arrivals 93/177. -/
theorem cell10_arrivals :
    iter 93 2419552018 = 1 ∧ iter 177 21775968161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2419552018 ↔ P 21775968161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 2419552018 = iter 176 21775968161 := by
  decide +kernel
/-- Cell 11 at j = 2051: u = 1187 + 2051*4096 = 8402083, B = 4839599890, arrivals 118/178. -/
theorem cell11_arrivals :
    iter 118 4839599890 = 1 ∧ iter 178 43556399009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4839599890 ↔ P 43556399009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 4839599890 = iter 177 43556399009 := by
  decide +kernel
/-- Cell 12 at j = 2051: u = 7331 + 2051*8192 = 16809123, B = 9682054930, arrivals 119/157. -/
theorem cell12_arrivals :
    iter 119 9682054930 = 1 ∧ iter 157 87138494369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9682054930 ↔ P 87138494369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 9682054930 = iter 156 87138494369 := by
  decide +kernel
/-- Cell 13 at j = 2051: u = 3235 + 2051*16384 = 33606819, B = 19357527826, arrivals 131/185. -/
theorem cell13_arrivals :
    iter 131 19357527826 = 1 ∧ iter 185 174217750433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19357527826 ↔ P 174217750433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 19357527826 = iter 184 174217750433 := by
  decide +kernel
/-- Cell 14 at j = 2051: u = 11427 + 2051*32768 = 67218595, B = 38717910802, arrivals 97/181. -/
theorem cell14_arrivals :
    iter 97 38717910802 = 1 ∧ iter 181 348461197217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38717910802 ↔ P 348461197217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 38717910802 = iter 180 348461197217 := by
  decide +kernel
/-- Cell 16 at j = 2051: u = 27811 + 2051*131072 = 268856483, B = 154861334290, arrivals 226/226. -/
theorem cell16_arrivals :
    iter 226 154861334290 = 1 ∧ iter 226 1393752008609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154861334290 ↔ P 1393752008609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 145510553. -/
theorem cell16_meet : iter 37 154861334290 = iter 37 1393752008609 := by
  decide +kernel
/-- Cell 17 at j = 2051: u = 224419 + 2051*262144 = 537881763, B = 309819895570, arrivals 100/254. -/
theorem cell17_arrivals :
    iter 100 309819895570 = 1 ∧ iter 254 2788379060129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309819895570 ↔ P 2788379060129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 253, value 2. -/
theorem cell17_meet : iter 253 309819895570 = iter 253 2788379060129 := by
  decide +kernel
/-- Cell 18 at j = 2051: u = 93347 + 2051*524288 = 1075408035, B = 619435028242, arrivals 136/185. -/
theorem cell18_arrivals :
    iter 136 619435028242 = 1 ∧ iter 185 5574915254177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619435028242 ↔ P 5574915254177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 619435028242 ≠ iter k 5574915254177 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2051: u = 409824419 + 2051*452984832 = 929481714851, B = 535381467754258, arrivals 190/390. -/
theorem cell28_arrivals :
    iter 190 535381467754258 = 1 ∧ iter 390 4818433209788321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535381467754258 ↔ P 4818433209788321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 389, value 2. -/
theorem cell28_meet : iter 389 535381467754258 = iter 389 4818433209788321 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2051: [4, 5, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37815058 ≠ iter k 340335521 ∧
    iter k 75609874 ≠ iter k 680488865 ∧
    iter k 619435028242 ≠ iter k 5574915254177 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2051
