set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2297.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2297, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2297 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2297.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2297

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










/-- Cell 0 at j = 2297: u = 0 + 2297*2 = 4594, B = 2646226, arrivals 85/85. -/
theorem cell0_arrivals :
    iter 85 2646226 = 1 ∧ iter 85 23816033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2646226 ↔ P 23816033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 100703. -/
theorem cell0_meet : iter 38 2646226 = iter 38 23816033 := by
  decide +kernel
/-- Cell 1 at j = 2297: u = 1 + 2297*4 = 9189, B = 5292946, arrivals 113/235. -/
theorem cell1_arrivals :
    iter 113 5292946 = 1 ∧ iter 235 47636513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5292946 ↔ P 47636513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 234, value 2. -/
theorem cell1_meet : iter 234 5292946 = iter 234 47636513 := by
  decide +kernel
/-- Cell 2 at j = 2297: u = 7 + 2297*8 = 18383, B = 10588690, arrivals 87/87. -/
theorem cell2_arrivals :
    iter 87 10588690 = 1 ∧ iter 87 95298209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10588690 ↔ P 95298209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 72, value 38. -/
theorem cell2_meet : iter 72 10588690 = iter 72 95298209 := by
  decide +kernel
/-- Cell 3 at j = 2297: u = 11 + 2297*16 = 36763, B = 21175570, arrivals 172/172. -/
theorem cell3_arrivals :
    iter 172 21175570 = 1 ∧ iter 172 190580129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21175570 ↔ P 190580129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 13582991. -/
theorem cell3_meet : iter 26 21175570 = iter 26 190580129 := by
  decide +kernel
/-- Cell 4 at j = 2297: u = 19 + 2297*32 = 73523, B = 42349330, arrivals 192/173. -/
theorem cell4_arrivals :
    iter 192 42349330 = 1 ∧ iter 173 381143969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42349330 ↔ P 381143969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42349330 ≠ iter k 381143969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2297: u = 3 + 2297*64 = 147011, B = 84678418, arrivals 139/139. -/
theorem cell5_arrivals :
    iter 139 84678418 = 1 ∧ iter 139 762105761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84678418 ↔ P 762105761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 22914839. -/
theorem cell5_meet : iter 32 84678418 = iter 32 762105761 := by
  decide +kernel
/-- Cell 6 at j = 2297: u = 99 + 2297*128 = 294115, B = 169410322, arrivals 175/175. -/
theorem cell6_arrivals :
    iter 175 169410322 = 1 ∧ iter 175 1524692897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169410322 ↔ P 1524692897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 19080182. -/
theorem cell6_meet : iter 19 169410322 = iter 19 1524692897 := by
  decide +kernel
/-- Cell 7 at j = 2297: u = 35 + 2297*256 = 588067, B = 338726674, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 338726674 = 1 ∧ iter 119 3048540065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338726674 ↔ P 3048540065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 50866373. -/
theorem cell7_meet : iter 17 338726674 = iter 17 3048540065 := by
  decide +kernel
/-- Cell 8 at j = 2297: u = 419 + 2297*512 = 1176483, B = 677654290, arrivals 150/93. -/
theorem cell8_arrivals :
    iter 150 677654290 = 1 ∧ iter 93 6098888609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677654290 ↔ P 6098888609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 677654290 ≠ iter k 6098888609 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2297: u = 675 + 2297*1024 = 2352803, B = 1355214610, arrivals 94/235. -/
theorem cell9_arrivals :
    iter 94 1355214610 = 1 ∧ iter 235 12196931489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1355214610 ↔ P 12196931489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1355214610 ≠ iter k 12196931489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2297: u = 163 + 2297*2048 = 4704419, B = 2709745426, arrivals 95/144. -/
theorem cell10_arrivals :
    iter 95 2709745426 = 1 ∧ iter 144 24387708833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2709745426 ↔ P 24387708833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2709745426 ≠ iter k 24387708833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2297: u = 1187 + 2297*4096 = 9409699, B = 5419986706, arrivals 134/134. -/
theorem cell11_arrivals :
    iter 134 5419986706 = 1 ∧ iter 134 48779880353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5419986706 ↔ P 48779880353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 85842704. -/
theorem cell11_meet : iter 25 5419986706 = iter 25 48779880353 := by
  decide +kernel
/-- Cell 12 at j = 2297: u = 7331 + 2297*8192 = 18824355, B = 10842828562, arrivals 200/181. -/
theorem cell12_arrivals :
    iter 200 10842828562 = 1 ∧ iter 181 97585457057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10842828562 ↔ P 97585457057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10842828562 ≠ iter k 97585457057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2297: u = 3235 + 2297*16384 = 37637283, B = 21679075090, arrivals 125/125. -/
theorem cell13_arrivals :
    iter 125 21679075090 = 1 ∧ iter 125 195111675809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21679075090 ↔ P 195111675809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 1010. -/
theorem cell13_meet : iter 83 21679075090 = iter 83 195111675809 := by
  decide +kernel
/-- Cell 14 at j = 2297: u = 11427 + 2297*32768 = 75279523, B = 43361005330, arrivals 210/129. -/
theorem cell14_arrivals :
    iter 210 43361005330 = 1 ∧ iter 129 390249047969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43361005330 ↔ P 390249047969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43361005330 ≠ iter k 390249047969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2297: u = 27811 + 2297*131072 = 301100195, B = 173433712402, arrivals 131/128. -/
theorem cell16_arrivals :
    iter 131 173433712402 = 1 ∧ iter 128 1560903411617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173433712402 ↔ P 1560903411617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 173433712402 ≠ iter k 1560903411617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2297: u = 224419 + 2297*262144 = 602369187, B = 346964651794, arrivals 132/102. -/
theorem cell17_arrivals :
    iter 132 346964651794 = 1 ∧ iter 102 3122681866145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346964651794 ↔ P 3122681866145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 131, value 2. -/
theorem cell17_meet : iter 131 346964651794 = iter 131 3122681866145 := by
  decide +kernel
/-- Cell 18 at j = 2297: u = 93347 + 2297*524288 = 1204382883, B = 693724540690, arrivals 130/328. -/
theorem cell18_arrivals :
    iter 130 693724540690 = 1 ∧ iter 328 6243520866209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693724540690 ↔ P 6243520866209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 327, value 2. -/
theorem cell18_meet : iter 327 693724540690 = iter 327 6243520866209 := by
  decide +kernel
/-- Cell 28 at j = 2297: u = 409824419 + 2297*452984832 = 1040915983523, B = 599567606509330, arrivals 192/157. -/
theorem cell28_arrivals :
    iter 192 599567606509330 = 1 ∧ iter 157 5396108458583969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599567606509330 ↔ P 5396108458583969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 599567606509330 ≠ iter k 5396108458583969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2297: [4, 8, 9, 10, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 42349330 ≠ iter k 381143969 ∧
    iter k 677654290 ≠ iter k 6098888609 ∧
    iter k 1355214610 ≠ iter k 12196931489 ∧
    iter k 2709745426 ≠ iter k 24387708833 ∧
    iter k 10842828562 ≠ iter k 97585457057 ∧
    iter k 43361005330 ≠ iter k 390249047969 ∧
    iter k 173433712402 ≠ iter k 1560903411617 ∧
    iter k 599567606509330 ≠ iter k 5396108458583969 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2297
