set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1178.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1178, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1178 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1178.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1178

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










/-- Cell 0 at j = 1178: u = 0 + 1178*2 = 2356, B = 1357138, arrivals 130/149. -/
theorem cell0_arrivals :
    iter 130 1357138 = 1 ∧ iter 149 12214241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1357138 ↔ P 12214241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1357138 ≠ iter k 12214241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1178: u = 1 + 1178*4 = 4713, B = 2714770, arrivals 93/150. -/
theorem cell1_arrivals :
    iter 93 2714770 = 1 ∧ iter 150 24432929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2714770 ↔ P 24432929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2714770 ≠ iter k 24432929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1178: u = 7 + 1178*8 = 9431, B = 5432338, arrivals 105/151. -/
theorem cell2_arrivals :
    iter 105 5432338 = 1 ∧ iter 151 48891041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5432338 ↔ P 48891041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 5432338 = iter 150 48891041 := by
  decide +kernel
/-- Cell 3 at j = 1178: u = 11 + 1178*16 = 18859, B = 10862866, arrivals 125/79. -/
theorem cell3_arrivals :
    iter 125 10862866 = 1 ∧ iter 79 97765793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10862866 ↔ P 97765793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 10862866 = iter 124 97765793 := by
  decide +kernel
/-- Cell 4 at j = 1178: u = 19 + 1178*32 = 37715, B = 21723922, arrivals 80/115. -/
theorem cell4_arrivals :
    iter 80 21723922 = 1 ∧ iter 115 195515297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21723922 ↔ P 195515297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21723922 ≠ iter k 195515297 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1178: u = 3 + 1178*64 = 75395, B = 43427602, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 43427602 = 1 ∧ iter 135 390848417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43427602 ↔ P 390848417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 94, value 42500. -/
theorem cell5_meet : iter 94 43427602 = iter 94 390848417 := by
  decide +kernel
/-- Cell 6 at j = 1178: u = 99 + 1178*128 = 150883, B = 86908690, arrivals 98/117. -/
theorem cell6_arrivals :
    iter 98 86908690 = 1 ∧ iter 117 782178209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86908690 ↔ P 782178209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 86908690 ≠ iter k 782178209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1178: u = 35 + 1178*256 = 301603, B = 173723410, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 173723410 = 1 ∧ iter 99 1563510689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173723410 ↔ P 1563510689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 326468. -/
theorem cell7_meet : iter 36 173723410 = iter 36 1563510689 := by
  decide +kernel
/-- Cell 8 at j = 1178: u = 419 + 1178*512 = 603555, B = 347647762, arrivals 203/214. -/
theorem cell8_arrivals :
    iter 203 347647762 = 1 ∧ iter 214 3128829857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347647762 ↔ P 3128829857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 347647762 ≠ iter k 3128829857 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1178: u = 675 + 1178*1024 = 1206947, B = 695201554, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 695201554 = 1 ∧ iter 158 6256813985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695201554 ↔ P 6256813985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 92, value 47. -/
theorem cell9_meet : iter 92 695201554 = iter 92 6256813985 := by
  decide +kernel
/-- Cell 10 at j = 1178: u = 163 + 1178*2048 = 2412707, B = 1389719314, arrivals 140/216. -/
theorem cell10_arrivals :
    iter 140 1389719314 = 1 ∧ iter 216 12507473825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1389719314 ↔ P 12507473825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 1389719314 = iter 215 12507473825 := by
  decide +kernel
/-- Cell 11 at j = 1178: u = 1187 + 1178*4096 = 4826275, B = 2779934482, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 2779934482 = 1 ∧ iter 141 25019410337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2779934482 ↔ P 25019410337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 68, value 1413713. -/
theorem cell11_meet : iter 68 2779934482 = iter 68 25019410337 := by
  decide +kernel
/-- Cell 12 at j = 1178: u = 7331 + 1178*8192 = 9657507, B = 5562724114, arrivals 123/142. -/
theorem cell12_arrivals :
    iter 123 5562724114 = 1 ∧ iter 142 50064517025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5562724114 ↔ P 50064517025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5562724114 ≠ iter k 50064517025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1178: u = 3235 + 1178*16384 = 19303587, B = 11118866194, arrivals 219/219. -/
theorem cell13_arrivals :
    iter 219 11118866194 = 1 ∧ iter 219 100069795745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11118866194 ↔ P 100069795745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 2264312. -/
theorem cell13_meet : iter 82 11118866194 = iter 82 100069795745 := by
  decide +kernel
/-- Cell 14 at j = 1178: u = 11427 + 1178*32768 = 38612131, B = 22240587538, arrivals 98/163. -/
theorem cell14_arrivals :
    iter 98 22240587538 = 1 ∧ iter 163 200165287841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22240587538 ↔ P 200165287841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22240587538 ≠ iter k 200165287841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1178: u = 27811 + 1178*131072 = 154430627, B = 88952041234, arrivals 146/127. -/
theorem cell16_arrivals :
    iter 146 88952041234 = 1 ∧ iter 127 800568371105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88952041234 ↔ P 800568371105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 88952041234 ≠ iter k 800568371105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1178: u = 224419 + 1178*262144 = 309030051, B = 178001309458, arrivals 109/185. -/
theorem cell17_arrivals :
    iter 109 178001309458 = 1 ∧ iter 185 1602011785121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178001309458 ↔ P 1602011785121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 178001309458 = iter 184 1602011785121 := by
  decide +kernel
/-- Cell 18 at j = 1178: u = 93347 + 1178*524288 = 617704611, B = 355797856018, arrivals 167/148. -/
theorem cell18_arrivals :
    iter 167 355797856018 = 1 ∧ iter 148 3202180704161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355797856018 ↔ P 3202180704161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 355797856018 ≠ iter k 3202180704161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1178: u = 409824419 + 1178*452984832 = 534025956515, B = 307598950952722, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 307598950952722 = 1 ∧ iter 210 2768390558574497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307598950952722 ↔ P 2768390558574497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 13035541268. -/
theorem cell28_meet : iter 70 307598950952722 = iter 70 2768390558574497 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1178: [0, 1, 4, 6, 8, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1357138 ≠ iter k 12214241 ∧
    iter k 2714770 ≠ iter k 24432929 ∧
    iter k 21723922 ≠ iter k 195515297 ∧
    iter k 86908690 ≠ iter k 782178209 ∧
    iter k 347647762 ≠ iter k 3128829857 ∧
    iter k 5562724114 ≠ iter k 50064517025 ∧
    iter k 22240587538 ≠ iter k 200165287841 ∧
    iter k 88952041234 ≠ iter k 800568371105 ∧
    iter k 355797856018 ≠ iter k 3202180704161 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1178
