set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1717.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1717, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1717 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1717.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1717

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










/-- Cell 0 at j = 1717: u = 0 + 1717*2 = 3434, B = 1978066, arrivals 67/140. -/
theorem cell0_arrivals :
    iter 67 1978066 = 1 ∧ iter 140 17802593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1978066 ↔ P 17802593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1978066 ≠ iter k 17802593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1717: u = 1 + 1717*4 = 6869, B = 3956626, arrivals 68/141. -/
theorem cell1_arrivals :
    iter 68 3956626 = 1 ∧ iter 141 35609633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3956626 ↔ P 35609633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3956626 ≠ iter k 35609633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1717: u = 7 + 1717*8 = 13743, B = 7916050, arrivals 188/115. -/
theorem cell2_arrivals :
    iter 188 7916050 = 1 ∧ iter 115 71244449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7916050 ↔ P 71244449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7916050 ≠ iter k 71244449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1717: u = 11 + 1717*16 = 27483, B = 15830290, arrivals 70/124. -/
theorem cell3_arrivals :
    iter 70 15830290 = 1 ∧ iter 124 142472609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15830290 ↔ P 142472609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 15830290 = iter 123 142472609 := by
  decide +kernel
/-- Cell 4 at j = 1717: u = 19 + 1717*32 = 54963, B = 31658770, arrivals 117/117. -/
theorem cell4_arrivals :
    iter 117 31658770 = 1 ∧ iter 117 284928929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31658770 ↔ P 284928929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 152651. -/
theorem cell4_meet : iter 60 31658770 = iter 60 284928929 := by
  decide +kernel
/-- Cell 5 at j = 1717: u = 3 + 1717*64 = 109891, B = 63297298, arrivals 172/145. -/
theorem cell5_arrivals :
    iter 172 63297298 = 1 ∧ iter 145 569675681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63297298 ↔ P 569675681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 63297298 ≠ iter k 569675681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1717: u = 99 + 1717*128 = 219875, B = 126648082, arrivals 135/119. -/
theorem cell6_arrivals :
    iter 135 126648082 = 1 ∧ iter 119 1139832737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126648082 ↔ P 1139832737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 126648082 = iter 134 1139832737 := by
  decide +kernel
/-- Cell 7 at j = 1717: u = 35 + 1717*256 = 439587, B = 253202194, arrivals 166/74. -/
theorem cell7_arrivals :
    iter 166 253202194 = 1 ∧ iter 74 2278819745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253202194 ↔ P 2278819745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 165, value 2. -/
theorem cell7_meet : iter 165 253202194 = iter 165 2278819745 := by
  decide +kernel
/-- Cell 8 at j = 1717: u = 419 + 1717*512 = 879523, B = 506605330, arrivals 137/129. -/
theorem cell8_arrivals :
    iter 137 506605330 = 1 ∧ iter 129 4559447969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506605330 ↔ P 4559447969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 136, value 2. -/
theorem cell8_meet : iter 136 506605330 = iter 136 4559447969 := by
  decide +kernel
/-- Cell 9 at j = 1717: u = 675 + 1717*1024 = 1758883, B = 1013116690, arrivals 149/149. -/
theorem cell9_arrivals :
    iter 149 1013116690 = 1 ∧ iter 149 9118050209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013116690 ↔ P 9118050209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 32091842. -/
theorem cell9_meet : iter 24 1013116690 = iter 24 9118050209 := by
  decide +kernel
/-- Cell 10 at j = 1717: u = 163 + 1717*2048 = 3516579, B = 2025549586, arrivals 93/169. -/
theorem cell10_arrivals :
    iter 93 2025549586 = 1 ∧ iter 169 18229946273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2025549586 ↔ P 18229946273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 2025549586 = iter 168 18229946273 := by
  decide +kernel
/-- Cell 11 at j = 1717: u = 1187 + 1717*4096 = 7034019, B = 4051595026, arrivals 197/124. -/
theorem cell11_arrivals :
    iter 197 4051595026 = 1 ∧ iter 124 36464355233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4051595026 ↔ P 36464355233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4051595026 ≠ iter k 36464355233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1717: u = 7331 + 1717*8192 = 14072995, B = 8106045202, arrivals 141/217. -/
theorem cell12_arrivals :
    iter 141 8106045202 = 1 ∧ iter 217 72954406817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8106045202 ↔ P 72954406817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 216, value 2. -/
theorem cell12_meet : iter 216 8106045202 = iter 216 72954406817 := by
  decide +kernel
/-- Cell 13 at j = 1717: u = 3235 + 1717*16384 = 28134563, B = 16205508370, arrivals 126/172. -/
theorem cell13_arrivals :
    iter 126 16205508370 = 1 ∧ iter 172 145849575329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16205508370 ↔ P 145849575329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 16205508370 = iter 171 145849575329 := by
  decide +kernel
/-- Cell 14 at j = 1717: u = 11427 + 1717*32768 = 56274083, B = 32413871890, arrivals 111/211. -/
theorem cell14_arrivals :
    iter 111 32413871890 = 1 ∧ iter 211 291724847009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32413871890 ↔ P 291724847009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 210, value 2. -/
theorem cell14_meet : iter 210 32413871890 = iter 210 291724847009 := by
  decide +kernel
/-- Cell 16 at j = 1717: u = 27811 + 1717*131072 = 225078435, B = 129645178642, arrivals 145/202. -/
theorem cell16_arrivals :
    iter 145 129645178642 = 1 ∧ iter 202 1166806607777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129645178642 ↔ P 1166806607777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 129645178642 ≠ iter k 1166806607777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1717: u = 224419 + 1717*262144 = 450325667, B = 259387584274, arrivals 146/287. -/
theorem cell17_arrivals :
    iter 146 259387584274 = 1 ∧ iter 287 2334488258465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259387584274 ↔ P 2334488258465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 259387584274 ≠ iter k 2334488258465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1717: u = 93347 + 1717*524288 = 900295843, B = 518570405650, arrivals 115/223. -/
theorem cell18_arrivals :
    iter 115 518570405650 = 1 ∧ iter 223 4667133650849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518570405650 ↔ P 4667133650849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 518570405650 = iter 222 4667133650849 := by
  decide +kernel
/-- Cell 28 at j = 1717: u = 409824419 + 1717*452984832 = 778184780963, B = 448234433834770, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 448234433834770 = 1 ∧ iter 209 4034109904512929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448234433834770 ↔ P 4034109904512929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 35097441680. -/
theorem cell28_meet : iter 39 448234433834770 = iter 39 4034109904512929 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1717: [0, 1, 2, 5, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1978066 ≠ iter k 17802593 ∧
    iter k 3956626 ≠ iter k 35609633 ∧
    iter k 7916050 ≠ iter k 71244449 ∧
    iter k 63297298 ≠ iter k 569675681 ∧
    iter k 4051595026 ≠ iter k 36464355233 ∧
    iter k 129645178642 ≠ iter k 1166806607777 ∧
    iter k 259387584274 ≠ iter k 2334488258465 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1717
