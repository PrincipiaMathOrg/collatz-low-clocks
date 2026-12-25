set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 519.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 519, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 519 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 519.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ519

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










/-- Cell 0 at j = 519: u = 0 + 519*2 = 1038, B = 597970, arrivals 86/86. -/
theorem cell0_arrivals :
    iter 86 597970 = 1 ∧ iter 86 5381729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597970 ↔ P 5381729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 5690. -/
theorem cell0_meet : iter 40 597970 = iter 40 5381729 := by
  decide +kernel
/-- Cell 1 at j = 519: u = 1 + 519*4 = 2077, B = 1196434, arrivals 125/152. -/
theorem cell1_arrivals :
    iter 125 1196434 = 1 ∧ iter 152 10767905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196434 ↔ P 10767905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1196434 ≠ iter k 10767905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 519: u = 7 + 519*8 = 4159, B = 2395666, arrivals 88/126. -/
theorem cell2_arrivals :
    iter 88 2395666 = 1 ∧ iter 126 21560993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2395666 ↔ P 21560993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 2395666 = iter 125 21560993 := by
  decide +kernel
/-- Cell 3 at j = 519: u = 11 + 519*16 = 8315, B = 4789522, arrivals 127/192. -/
theorem cell3_arrivals :
    iter 127 4789522 = 1 ∧ iter 192 43105697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4789522 ↔ P 43105697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4789522 ≠ iter k 43105697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 519: u = 19 + 519*32 = 16627, B = 9577234, arrivals 155/128. -/
theorem cell4_arrivals :
    iter 155 9577234 = 1 ∧ iter 128 86195105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9577234 ↔ P 86195105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9577234 ≠ iter k 86195105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 519: u = 3 + 519*64 = 33219, B = 19134226, arrivals 151/156. -/
theorem cell5_arrivals :
    iter 151 19134226 = 1 ∧ iter 156 172208033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19134226 ↔ P 172208033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19134226 ≠ iter k 172208033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 519: u = 99 + 519*128 = 66531, B = 38321938, arrivals 130/130. -/
theorem cell6_arrivals :
    iter 130 38321938 = 1 ∧ iter 130 344897441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38321938 ↔ P 344897441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 3641699. -/
theorem cell6_meet : iter 24 38321938 = iter 24 344897441 := by
  decide +kernel
/-- Cell 7 at j = 519: u = 35 + 519*256 = 132899, B = 76549906, arrivals 234/158. -/
theorem cell7_arrivals :
    iter 234 76549906 = 1 ∧ iter 158 688949153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76549906 ↔ P 688949153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 233, value 2. -/
theorem cell7_meet : iter 233 76549906 = iter 233 688949153 := by
  decide +kernel
/-- Cell 8 at j = 519: u = 419 + 519*512 = 266147, B = 153300754, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 153300754 = 1 ∧ iter 94 1379706785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153300754 ↔ P 1379706785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 324101. -/
theorem cell8_meet : iter 39 153300754 = iter 39 1379706785 := by
  decide +kernel
/-- Cell 9 at j = 519: u = 675 + 519*1024 = 532131, B = 306507538, arrivals 160/160. -/
theorem cell9_arrivals :
    iter 160 306507538 = 1 ∧ iter 160 2758567841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306507538 ↔ P 2758567841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 972002. -/
theorem cell9_meet : iter 40 306507538 = iter 40 2758567841 := by
  decide +kernel
/-- Cell 10 at j = 519: u = 163 + 519*2048 = 1063075, B = 612331282, arrivals 58/104. -/
theorem cell10_arrivals :
    iter 58 612331282 = 1 ∧ iter 104 5510981537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612331282 ↔ P 5510981537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 103, value 2. -/
theorem cell10_meet : iter 103 612331282 = iter 103 5510981537 := by
  decide +kernel
/-- Cell 11 at j = 519: u = 1187 + 519*4096 = 2127011, B = 1225158418, arrivals 105/108. -/
theorem cell11_arrivals :
    iter 105 1225158418 = 1 ∧ iter 108 11026425761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225158418 ↔ P 11026425761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1225158418 ≠ iter k 11026425761 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 519: u = 7331 + 519*8192 = 4258979, B = 2453171986, arrivals 98/201. -/
theorem cell12_arrivals :
    iter 98 2453171986 = 1 ∧ iter 201 22078547873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2453171986 ↔ P 22078547873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2453171986 ≠ iter k 22078547873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 519: u = 3235 + 519*16384 = 8506531, B = 4899761938, arrivals 164/145. -/
theorem cell13_arrivals :
    iter 164 4899761938 = 1 ∧ iter 145 44097857441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4899761938 ↔ P 44097857441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4899761938 ≠ iter k 44097857441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 519: u = 11427 + 519*32768 = 17018019, B = 9802379026, arrivals 176/111. -/
theorem cell14_arrivals :
    iter 176 9802379026 = 1 ∧ iter 111 88221411233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9802379026 ↔ P 88221411233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9802379026 ≠ iter k 88221411233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 519: u = 27811 + 519*131072 = 68054179, B = 39199207186, arrivals 140/167. -/
theorem cell16_arrivals :
    iter 140 39199207186 = 1 ∧ iter 167 352792864673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39199207186 ↔ P 352792864673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 39199207186 ≠ iter k 352792864673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 519: u = 224419 + 519*262144 = 136277155, B = 78495641362, arrivals 168/168. -/
theorem cell17_arrivals :
    iter 168 78495641362 = 1 ∧ iter 168 706460772257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78495641362 ↔ P 706460772257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 86, value 4112. -/
theorem cell17_meet : iter 86 78495641362 = iter 86 706460772257 := by
  decide +kernel
/-- Cell 18 at j = 519: u = 93347 + 519*524288 = 272198819, B = 156786519826, arrivals 188/150. -/
theorem cell18_arrivals :
    iter 188 156786519826 = 1 ∧ iter 150 1411078678433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156786519826 ↔ P 1411078678433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 187, value 2. -/
theorem cell18_meet : iter 187 156786519826 = iter 187 1411078678433 := by
  decide +kernel
/-- Cell 28 at j = 519: u = 409824419 + 519*452984832 = 235508952227, B = 135653156482834, arrivals 169/185. -/
theorem cell28_arrivals :
    iter 169 135653156482834 = 1 ∧ iter 185 1220878408345505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135653156482834 ↔ P 1220878408345505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 184, value 2. -/
theorem cell28_meet : iter 184 135653156482834 = iter 184 1220878408345505 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 519: [1, 3, 4, 5, 11, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1196434 ≠ iter k 10767905 ∧
    iter k 4789522 ≠ iter k 43105697 ∧
    iter k 9577234 ≠ iter k 86195105 ∧
    iter k 19134226 ≠ iter k 172208033 ∧
    iter k 1225158418 ≠ iter k 11026425761 ∧
    iter k 2453171986 ≠ iter k 22078547873 ∧
    iter k 4899761938 ≠ iter k 44097857441 ∧
    iter k 9802379026 ≠ iter k 88221411233 ∧
    iter k 39199207186 ≠ iter k 352792864673 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ519
