set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1169.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1169, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1169 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1169.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1169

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










/-- Cell 0 at j = 1169: u = 0 + 1169*2 = 2338, B = 1346770, arrivals 92/149. -/
theorem cell0_arrivals :
    iter 92 1346770 = 1 ∧ iter 149 12120929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1346770 ↔ P 12120929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1346770 ≠ iter k 12120929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1169: u = 1 + 1169*4 = 4677, B = 2694034, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 2694034 = 1 ∧ iter 123 24246305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2694034 ↔ P 24246305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 12818. -/
theorem cell1_meet : iter 41 2694034 = iter 41 24246305 := by
  decide +kernel
/-- Cell 2 at j = 1169: u = 7 + 1169*8 = 9359, B = 5390866, arrivals 67/86. -/
theorem cell2_arrivals :
    iter 67 5390866 = 1 ∧ iter 86 48517793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5390866 ↔ P 48517793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5390866 ≠ iter k 48517793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1169: u = 11 + 1169*16 = 18715, B = 10779922, arrivals 152/87. -/
theorem cell3_arrivals :
    iter 152 10779922 = 1 ∧ iter 87 97019297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10779922 ↔ P 97019297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10779922 ≠ iter k 97019297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1169: u = 19 + 1169*32 = 37427, B = 21558034, arrivals 88/64. -/
theorem cell4_arrivals :
    iter 88 21558034 = 1 ∧ iter 64 194022305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21558034 ↔ P 194022305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 87, value 2. -/
theorem cell4_meet : iter 87 21558034 = iter 87 194022305 := by
  decide +kernel
/-- Cell 5 at j = 1169: u = 3 + 1169*64 = 74819, B = 43095826, arrivals 219/100. -/
theorem cell5_arrivals :
    iter 219 43095826 = 1 ∧ iter 100 387862433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43095826 ↔ P 387862433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 43095826 ≠ iter k 387862433 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1169: u = 99 + 1169*128 = 149731, B = 86245138, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 86245138 = 1 ∧ iter 155 776206241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86245138 ↔ P 776206241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 7285151. -/
theorem cell6_meet : iter 21 86245138 = iter 21 776206241 := by
  decide +kernel
/-- Cell 7 at j = 1169: u = 35 + 1169*256 = 299299, B = 172396306, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 172396306 = 1 ∧ iter 194 1551566753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172396306 ↔ P 1551566753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 25888646. -/
theorem cell7_meet : iter 17 172396306 = iter 17 1551566753 := by
  decide +kernel
/-- Cell 8 at j = 1169: u = 419 + 1169*512 = 598947, B = 344993554, arrivals 176/92. -/
theorem cell8_arrivals :
    iter 176 344993554 = 1 ∧ iter 92 3104941985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344993554 ↔ P 3104941985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 344993554 = iter 175 3104941985 := by
  decide +kernel
/-- Cell 9 at j = 1169: u = 675 + 1169*1024 = 1197731, B = 689893138, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 689893138 = 1 ∧ iter 158 6209038241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689893138 ↔ P 6209038241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 546950. -/
theorem cell9_meet : iter 42 689893138 = iter 42 6209038241 := by
  decide +kernel
/-- Cell 10 at j = 1169: u = 163 + 1169*2048 = 2394275, B = 1379102482, arrivals 102/197. -/
theorem cell10_arrivals :
    iter 102 1379102482 = 1 ∧ iter 197 12411922337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1379102482 ↔ P 12411922337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1379102482 ≠ iter k 12411922337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1169: u = 1187 + 1169*4096 = 4789411, B = 2758700818, arrivals 155/103. -/
theorem cell11_arrivals :
    iter 155 2758700818 = 1 ∧ iter 103 24828307361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2758700818 ↔ P 24828307361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 2758700818 = iter 154 24828307361 := by
  decide +kernel
/-- Cell 12 at j = 1169: u = 7331 + 1169*8192 = 9583779, B = 5520256786, arrivals 134/199. -/
theorem cell12_arrivals :
    iter 134 5520256786 = 1 ∧ iter 199 49682311073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5520256786 ↔ P 49682311073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5520256786 ≠ iter k 49682311073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1169: u = 3235 + 1169*16384 = 19156131, B = 11033931538, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 11033931538 = 1 ∧ iter 135 99305383841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11033931538 ↔ P 99305383841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 112, value 10010. -/
theorem cell13_meet : iter 112 11033931538 = iter 112 99305383841 := by
  decide +kernel
/-- Cell 14 at j = 1169: u = 11427 + 1169*32768 = 38317219, B = 22070718226, arrivals 182/220. -/
theorem cell14_arrivals :
    iter 182 22070718226 = 1 ∧ iter 220 198636464033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22070718226 ↔ P 198636464033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 22070718226 = iter 219 198636464033 := by
  decide +kernel
/-- Cell 16 at j = 1169: u = 27811 + 1169*131072 = 153250979, B = 88272563986, arrivals 203/192. -/
theorem cell16_arrivals :
    iter 203 88272563986 = 1 ∧ iter 192 794453075873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88272563986 ↔ P 794453075873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 88272563986 ≠ iter k 794453075873 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1169: u = 224419 + 1169*262144 = 306670755, B = 176642354962, arrivals 204/231. -/
theorem cell17_arrivals :
    iter 204 176642354962 = 1 ∧ iter 231 1589781194657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176642354962 ↔ P 1589781194657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 176642354962 ≠ iter k 1589781194657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1169: u = 93347 + 1169*524288 = 612986019, B = 353079947026, arrivals 162/186. -/
theorem cell18_arrivals :
    iter 162 353079947026 = 1 ∧ iter 186 3177719523233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353079947026 ↔ P 3177719523233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 353079947026 = iter 185 3177719523233 := by
  decide +kernel
/-- Cell 28 at j = 1169: u = 409824419 + 1169*452984832 = 529949093027, B = 305250677583634, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 305250677583634 = 1 ∧ iter 183 2747256098252705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305250677583634 ↔ P 2747256098252705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 87, value 2664740. -/
theorem cell28_meet : iter 87 305250677583634 = iter 87 2747256098252705 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1169: [0, 2, 3, 5, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1346770 ≠ iter k 12120929 ∧
    iter k 5390866 ≠ iter k 48517793 ∧
    iter k 10779922 ≠ iter k 97019297 ∧
    iter k 43095826 ≠ iter k 387862433 ∧
    iter k 1379102482 ≠ iter k 12411922337 ∧
    iter k 5520256786 ≠ iter k 49682311073 ∧
    iter k 88272563986 ≠ iter k 794453075873 ∧
    iter k 176642354962 ≠ iter k 1589781194657 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1169
