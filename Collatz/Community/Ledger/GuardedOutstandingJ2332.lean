set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2332.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2332, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2332 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2332.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2332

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










/-- Cell 0 at j = 2332: u = 0 + 2332*2 = 4664, B = 2686546, arrivals 47/142. -/
theorem cell0_arrivals :
    iter 47 2686546 = 1 ∧ iter 142 24178913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2686546 ↔ P 24178913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2686546 ≠ iter k 24178913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2332: u = 1 + 2332*4 = 9329, B = 5373586, arrivals 94/105. -/
theorem cell1_arrivals :
    iter 94 5373586 = 1 ∧ iter 105 48362273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5373586 ↔ P 48362273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5373586 ≠ iter k 48362273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2332: u = 7 + 2332*8 = 18663, B = 10749970, arrivals 95/95. -/
theorem cell2_arrivals :
    iter 95 10749970 = 1 ∧ iter 95 96749729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10749970 ↔ P 96749729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 204545. -/
theorem cell2_meet : iter 39 10749970 = iter 39 96749729 := by
  decide +kernel
/-- Cell 3 at j = 2332: u = 11 + 2332*16 = 37323, B = 21498130, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 21498130 = 1 ∧ iter 145 193483169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21498130 ↔ P 193483169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 776558. -/
theorem cell3_meet : iter 46 21498130 = iter 46 193483169 := by
  decide +kernel
/-- Cell 4 at j = 2332: u = 19 + 2332*32 = 74643, B = 42994450, arrivals 73/73. -/
theorem cell4_arrivals :
    iter 73 42994450 = 1 ∧ iter 73 386950049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42994450 ↔ P 386950049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 72800. -/
theorem cell4_meet : iter 52 42994450 = iter 52 386950049 := by
  decide +kernel
/-- Cell 5 at j = 2332: u = 3 + 2332*64 = 149251, B = 85968658, arrivals 136/71. -/
theorem cell5_arrivals :
    iter 136 85968658 = 1 ∧ iter 71 773717921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85968658 ↔ P 773717921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85968658 ≠ iter k 773717921 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2332: u = 99 + 2332*128 = 298595, B = 171990802, arrivals 99/175. -/
theorem cell6_arrivals :
    iter 99 171990802 = 1 ∧ iter 175 1547917217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171990802 ↔ P 1547917217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 171990802 = iter 174 1547917217 := by
  decide +kernel
/-- Cell 7 at j = 2332: u = 35 + 2332*256 = 597027, B = 343887634, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 343887634 = 1 ∧ iter 122 3094988705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343887634 ↔ P 3094988705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34427594. -/
theorem cell7_meet : iter 16 343887634 = iter 16 3094988705 := by
  decide +kernel
/-- Cell 8 at j = 2332: u = 419 + 2332*512 = 1194403, B = 687976210, arrivals 177/101. -/
theorem cell8_arrivals :
    iter 177 687976210 = 1 ∧ iter 101 6191785889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687976210 ↔ P 6191785889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 687976210 = iter 176 6191785889 := by
  decide +kernel
/-- Cell 9 at j = 2332: u = 675 + 2332*1024 = 2388643, B = 1375858450, arrivals 75/151. -/
theorem cell9_arrivals :
    iter 75 1375858450 = 1 ∧ iter 151 12382726049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1375858450 ↔ P 12382726049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1375858450 = iter 150 12382726049 := by
  decide +kernel
/-- Cell 10 at j = 2332: u = 163 + 2332*2048 = 4776099, B = 2751033106, arrivals 152/179. -/
theorem cell10_arrivals :
    iter 152 2751033106 = 1 ∧ iter 179 24759297953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2751033106 ↔ P 24759297953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2751033106 ≠ iter k 24759297953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2332: u = 1187 + 2332*4096 = 9553059, B = 5502562066, arrivals 134/191. -/
theorem cell11_arrivals :
    iter 134 5502562066 = 1 ∧ iter 191 49523058593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5502562066 ↔ P 49523058593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5502562066 ≠ iter k 49523058593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2332: u = 7331 + 2332*8192 = 19111075, B = 11007979282, arrivals 105/219. -/
theorem cell12_arrivals :
    iter 105 11007979282 = 1 ∧ iter 219 99071813537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11007979282 ↔ P 99071813537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 11007979282 = iter 218 99071813537 := by
  decide +kernel
/-- Cell 13 at j = 2332: u = 3235 + 2332*16384 = 38210723, B = 22009376530, arrivals 163/193. -/
theorem cell13_arrivals :
    iter 163 22009376530 = 1 ∧ iter 193 198084388769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22009376530 ↔ P 198084388769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 22009376530 = iter 192 198084388769 := by
  decide +kernel
/-- Cell 14 at j = 2332: u = 11427 + 2332*32768 = 76426403, B = 44021608210, arrivals 118/313. -/
theorem cell14_arrivals :
    iter 118 44021608210 = 1 ∧ iter 313 396194473889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44021608210 ↔ P 396194473889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44021608210 ≠ iter k 396194473889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2332: u = 27811 + 2332*131072 = 305687715, B = 176076123922, arrivals 185/112. -/
theorem cell16_arrivals :
    iter 185 176076123922 = 1 ∧ iter 112 1584685115297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176076123922 ↔ P 1584685115297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 176076123922 ≠ iter k 1584685115297 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2332: u = 224419 + 2332*262144 = 611544227, B = 352249474834, arrivals 232/232. -/
theorem cell17_arrivals :
    iter 232 352249474834 = 1 ∧ iter 232 3170245273505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352249474834 ↔ P 3170245273505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 90, value 10379. -/
theorem cell17_meet : iter 90 352249474834 = iter 90 3170245273505 := by
  decide +kernel
/-- Cell 18 at j = 2332: u = 93347 + 2332*524288 = 1222732963, B = 704294186770, arrivals 168/263. -/
theorem cell18_arrivals :
    iter 168 704294186770 = 1 ∧ iter 263 6338647680929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704294186770 ↔ P 6338647680929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 704294186770 ≠ iter k 6338647680929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2332: u = 409824419 + 2332*452984832 = 1056770452643, B = 608699780722450, arrivals 295/257. -/
theorem cell28_arrivals :
    iter 295 608699780722450 = 1 ∧ iter 257 5478298026502049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608699780722450 ↔ P 5478298026502049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 294, value 2. -/
theorem cell28_meet : iter 294 608699780722450 = iter 294 5478298026502049 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2332: [0, 1, 5, 10, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2686546 ≠ iter k 24178913 ∧
    iter k 5373586 ≠ iter k 48362273 ∧
    iter k 85968658 ≠ iter k 773717921 ∧
    iter k 2751033106 ≠ iter k 24759297953 ∧
    iter k 5502562066 ≠ iter k 49523058593 ∧
    iter k 44021608210 ≠ iter k 396194473889 ∧
    iter k 176076123922 ≠ iter k 1584685115297 ∧
    iter k 704294186770 ≠ iter k 6338647680929 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2332
