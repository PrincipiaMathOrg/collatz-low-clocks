set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2219.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2219, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2219 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2219.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2219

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










/-- Cell 0 at j = 2219: u = 0 + 2219*2 = 4438, B = 2556370, arrivals 142/137. -/
theorem cell0_arrivals :
    iter 142 2556370 = 1 ∧ iter 137 23007329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2556370 ↔ P 23007329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2556370 ≠ iter k 23007329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2219: u = 1 + 2219*4 = 8877, B = 5113234, arrivals 143/86. -/
theorem cell1_arrivals :
    iter 143 5113234 = 1 ∧ iter 86 46019105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5113234 ↔ P 46019105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5113234 ≠ iter k 46019105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2219: u = 7 + 2219*8 = 17759, B = 10229266, arrivals 163/163. -/
theorem cell2_arrivals :
    iter 163 10229266 = 1 ∧ iter 163 92063393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10229266 ↔ P 92063393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 41, value 145982. -/
theorem cell2_meet : iter 41 10229266 = iter 41 92063393 := by
  decide +kernel
/-- Cell 3 at j = 2219: u = 11 + 2219*16 = 35515, B = 20456722, arrivals 145/88. -/
theorem cell3_arrivals :
    iter 145 20456722 = 1 ∧ iter 88 184110497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20456722 ↔ P 184110497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20456722 ≠ iter k 184110497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2219: u = 19 + 2219*32 = 71027, B = 40911634, arrivals 89/165. -/
theorem cell4_arrivals :
    iter 89 40911634 = 1 ∧ iter 165 368204705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40911634 ↔ P 368204705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 40911634 = iter 164 368204705 := by
  decide +kernel
/-- Cell 5 at j = 2219: u = 3 + 2219*64 = 142019, B = 81803026, arrivals 158/166. -/
theorem cell5_arrivals :
    iter 158 81803026 = 1 ∧ iter 166 736227233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81803026 ↔ P 736227233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 81803026 = iter 165 736227233 := by
  decide +kernel
/-- Cell 6 at j = 2219: u = 99 + 2219*128 = 284131, B = 163659538, arrivals 94/186. -/
theorem cell6_arrivals :
    iter 94 163659538 = 1 ∧ iter 186 1472935841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163659538 ↔ P 1472935841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 185, value 2. -/
theorem cell6_meet : iter 185 163659538 = iter 185 1472935841 := by
  decide +kernel
/-- Cell 7 at j = 2219: u = 35 + 2219*256 = 568099, B = 327225106, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 327225106 = 1 ∧ iter 168 2945025953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327225106 ↔ P 2945025953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 165844766. -/
theorem cell7_meet : iter 20 327225106 = iter 20 2945025953 := by
  decide +kernel
/-- Cell 8 at j = 2219: u = 419 + 2219*512 = 1136547, B = 654651154, arrivals 188/188. -/
theorem cell8_arrivals :
    iter 188 654651154 = 1 ∧ iter 188 5891860385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654651154 ↔ P 5891860385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 81, value 29627. -/
theorem cell8_meet : iter 81 654651154 = iter 81 5891860385 := by
  decide +kernel
/-- Cell 9 at j = 2219: u = 675 + 2219*1024 = 2272931, B = 1309208338, arrivals 170/97. -/
theorem cell9_arrivals :
    iter 170 1309208338 = 1 ∧ iter 97 11782875041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1309208338 ↔ P 11782875041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1309208338 ≠ iter k 11782875041 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2219: u = 163 + 2219*2048 = 4544675, B = 2617732882, arrivals 171/190. -/
theorem cell10_arrivals :
    iter 171 2617732882 = 1 ∧ iter 190 23559595937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2617732882 ↔ P 23559595937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2617732882 ≠ iter k 23559595937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2219: u = 1187 + 2219*4096 = 9090211, B = 5235961618, arrivals 199/172. -/
theorem cell11_arrivals :
    iter 199 5235961618 = 1 ∧ iter 172 47123654561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5235961618 ↔ P 47123654561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5235961618 ≠ iter k 47123654561 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2219: u = 7331 + 2219*8192 = 18185379, B = 10474778386, arrivals 97/192. -/
theorem cell12_arrivals :
    iter 97 10474778386 = 1 ∧ iter 192 94273005473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10474778386 ↔ P 94273005473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10474778386 ≠ iter k 94273005473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2219: u = 3235 + 2219*16384 = 36359331, B = 20942974738, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 20942974738 = 1 ∧ iter 155 188486772641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20942974738 ↔ P 188486772641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 99621920. -/
theorem cell13_meet : iter 41 20942974738 = iter 41 188486772641 := by
  decide +kernel
/-- Cell 14 at j = 2219: u = 11427 + 2219*32768 = 72723619, B = 41888804626, arrivals 175/186. -/
theorem cell14_arrivals :
    iter 175 41888804626 = 1 ∧ iter 186 376999241633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41888804626 ↔ P 376999241633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41888804626 ≠ iter k 376999241633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2219: u = 27811 + 2219*131072 = 290876579, B = 167544909586, arrivals 177/185. -/
theorem cell16_arrivals :
    iter 177 167544909586 = 1 ∧ iter 185 1507904186273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167544909586 ↔ P 1507904186273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 184, value 2. -/
theorem cell16_meet : iter 184 167544909586 = iter 184 1507904186273 := by
  decide +kernel
/-- Cell 17 at j = 2219: u = 224419 + 2219*262144 = 581921955, B = 335187046162, arrivals 243/243. -/
theorem cell17_arrivals :
    iter 243 335187046162 = 1 ∧ iter 243 3016683415457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335187046162 ↔ P 3016683415457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 99, value 1138943. -/
theorem cell17_meet : iter 99 335187046162 = iter 99 3016683415457 := by
  decide +kernel
/-- Cell 18 at j = 2219: u = 93347 + 2219*524288 = 1163488419, B = 670169329426, arrivals 103/187. -/
theorem cell18_arrivals :
    iter 103 670169329426 = 1 ∧ iter 187 6031523964833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670169329426 ↔ P 6031523964833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 670169329426 = iter 186 6031523964833 := by
  decide +kernel
/-- Cell 28 at j = 2219: u = 409824419 + 2219*452984832 = 1005583166627, B = 579215903977234, arrivals 230/184. -/
theorem cell28_arrivals :
    iter 230 579215903977234 = 1 ∧ iter 184 5212943135795105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579215903977234 ↔ P 5212943135795105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 2. -/
theorem cell28_meet : iter 229 579215903977234 = iter 229 5212943135795105 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2219: [0, 1, 3, 9, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2556370 ≠ iter k 23007329 ∧
    iter k 5113234 ≠ iter k 46019105 ∧
    iter k 20456722 ≠ iter k 184110497 ∧
    iter k 1309208338 ≠ iter k 11782875041 ∧
    iter k 2617732882 ≠ iter k 23559595937 ∧
    iter k 5235961618 ≠ iter k 47123654561 ∧
    iter k 10474778386 ≠ iter k 94273005473 ∧
    iter k 41888804626 ≠ iter k 376999241633 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2219
