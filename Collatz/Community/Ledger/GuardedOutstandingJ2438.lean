set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2438.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2438, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2438 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2438.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2438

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










/-- Cell 0 at j = 2438: u = 0 + 2438*2 = 4876, B = 2808658, arrivals 131/177. -/
theorem cell0_arrivals :
    iter 131 2808658 = 1 ∧ iter 177 25277921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2808658 ↔ P 25277921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 176, value 2. -/
theorem cell0_meet : iter 176 2808658 = iter 176 25277921 := by
  decide +kernel
/-- Cell 1 at j = 2438: u = 1 + 2438*4 = 9753, B = 5617810, arrivals 178/178. -/
theorem cell1_arrivals :
    iter 178 5617810 = 1 ∧ iter 178 50560289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5617810 ↔ P 50560289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 4070. -/
theorem cell1_meet : iter 77 5617810 = iter 77 50560289 := by
  decide +kernel
/-- Cell 2 at j = 2438: u = 7 + 2438*8 = 19511, B = 11238418, arrivals 106/160. -/
theorem cell2_arrivals :
    iter 106 11238418 = 1 ∧ iter 160 101145761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11238418 ↔ P 101145761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 11238418 = iter 159 101145761 := by
  decide +kernel
/-- Cell 3 at j = 2438: u = 11 + 2438*16 = 39019, B = 22475026, arrivals 91/107. -/
theorem cell3_arrivals :
    iter 91 22475026 = 1 ∧ iter 107 202275233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22475026 ↔ P 202275233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 106, value 2. -/
theorem cell3_meet : iter 106 22475026 = iter 106 202275233 := by
  decide +kernel
/-- Cell 4 at j = 2438: u = 19 + 2438*32 = 78035, B = 44948242, arrivals 181/181. -/
theorem cell4_arrivals :
    iter 181 44948242 = 1 ∧ iter 181 404534177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44948242 ↔ P 404534177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 3260. -/
theorem cell4_meet : iter 93 44948242 = iter 93 404534177 := by
  decide +kernel
/-- Cell 5 at j = 2438: u = 3 + 2438*64 = 156035, B = 89876242, arrivals 117/182. -/
theorem cell5_arrivals :
    iter 117 89876242 = 1 ∧ iter 182 808886177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89876242 ↔ P 808886177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 89876242 ≠ iter k 808886177 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2438: u = 99 + 2438*128 = 312163, B = 179805970, arrivals 183/194. -/
theorem cell6_arrivals :
    iter 183 179805970 = 1 ∧ iter 194 1618253729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179805970 ↔ P 1618253729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 179805970 ≠ iter k 1618253729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2438: u = 35 + 2438*256 = 624163, B = 359517970, arrivals 127/119. -/
theorem cell7_arrivals :
    iter 127 359517970 = 1 ∧ iter 119 3235661729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359517970 ↔ P 3235661729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 126, value 2. -/
theorem cell7_meet : iter 126 359517970 = iter 126 3235661729 := by
  decide +kernel
/-- Cell 8 at j = 2438: u = 419 + 2438*512 = 1248675, B = 719236882, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 719236882 = 1 ∧ iter 185 6473131937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719236882 ↔ P 6473131937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 11391401. -/
theorem cell8_meet : iter 25 719236882 = iter 25 6473131937 := by
  decide +kernel
/-- Cell 9 at j = 2438: u = 675 + 2438*1024 = 2497187, B = 1438379794, arrivals 186/197. -/
theorem cell9_arrivals :
    iter 186 1438379794 = 1 ∧ iter 197 12945418145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1438379794 ↔ P 12945418145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1438379794 ≠ iter k 12945418145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2438: u = 163 + 2438*2048 = 4993187, B = 2876075794, arrivals 149/168. -/
theorem cell10_arrivals :
    iter 149 2876075794 = 1 ∧ iter 168 25884682145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2876075794 ↔ P 25884682145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2876075794 ≠ iter k 25884682145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2438: u = 1187 + 2438*4096 = 9987235, B = 5752647442, arrivals 99/169. -/
theorem cell11_arrivals :
    iter 99 5752647442 = 1 ∧ iter 169 51773826977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5752647442 ↔ P 51773826977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 5752647442 = iter 168 51773826977 := by
  decide +kernel
/-- Cell 12 at j = 2438: u = 7331 + 2438*8192 = 19979427, B = 11508150034, arrivals 200/170. -/
theorem cell12_arrivals :
    iter 200 11508150034 = 1 ∧ iter 170 103573350305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11508150034 ↔ P 103573350305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 11508150034 = iter 199 103573350305 := by
  decide +kernel
/-- Cell 13 at j = 2438: u = 3235 + 2438*16384 = 39947427, B = 23009718034, arrivals 117/171. -/
theorem cell13_arrivals :
    iter 117 23009718034 = 1 ∧ iter 171 207087462305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23009718034 ↔ P 207087462305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 23009718034 = iter 170 207087462305 := by
  decide +kernel
/-- Cell 14 at j = 2438: u = 11427 + 2438*32768 = 79899811, B = 46022291218, arrivals 118/218. -/
theorem cell14_arrivals :
    iter 118 46022291218 = 1 ∧ iter 218 414200620961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46022291218 ↔ P 414200620961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 46022291218 = iter 217 414200620961 := by
  decide +kernel
/-- Cell 16 at j = 2438: u = 27811 + 2438*131072 = 319581347, B = 184078855954, arrivals 174/174. -/
theorem cell16_arrivals :
    iter 174 184078855954 = 1 ∧ iter 174 1656709703585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184078855954 ↔ P 1656709703585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 59238551. -/
theorem cell16_meet : iter 75 184078855954 = iter 75 1656709703585 := by
  decide +kernel
/-- Cell 17 at j = 2438: u = 224419 + 2438*262144 = 639331491, B = 368254938898, arrivals 194/221. -/
theorem cell17_arrivals :
    iter 194 368254938898 = 1 ∧ iter 221 3314294450081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368254938898 ↔ P 3314294450081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 368254938898 ≠ iter k 3314294450081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2438: u = 93347 + 2438*524288 = 1278307491, B = 736305114898, arrivals 122/279. -/
theorem cell18_arrivals :
    iter 122 736305114898 = 1 ∧ iter 279 6626746034081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736305114898 ↔ P 6626746034081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 736305114898 ≠ iter k 6626746034081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2438: u = 409824419 + 2438*452984832 = 1104786844835, B = 636357222625042, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 636357222625042 = 1 ∧ iter 211 5727215003625377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636357222625042 ↔ P 5727215003625377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 107, value 312833. -/
theorem cell28_meet : iter 107 636357222625042 = iter 107 5727215003625377 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2438: [5, 6, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 89876242 ≠ iter k 808886177 ∧
    iter k 179805970 ≠ iter k 1618253729 ∧
    iter k 1438379794 ≠ iter k 12945418145 ∧
    iter k 2876075794 ≠ iter k 25884682145 ∧
    iter k 368254938898 ≠ iter k 3314294450081 ∧
    iter k 736305114898 ≠ iter k 6626746034081 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2438
