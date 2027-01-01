set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3827.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3827, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3827 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3827.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3827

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










/-- Cell 0 at j = 3827: u = 0 + 3827*2 = 7654, B = 4408786, arrivals 81/157. -/
theorem cell0_arrivals :
    iter 81 4408786 = 1 ∧ iter 157 39679073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4408786 ↔ P 39679073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4408786 = iter 156 39679073 := by
  decide +kernel
/-- Cell 1 at j = 3827: u = 1 + 3827*4 = 15309, B = 8818066, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8818066 = 1 ∧ iter 120 79362593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8818066 ↔ P 79362593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 3683. -/
theorem cell1_meet : iter 35 8818066 = iter 35 79362593 := by
  decide +kernel
/-- Cell 2 at j = 3827: u = 7 + 3827*8 = 30623, B = 17638930, arrivals 102/83. -/
theorem cell2_arrivals :
    iter 102 17638930 = 1 ∧ iter 83 158750369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17638930 ↔ P 158750369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17638930 ≠ iter k 158750369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3827: u = 11 + 3827*16 = 61243, B = 35276050, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 35276050 = 1 ∧ iter 106 317484449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35276050 ↔ P 317484449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 57, value 151193. -/
theorem cell3_meet : iter 57 35276050 = iter 57 317484449 := by
  decide +kernel
/-- Cell 4 at j = 3827: u = 19 + 3827*32 = 122483, B = 70550290, arrivals 115/104. -/
theorem cell4_arrivals :
    iter 115 70550290 = 1 ∧ iter 104 634952609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70550290 ↔ P 634952609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70550290 ≠ iter k 634952609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3827: u = 3 + 3827*64 = 244931, B = 141080338, arrivals 162/105. -/
theorem cell5_arrivals :
    iter 162 141080338 = 1 ∧ iter 105 1269723041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141080338 ↔ P 1269723041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 141080338 ≠ iter k 1269723041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3827: u = 99 + 3827*128 = 489955, B = 282214162, arrivals 190/109. -/
theorem cell6_arrivals :
    iter 190 282214162 = 1 ∧ iter 109 2539927457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282214162 ↔ P 2539927457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 282214162 ≠ iter k 2539927457 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3827: u = 35 + 3827*256 = 979747, B = 564334354, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 564334354 = 1 ∧ iter 126 5079009185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564334354 ↔ P 5079009185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 190677908. -/
theorem cell7_meet : iter 19 564334354 = iter 19 5079009185 := by
  decide +kernel
/-- Cell 8 at j = 3827: u = 419 + 3827*512 = 1959843, B = 1128869650, arrivals 89/268. -/
theorem cell8_arrivals :
    iter 89 1128869650 = 1 ∧ iter 268 10159826849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128869650 ↔ P 10159826849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1128869650 ≠ iter k 10159826849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3827: u = 675 + 3827*1024 = 3919523, B = 2257645330, arrivals 112/212. -/
theorem cell9_arrivals :
    iter 112 2257645330 = 1 ∧ iter 212 20318807969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2257645330 ↔ P 20318807969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2257645330 = iter 211 20318807969 := by
  decide +kernel
/-- Cell 10 at j = 3827: u = 163 + 3827*2048 = 7837859, B = 4514606866, arrivals 91/224. -/
theorem cell10_arrivals :
    iter 91 4514606866 = 1 ∧ iter 224 40631461793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4514606866 ↔ P 40631461793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4514606866 ≠ iter k 40631461793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3827: u = 1187 + 3827*4096 = 15676579, B = 9029709586, arrivals 233/187. -/
theorem cell11_arrivals :
    iter 233 9029709586 = 1 ∧ iter 187 81267386273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9029709586 ↔ P 81267386273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 232, value 2. -/
theorem cell11_meet : iter 232 9029709586 = iter 232 81267386273 := by
  decide +kernel
/-- Cell 12 at j = 3827: u = 7331 + 3827*8192 = 31358115, B = 18062274322, arrivals 196/291. -/
theorem cell12_arrivals :
    iter 196 18062274322 = 1 ∧ iter 291 162560468897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18062274322 ↔ P 162560468897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18062274322 ≠ iter k 162560468897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3827: u = 3235 + 3827*16384 = 62704803, B = 36117966610, arrivals 189/151. -/
theorem cell13_arrivals :
    iter 189 36117966610 = 1 ∧ iter 151 325061699489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36117966610 ↔ P 325061699489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 36117966610 = iter 188 325061699489 := by
  decide +kernel
/-- Cell 14 at j = 3827: u = 11427 + 3827*32768 = 125414563, B = 72238788370, arrivals 114/274. -/
theorem cell14_arrivals :
    iter 114 72238788370 = 1 ∧ iter 274 650149095329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72238788370 ↔ P 650149095329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 273, value 2. -/
theorem cell14_meet : iter 273 72238788370 = iter 273 650149095329 := by
  decide +kernel
/-- Cell 16 at j = 3827: u = 27811 + 3827*131072 = 501640355, B = 288944844562, arrivals 192/154. -/
theorem cell16_arrivals :
    iter 192 288944844562 = 1 ∧ iter 154 2600503601057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288944844562 ↔ P 2600503601057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 288944844562 = iter 191 2600503601057 := by
  decide +kernel
/-- Cell 17 at j = 3827: u = 224419 + 3827*262144 = 1003449507, B = 577986916114, arrivals 117/182. -/
theorem cell17_arrivals :
    iter 117 577986916114 = 1 ∧ iter 182 5201882245025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577986916114 ↔ P 5201882245025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 577986916114 ≠ iter k 5201882245025 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3827: u = 93347 + 3827*524288 = 2006543523, B = 1155769069330, arrivals 175/202. -/
theorem cell18_arrivals :
    iter 175 1155769069330 = 1 ∧ iter 202 10401921623969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155769069330 ↔ P 10401921623969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1155769069330 ≠ iter k 10401921623969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3827: u = 409824419 + 3827*452984832 = 1733982776483, B = 998774079254290, arrivals 161/234. -/
theorem cell28_arrivals :
    iter 161 998774079254290 = 1 ∧ iter 234 8988966713288609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998774079254290 ↔ P 8988966713288609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 998774079254290 ≠ iter k 8988966713288609 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3827: [2, 4, 5, 6, 8, 10, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17638930 ≠ iter k 158750369 ∧
    iter k 70550290 ≠ iter k 634952609 ∧
    iter k 141080338 ≠ iter k 1269723041 ∧
    iter k 282214162 ≠ iter k 2539927457 ∧
    iter k 1128869650 ≠ iter k 10159826849 ∧
    iter k 4514606866 ≠ iter k 40631461793 ∧
    iter k 18062274322 ≠ iter k 162560468897 ∧
    iter k 577986916114 ≠ iter k 5201882245025 ∧
    iter k 1155769069330 ≠ iter k 10401921623969 ∧
    iter k 998774079254290 ≠ iter k 8988966713288609 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3827
