set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 967.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 967, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 967 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 967.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ967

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










/-- Cell 0 at j = 967: u = 0 + 967*2 = 1934, B = 1114066, arrivals 60/98. -/
theorem cell0_arrivals :
    iter 60 1114066 = 1 ∧ iter 98 10026593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114066 ↔ P 10026593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 1114066 = iter 97 10026593 := by
  decide +kernel
/-- Cell 1 at j = 967: u = 1 + 967*4 = 3869, B = 2228626, arrivals 118/126. -/
theorem cell1_arrivals :
    iter 118 2228626 = 1 ∧ iter 126 20057633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2228626 ↔ P 20057633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 2228626 = iter 125 20057633 := by
  decide +kernel
/-- Cell 2 at j = 967: u = 7 + 967*8 = 7743, B = 4460050, arrivals 184/119. -/
theorem cell2_arrivals :
    iter 184 4460050 = 1 ∧ iter 119 40140449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4460050 ↔ P 40140449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4460050 ≠ iter k 40140449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 967: u = 11 + 967*16 = 15483, B = 8918290, arrivals 109/185. -/
theorem cell3_arrivals :
    iter 109 8918290 = 1 ∧ iter 185 80264609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8918290 ↔ P 80264609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 8918290 = iter 184 80264609 := by
  decide +kernel
/-- Cell 4 at j = 967: u = 19 + 967*32 = 30963, B = 17834770, arrivals 110/167. -/
theorem cell4_arrivals :
    iter 110 17834770 = 1 ∧ iter 167 160512929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17834770 ↔ P 160512929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17834770 ≠ iter k 160512929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 967: u = 3 + 967*64 = 61891, B = 35649298, arrivals 187/65. -/
theorem cell5_arrivals :
    iter 187 35649298 = 1 ∧ iter 65 320843681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35649298 ↔ P 320843681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 35649298 = iter 186 320843681 := by
  decide +kernel
/-- Cell 6 at j = 967: u = 99 + 967*128 = 123875, B = 71352082, arrivals 112/188. -/
theorem cell6_arrivals :
    iter 112 71352082 = 1 ∧ iter 188 642168737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71352082 ↔ P 642168737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 187, value 2. -/
theorem cell6_meet : iter 187 71352082 = iter 187 642168737 := by
  decide +kernel
/-- Cell 7 at j = 967: u = 35 + 967*256 = 247587, B = 142610194, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 142610194 = 1 ∧ iter 151 1283491745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142610194 ↔ P 1283491745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 79, value 8606. -/
theorem cell7_meet : iter 79 142610194 = iter 79 1283491745 := by
  decide +kernel
/-- Cell 8 at j = 967: u = 419 + 967*512 = 495523, B = 285421330, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 285421330 = 1 ∧ iter 171 2568791969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285421330 ↔ P 2568791969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 46, value 381854. -/
theorem cell8_meet : iter 46 285421330 = iter 46 2568791969 := by
  decide +kernel
/-- Cell 9 at j = 967: u = 675 + 967*1024 = 990883, B = 570748690, arrivals 134/153. -/
theorem cell9_arrivals :
    iter 134 570748690 = 1 ∧ iter 153 5136738209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570748690 ↔ P 5136738209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 570748690 ≠ iter k 5136738209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 967: u = 163 + 967*2048 = 1980579, B = 1140813586, arrivals 108/200. -/
theorem cell10_arrivals :
    iter 108 1140813586 = 1 ∧ iter 200 10267322273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140813586 ↔ P 10267322273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 1140813586 = iter 199 10267322273 := by
  decide +kernel
/-- Cell 11 at j = 967: u = 1187 + 967*4096 = 3962019, B = 2282123026, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 2282123026 = 1 ∧ iter 147 20539107233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2282123026 ↔ P 20539107233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 120755. -/
theorem cell11_meet : iter 57 2282123026 = iter 57 20539107233 := by
  decide +kernel
/-- Cell 12 at j = 967: u = 7331 + 967*8192 = 7928995, B = 4567101202, arrivals 91/213. -/
theorem cell12_arrivals :
    iter 91 4567101202 = 1 ∧ iter 213 41103910817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4567101202 ↔ P 41103910817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 4567101202 = iter 212 41103910817 := by
  decide +kernel
/-- Cell 13 at j = 967: u = 3235 + 967*16384 = 15846563, B = 9127620370, arrivals 214/214. -/
theorem cell13_arrivals :
    iter 214 9127620370 = 1 ∧ iter 214 82148583329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9127620370 ↔ P 82148583329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 146537201. -/
theorem cell13_meet : iter 44 9127620370 = iter 44 82148583329 := by
  decide +kernel
/-- Cell 14 at j = 967: u = 11427 + 967*32768 = 31698083, B = 18258095890, arrivals 177/93. -/
theorem cell14_arrivals :
    iter 177 18258095890 = 1 ∧ iter 93 164322863009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18258095890 ↔ P 164322863009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 18258095890 = iter 176 164322863009 := by
  decide +kernel
/-- Cell 16 at j = 967: u = 27811 + 967*131072 = 126774435, B = 73022074642, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 73022074642 = 1 ∧ iter 141 657198671777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73022074642 ↔ P 657198671777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 51459662. -/
theorem cell16_meet : iter 39 73022074642 = iter 39 657198671777 := by
  decide +kernel
/-- Cell 17 at j = 967: u = 224419 + 967*262144 = 253717667, B = 146141376274, arrivals 142/161. -/
theorem cell17_arrivals :
    iter 142 146141376274 = 1 ∧ iter 161 1315272386465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146141376274 ↔ P 1315272386465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 146141376274 ≠ iter k 1315272386465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 967: u = 93347 + 967*524288 = 507079843, B = 292077989650, arrivals 116/143. -/
theorem cell18_arrivals :
    iter 116 292077989650 = 1 ∧ iter 143 2628701906849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292077989650 ↔ P 2628701906849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 292077989650 ≠ iter k 2628701906849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 967: u = 409824419 + 967*452984832 = 438446156963, B = 252544986410770, arrivals 167/178. -/
theorem cell28_arrivals :
    iter 167 252544986410770 = 1 ∧ iter 178 2272904877696929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252544986410770 ↔ P 2272904877696929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 252544986410770 ≠ iter k 2272904877696929 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 967: [2, 4, 9, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4460050 ≠ iter k 40140449 ∧
    iter k 17834770 ≠ iter k 160512929 ∧
    iter k 570748690 ≠ iter k 5136738209 ∧
    iter k 146141376274 ≠ iter k 1315272386465 ∧
    iter k 292077989650 ≠ iter k 2628701906849 ∧
    iter k 252544986410770 ≠ iter k 2272904877696929 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ967
