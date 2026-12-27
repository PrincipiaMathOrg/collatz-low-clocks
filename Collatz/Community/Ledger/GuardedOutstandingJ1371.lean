set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1371.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1371, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1371 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1371.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1371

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










/-- Cell 0 at j = 1371: u = 0 + 1371*2 = 2742, B = 1579474, arrivals 127/100. -/
theorem cell0_arrivals :
    iter 127 1579474 = 1 ∧ iter 100 14215265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1579474 ↔ P 14215265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1579474 ≠ iter k 14215265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1371: u = 1 + 1371*4 = 5485, B = 3159442, arrivals 101/109. -/
theorem cell1_arrivals :
    iter 101 3159442 = 1 ∧ iter 109 28434977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3159442 ↔ P 28434977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 3159442 = iter 108 28434977 := by
  decide +kernel
/-- Cell 2 at j = 1371: u = 7 + 1371*8 = 10975, B = 6321682, arrivals 129/121. -/
theorem cell2_arrivals :
    iter 129 6321682 = 1 ∧ iter 121 56895137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6321682 ↔ P 56895137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 6321682 = iter 128 56895137 := by
  decide +kernel
/-- Cell 3 at j = 1371: u = 11 + 1371*16 = 21947, B = 12641554, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 12641554 = 1 ∧ iter 103 113773985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12641554 ↔ P 113773985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 427619. -/
theorem cell3_meet : iter 35 12641554 = iter 35 113773985 := by
  decide +kernel
/-- Cell 4 at j = 1371: u = 19 + 1371*32 = 43891, B = 25281298, arrivals 172/104. -/
theorem cell4_arrivals :
    iter 172 25281298 = 1 ∧ iter 104 227531681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25281298 ↔ P 227531681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 25281298 = iter 171 227531681 := by
  decide +kernel
/-- Cell 5 at j = 1371: u = 3 + 1371*64 = 87747, B = 50542354, arrivals 197/178. -/
theorem cell5_arrivals :
    iter 197 50542354 = 1 ∧ iter 178 454881185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50542354 ↔ P 454881185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50542354 ≠ iter k 454881185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1371: u = 99 + 1371*128 = 175587, B = 101138194, arrivals 179/90. -/
theorem cell6_arrivals :
    iter 179 101138194 = 1 ∧ iter 90 910243745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101138194 ↔ P 910243745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 101138194 ≠ iter k 910243745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1371: u = 35 + 1371*256 = 351011, B = 202182418, arrivals 199/123. -/
theorem cell7_arrivals :
    iter 199 202182418 = 1 ∧ iter 123 1819641761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202182418 ↔ P 1819641761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 198, value 2. -/
theorem cell7_meet : iter 198 202182418 = iter 198 1819641761 := by
  decide +kernel
/-- Cell 8 at j = 1371: u = 419 + 1371*512 = 702371, B = 404565778, arrivals 181/176. -/
theorem cell8_arrivals :
    iter 181 404565778 = 1 ∧ iter 176 3641092001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404565778 ↔ P 3641092001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 404565778 ≠ iter k 3641092001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1371: u = 675 + 1371*1024 = 1404579, B = 809037586, arrivals 182/177. -/
theorem cell9_arrivals :
    iter 182 809037586 = 1 ∧ iter 177 7281338273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809037586 ↔ P 7281338273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 809037586 ≠ iter k 7281338273 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1371: u = 163 + 1371*2048 = 2807971, B = 1617391378, arrivals 94/99. -/
theorem cell10_arrivals :
    iter 94 1617391378 = 1 ∧ iter 99 14556522401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1617391378 ↔ P 14556522401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1617391378 ≠ iter k 14556522401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1371: u = 1187 + 1371*4096 = 5616803, B = 3235278610, arrivals 127/195. -/
theorem cell11_arrivals :
    iter 127 3235278610 = 1 ∧ iter 195 29117507489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3235278610 ↔ P 29117507489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 3235278610 = iter 194 29117507489 := by
  decide +kernel
/-- Cell 12 at j = 1371: u = 7331 + 1371*8192 = 11238563, B = 6473412370, arrivals 185/185. -/
theorem cell12_arrivals :
    iter 185 6473412370 = 1 ∧ iter 185 58260711329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6473412370 ↔ P 58260711329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 92, value 3863. -/
theorem cell12_meet : iter 92 6473412370 = iter 92 58260711329 := by
  decide +kernel
/-- Cell 13 at j = 1371: u = 3235 + 1371*16384 = 22465699, B = 12940242706, arrivals 205/205. -/
theorem cell13_arrivals :
    iter 205 12940242706 = 1 ∧ iter 205 116462184353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12940242706 ↔ P 116462184353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 3513638. -/
theorem cell13_meet : iter 80 12940242706 = iter 80 116462184353 := by
  decide +kernel
/-- Cell 14 at j = 1371: u = 11427 + 1371*32768 = 44936355, B = 25883340562, arrivals 98/168. -/
theorem cell14_arrivals :
    iter 98 25883340562 = 1 ∧ iter 168 232950065057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25883340562 ↔ P 232950065057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 25883340562 = iter 167 232950065057 := by
  decide +kernel
/-- Cell 16 at j = 1371: u = 27811 + 1371*131072 = 179727523, B = 103523053330, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 103523053330 = 1 ∧ iter 189 931707479969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103523053330 ↔ P 931707479969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 204952043. -/
theorem cell16_meet : iter 28 103523053330 = iter 28 931707479969 := by
  decide +kernel
/-- Cell 17 at j = 1371: u = 224419 + 1371*262144 = 359623843, B = 207143333650, arrivals 190/190. -/
theorem cell17_arrivals :
    iter 190 207143333650 = 1 ∧ iter 190 1864290002849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207143333650 ↔ P 1864290002849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 46, value 92375918. -/
theorem cell17_meet : iter 46 207143333650 = iter 46 1864290002849 := by
  decide +kernel
/-- Cell 18 at j = 1371: u = 93347 + 1371*524288 = 718892195, B = 414081904402, arrivals 359/210. -/
theorem cell18_arrivals :
    iter 359 414081904402 = 1 ∧ iter 210 3726737139617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414081904402 ↔ P 3726737139617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 414081904402 ≠ iter k 3726737139617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1371: u = 409824419 + 1371*452984832 = 621452029091, B = 357956368756498, arrivals 207/223. -/
theorem cell28_arrivals :
    iter 207 357956368756498 = 1 ∧ iter 223 3221607318808481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357956368756498 ↔ P 3221607318808481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 222, value 2. -/
theorem cell28_meet : iter 222 357956368756498 = iter 222 3221607318808481 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1371: [0, 5, 6, 8, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1579474 ≠ iter k 14215265 ∧
    iter k 50542354 ≠ iter k 454881185 ∧
    iter k 101138194 ≠ iter k 910243745 ∧
    iter k 404565778 ≠ iter k 3641092001 ∧
    iter k 809037586 ≠ iter k 7281338273 ∧
    iter k 1617391378 ≠ iter k 14556522401 ∧
    iter k 414081904402 ≠ iter k 3726737139617 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1371
