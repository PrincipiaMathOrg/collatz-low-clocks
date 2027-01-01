set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3682.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3682, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3682 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3682.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3682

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










/-- Cell 0 at j = 3682: u = 0 + 3682*2 = 7364, B = 4241746, arrivals 130/157. -/
theorem cell0_arrivals :
    iter 130 4241746 = 1 ∧ iter 157 38175713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4241746 ↔ P 38175713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4241746 ≠ iter k 38175713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3682: u = 1 + 3682*4 = 14729, B = 8483986, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 8483986 = 1 ∧ iter 74 76355873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8483986 ↔ P 76355873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 59, value 38. -/
theorem cell1_meet : iter 59 8483986 = iter 59 76355873 := by
  decide +kernel
/-- Cell 2 at j = 3682: u = 7 + 3682*8 = 29463, B = 16970770, arrivals 78/140. -/
theorem cell2_arrivals :
    iter 78 16970770 = 1 ∧ iter 140 152736929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16970770 ↔ P 152736929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 16970770 = iter 139 152736929 := by
  decide +kernel
/-- Cell 3 at j = 3682: u = 11 + 3682*16 = 58923, B = 33939730, arrivals 179/79. -/
theorem cell3_arrivals :
    iter 179 33939730 = 1 ∧ iter 79 305457569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33939730 ↔ P 305457569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 33939730 = iter 178 305457569 := by
  decide +kernel
/-- Cell 4 at j = 3682: u = 19 + 3682*32 = 117843, B = 67877650, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 67877650 = 1 ∧ iter 153 610898849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67877650 ↔ P 610898849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 90, value 1460. -/
theorem cell4_meet : iter 90 67877650 = iter 90 610898849 := by
  decide +kernel
/-- Cell 5 at j = 3682: u = 3 + 3682*64 = 235651, B = 135735058, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 135735058 = 1 ∧ iter 154 1221615521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135735058 ↔ P 1221615521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 79, value 8201. -/
theorem cell5_meet : iter 79 135735058 = iter 79 1221615521 := by
  decide +kernel
/-- Cell 6 at j = 3682: u = 99 + 3682*128 = 471395, B = 271523602, arrivals 128/163. -/
theorem cell6_arrivals :
    iter 128 271523602 = 1 ∧ iter 163 2443712417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271523602 ↔ P 2443712417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 271523602 ≠ iter k 2443712417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3682: u = 35 + 3682*256 = 942627, B = 542953234, arrivals 191/156. -/
theorem cell7_arrivals :
    iter 191 542953234 = 1 ∧ iter 156 4886579105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542953234 ↔ P 4886579105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 542953234 ≠ iter k 4886579105 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3682: u = 419 + 3682*512 = 1885603, B = 1086107410, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1086107410 = 1 ∧ iter 157 9774966689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086107410 ↔ P 9774966689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 38704412. -/
theorem cell8_meet : iter 27 1086107410 = iter 27 9774966689 := by
  decide +kernel
/-- Cell 9 at j = 3682: u = 675 + 3682*1024 = 3771043, B = 2172120850, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2172120850 = 1 ∧ iter 120 19549087649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2172120850 ↔ P 19549087649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 4592171. -/
theorem cell9_meet : iter 39 2172120850 = iter 39 19549087649 := by
  decide +kernel
/-- Cell 10 at j = 3682: u = 163 + 3682*2048 = 7540899, B = 4343557906, arrivals 159/194. -/
theorem cell10_arrivals :
    iter 159 4343557906 = 1 ∧ iter 194 39092021153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4343557906 ↔ P 39092021153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4343557906 ≠ iter k 39092021153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3682: u = 1187 + 3682*4096 = 15082659, B = 8687611666, arrivals 187/141. -/
theorem cell11_arrivals :
    iter 187 8687611666 = 1 ∧ iter 141 78188504993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8687611666 ↔ P 78188504993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8687611666 = iter 186 78188504993 := by
  decide +kernel
/-- Cell 12 at j = 3682: u = 7331 + 3682*8192 = 30170275, B = 17378078482, arrivals 150/188. -/
theorem cell12_arrivals :
    iter 150 17378078482 = 1 ∧ iter 188 156402706337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17378078482 ↔ P 156402706337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 17378078482 = iter 187 156402706337 := by
  decide +kernel
/-- Cell 13 at j = 3682: u = 3235 + 3682*16384 = 60329123, B = 34749574930, arrivals 162/197. -/
theorem cell13_arrivals :
    iter 162 34749574930 = 1 ∧ iter 197 312746174369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34749574930 ↔ P 312746174369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34749574930 ≠ iter k 312746174369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3682: u = 11427 + 3682*32768 = 120663203, B = 69502005010, arrivals 144/190. -/
theorem cell14_arrivals :
    iter 144 69502005010 = 1 ∧ iter 190 625518045089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69502005010 ↔ P 625518045089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 69502005010 = iter 189 625518045089 := by
  decide +kernel
/-- Cell 16 at j = 3682: u = 27811 + 3682*131072 = 482634915, B = 277997711122, arrivals 200/135. -/
theorem cell16_arrivals :
    iter 200 277997711122 = 1 ∧ iter 135 2501979400097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277997711122 ↔ P 2501979400097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 277997711122 ≠ iter k 2501979400097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3682: u = 224419 + 3682*262144 = 965438627, B = 556092649234, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 556092649234 = 1 ∧ iter 174 5004833843105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556092649234 ↔ P 5004833843105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 78, value 22369574. -/
theorem cell17_meet : iter 78 556092649234 = iter 78 5004833843105 := by
  decide +kernel
/-- Cell 18 at j = 3682: u = 93347 + 3682*524288 = 1930521763, B = 1111980535570, arrivals 213/140. -/
theorem cell18_arrivals :
    iter 213 1111980535570 = 1 ∧ iter 140 10007824820129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111980535570 ↔ P 10007824820129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1111980535570 ≠ iter k 10007824820129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3682: u = 409824419 + 3682*452984832 = 1668299975843, B = 960940786085650, arrivals 180/210. -/
theorem cell28_arrivals :
    iter 180 960940786085650 = 1 ∧ iter 210 8648467074770849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960940786085650 ↔ P 8648467074770849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 960940786085650 = iter 209 8648467074770849 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3682: [0, 6, 7, 10, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4241746 ≠ iter k 38175713 ∧
    iter k 271523602 ≠ iter k 2443712417 ∧
    iter k 542953234 ≠ iter k 4886579105 ∧
    iter k 4343557906 ≠ iter k 39092021153 ∧
    iter k 34749574930 ≠ iter k 312746174369 ∧
    iter k 277997711122 ≠ iter k 2501979400097 ∧
    iter k 1111980535570 ≠ iter k 10007824820129 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3682
