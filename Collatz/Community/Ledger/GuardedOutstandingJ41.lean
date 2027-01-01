set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 41.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 41, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 41 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 41.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ41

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










/-- Cell 0 at j = 41: u = 0 + 41*2 = 82, B = 47314, arrivals 57/87. -/
theorem cell0_arrivals :
    iter 57 47314 = 1 ∧ iter 87 425825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47314 ↔ P 425825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 86, value 2. -/
theorem cell0_meet : iter 86 47314 = iter 86 425825 := by
  decide +kernel
/-- Cell 1 at j = 41: u = 1 + 41*4 = 165, B = 95122, arrivals 69/142. -/
theorem cell1_arrivals :
    iter 69 95122 = 1 ∧ iter 142 856097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95122 ↔ P 856097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 95122 ≠ iter k 856097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 41: u = 7 + 41*8 = 335, B = 193042, arrivals 135/124. -/
theorem cell2_arrivals :
    iter 135 193042 = 1 ∧ iter 124 1737377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193042 ↔ P 1737377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 193042 ≠ iter k 1737377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 41: u = 11 + 41*16 = 667, B = 384274, arrivals 125/144. -/
theorem cell3_arrivals :
    iter 125 384274 = 1 ∧ iter 144 3458465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384274 ↔ P 3458465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 384274 ≠ iter k 3458465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 41: u = 19 + 41*32 = 1331, B = 766738, arrivals 88/145. -/
theorem cell4_arrivals :
    iter 88 766738 = 1 ∧ iter 145 6900641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766738 ↔ P 6900641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 766738 ≠ iter k 6900641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 41: u = 3 + 41*64 = 2627, B = 1513234, arrivals 165/92. -/
theorem cell5_arrivals :
    iter 165 1513234 = 1 ∧ iter 92 13619105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1513234 ↔ P 13619105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1513234 ≠ iter k 13619105 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 41: u = 99 + 41*128 = 5347, B = 3079954, arrivals 155/55. -/
theorem cell6_arrivals :
    iter 155 3079954 = 1 ∧ iter 55 27719585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3079954 ↔ P 27719585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 3079954 = iter 154 27719585 := by
  decide +kernel
/-- Cell 7 at j = 41: u = 35 + 41*256 = 10531, B = 6065938, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 6065938 = 1 ∧ iter 167 54593441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6065938 ↔ P 54593441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 910919. -/
theorem cell7_meet : iter 17 6065938 = iter 17 54593441 := by
  decide +kernel
/-- Cell 8 at j = 41: u = 419 + 41*512 = 21411, B = 12332818, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 12332818 = 1 ∧ iter 76 110995361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12332818 ↔ P 110995361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 694505. -/
theorem cell8_meet : iter 20 12332818 = iter 20 110995361 := by
  decide +kernel
/-- Cell 9 at j = 41: u = 675 + 41*1024 = 42659, B = 24571666, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 24571666 = 1 ∧ iter 169 221144993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24571666 ↔ P 221144993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 691859. -/
theorem cell9_meet : iter 21 24571666 = iter 21 221144993 := by
  decide +kernel
/-- Cell 10 at j = 41: u = 163 + 41*2048 = 84131, B = 48459538, arrivals 94/208. -/
theorem cell10_arrivals :
    iter 94 48459538 = 1 ∧ iter 208 436135841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48459538 ↔ P 436135841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 48459538 = iter 207 436135841 := by
  decide +kernel
/-- Cell 11 at j = 41: u = 1187 + 41*4096 = 169123, B = 97414930, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 97414930 = 1 ∧ iter 163 876734369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97414930 ↔ P 876734369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 2603603. -/
theorem cell11_meet : iter 29 97414930 = iter 29 876734369 := by
  decide +kernel
/-- Cell 12 at j = 41: u = 7331 + 41*8192 = 343203, B = 197685010, arrivals 142/161. -/
theorem cell12_arrivals :
    iter 142 197685010 = 1 ∧ iter 161 1779165089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197685010 ↔ P 1779165089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 197685010 ≠ iter k 1779165089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 41: u = 3235 + 41*16384 = 674979, B = 388787986, arrivals 100/173. -/
theorem cell13_arrivals :
    iter 100 388787986 = 1 ∧ iter 173 3499091873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388787986 ↔ P 3499091873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 388787986 ≠ iter k 3499091873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 41: u = 11427 + 41*32768 = 1354915, B = 780431122, arrivals 163/128. -/
theorem cell14_arrivals :
    iter 163 780431122 = 1 ∧ iter 128 7023880097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780431122 ↔ P 7023880097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 780431122 ≠ iter k 7023880097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 41: u = 27811 + 41*131072 = 5401763, B = 3111415570, arrivals 119/100. -/
theorem cell16_arrivals :
    iter 119 3111415570 = 1 ∧ iter 100 28002740129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3111415570 ↔ P 28002740129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 3111415570 ≠ iter k 28002740129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 41: u = 224419 + 41*262144 = 10972323, B = 6320058130, arrivals 177/150. -/
theorem cell17_arrivals :
    iter 177 6320058130 = 1 ∧ iter 150 56880523169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6320058130 ↔ P 56880523169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 6320058130 ≠ iter k 56880523169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 41: u = 93347 + 41*524288 = 21589155, B = 12435353362, arrivals 140/170. -/
theorem cell18_arrivals :
    iter 140 12435353362 = 1 ∧ iter 170 111918180257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12435353362 ↔ P 111918180257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 12435353362 = iter 169 111918180257 := by
  decide +kernel
/-- Cell 28 at j = 41: u = 409824419 + 41*452984832 = 18982202531, B = 10933748657938, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 10933748657938 = 1 ∧ iter 229 98403737921441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10933748657938 ↔ P 98403737921441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 3424516967. -/
theorem cell28_meet : iter 37 10933748657938 = iter 37 98403737921441 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 41: [1, 2, 3, 4, 5, 12, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 95122 ≠ iter k 856097 ∧
    iter k 193042 ≠ iter k 1737377 ∧
    iter k 384274 ≠ iter k 3458465 ∧
    iter k 766738 ≠ iter k 6900641 ∧
    iter k 1513234 ≠ iter k 13619105 ∧
    iter k 197685010 ≠ iter k 1779165089 ∧
    iter k 388787986 ≠ iter k 3499091873 ∧
    iter k 780431122 ≠ iter k 7023880097 ∧
    iter k 3111415570 ≠ iter k 28002740129 ∧
    iter k 6320058130 ≠ iter k 56880523169 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ41
