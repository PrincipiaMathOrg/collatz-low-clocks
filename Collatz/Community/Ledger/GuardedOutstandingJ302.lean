set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 302.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 302, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 302 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 302.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ302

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










/-- Cell 0 at j = 302: u = 0 + 302*2 = 604, B = 347986, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 347986 = 1 ∧ iter 117 3131873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347986 ↔ P 3131873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 66, value 2126. -/
theorem cell0_meet : iter 66 347986 = iter 66 3131873 := by
  decide +kernel
/-- Cell 1 at j = 302: u = 1 + 302*4 = 1209, B = 696466, arrivals 91/53. -/
theorem cell1_arrivals :
    iter 91 696466 = 1 ∧ iter 53 6268193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696466 ↔ P 6268193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 696466 = iter 90 6268193 := by
  decide +kernel
/-- Cell 2 at j = 302: u = 7 + 302*8 = 2423, B = 1395730, arrivals 103/92. -/
theorem cell2_arrivals :
    iter 103 1395730 = 1 ∧ iter 92 12561569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1395730 ↔ P 12561569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1395730 ≠ iter k 12561569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 302: u = 11 + 302*16 = 4843, B = 2789650, arrivals 150/93. -/
theorem cell3_arrivals :
    iter 150 2789650 = 1 ∧ iter 93 25106849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2789650 ↔ P 25106849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2789650 ≠ iter k 25106849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 302: u = 19 + 302*32 = 9683, B = 5577490, arrivals 113/132. -/
theorem cell4_arrivals :
    iter 113 5577490 = 1 ∧ iter 132 50197409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5577490 ↔ P 50197409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5577490 ≠ iter k 50197409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 302: u = 3 + 302*64 = 19331, B = 11134738, arrivals 152/133. -/
theorem cell5_arrivals :
    iter 152 11134738 = 1 ∧ iter 133 100212641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11134738 ↔ P 100212641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 11134738 ≠ iter k 100212641 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 302: u = 99 + 302*128 = 38755, B = 22322962, arrivals 99/134. -/
theorem cell6_arrivals :
    iter 99 22322962 = 1 ∧ iter 134 200906657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22322962 ↔ P 200906657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 22322962 ≠ iter k 200906657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 302: u = 35 + 302*256 = 77347, B = 44551954, arrivals 127/135. -/
theorem cell7_arrivals :
    iter 127 44551954 = 1 ∧ iter 135 400967585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44551954 ↔ P 400967585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 134, value 2. -/
theorem cell7_meet : iter 134 44551954 = iter 134 400967585 := by
  decide +kernel
/-- Cell 8 at j = 302: u = 419 + 302*512 = 155043, B = 89304850, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 89304850 = 1 ∧ iter 128 803743649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89304850 ↔ P 803743649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 10058141. -/
theorem cell8_meet : iter 19 89304850 = iter 19 803743649 := by
  decide +kernel
/-- Cell 9 at j = 302: u = 675 + 302*1024 = 309923, B = 178515730, arrivals 99/129. -/
theorem cell9_arrivals :
    iter 99 178515730 = 1 ∧ iter 129 1606641569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178515730 ↔ P 1606641569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 128, value 2. -/
theorem cell9_meet : iter 128 178515730 = iter 128 1606641569 := by
  decide +kernel
/-- Cell 10 at j = 302: u = 163 + 302*2048 = 618659, B = 356347666, arrivals 127/165. -/
theorem cell10_arrivals :
    iter 127 356347666 = 1 ∧ iter 165 3207128993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356347666 ↔ P 3207128993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 356347666 = iter 164 3207128993 := by
  decide +kernel
/-- Cell 11 at j = 302: u = 1187 + 302*4096 = 1238179, B = 713191186, arrivals 120/204. -/
theorem cell11_arrivals :
    iter 120 713191186 = 1 ∧ iter 204 6418720673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713191186 ↔ P 6418720673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 713191186 = iter 203 6418720673 := by
  decide +kernel
/-- Cell 12 at j = 302: u = 7331 + 302*8192 = 2481315, B = 1429237522, arrivals 102/105. -/
theorem cell12_arrivals :
    iter 102 1429237522 = 1 ∧ iter 105 12863137697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1429237522 ↔ P 12863137697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1429237522 ≠ iter k 12863137697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 302: u = 3235 + 302*16384 = 4951203, B = 2851893010, arrivals 252/130. -/
theorem cell13_arrivals :
    iter 252 2851893010 = 1 ∧ iter 130 25667037089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2851893010 ↔ P 25667037089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 251, value 2. -/
theorem cell13_meet : iter 251 2851893010 = iter 251 25667037089 := by
  decide +kernel
/-- Cell 14 at j = 302: u = 11427 + 302*32768 = 9907363, B = 5706641170, arrivals 161/188. -/
theorem cell14_arrivals :
    iter 161 5706641170 = 1 ∧ iter 188 51359770529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5706641170 ↔ P 51359770529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5706641170 ≠ iter k 51359770529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 302: u = 27811 + 302*131072 = 39611555, B = 22816255762, arrivals 163/209. -/
theorem cell16_arrivals :
    iter 163 22816255762 = 1 ∧ iter 209 205346301857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22816255762 ↔ P 205346301857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 22816255762 = iter 208 205346301857 := by
  decide +kernel
/-- Cell 17 at j = 302: u = 224419 + 302*262144 = 79391907, B = 45729738514, arrivals 107/229. -/
theorem cell17_arrivals :
    iter 107 45729738514 = 1 ∧ iter 229 411567646625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45729738514 ↔ P 411567646625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 45729738514 = iter 228 411567646625 := by
  decide +kernel
/-- Cell 18 at j = 302: u = 93347 + 302*524288 = 158428323, B = 91254714130, arrivals 173/211. -/
theorem cell18_arrivals :
    iter 173 91254714130 = 1 ∧ iter 211 821292427169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91254714130 ↔ P 821292427169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 91254714130 = iter 210 821292427169 := by
  decide +kernel
/-- Cell 28 at j = 302: u = 409824419 + 302*452984832 = 137211243683, B = 79033676361490, arrivals 319/162. -/
theorem cell28_arrivals :
    iter 319 79033676361490 = 1 ∧ iter 162 711303087253409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79033676361490 ↔ P 711303087253409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 79033676361490 ≠ iter k 711303087253409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 302: [2, 3, 4, 5, 6, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1395730 ≠ iter k 12561569 ∧
    iter k 2789650 ≠ iter k 25106849 ∧
    iter k 5577490 ≠ iter k 50197409 ∧
    iter k 11134738 ≠ iter k 100212641 ∧
    iter k 22322962 ≠ iter k 200906657 ∧
    iter k 1429237522 ≠ iter k 12863137697 ∧
    iter k 5706641170 ≠ iter k 51359770529 ∧
    iter k 79033676361490 ≠ iter k 711303087253409 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ302
