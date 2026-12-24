set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2068.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2068, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2068 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2068.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2068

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










/-- Cell 0 at j = 2068: u = 0 + 2068*2 = 4136, B = 2382418, arrivals 153/118. -/
theorem cell0_arrivals :
    iter 153 2382418 = 1 ∧ iter 118 21441761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2382418 ↔ P 21441761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2382418 ≠ iter k 21441761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2068: u = 1 + 2068*4 = 8273, B = 4765330, arrivals 81/116. -/
theorem cell1_arrivals :
    iter 81 4765330 = 1 ∧ iter 116 42887969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4765330 ↔ P 42887969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4765330 ≠ iter k 42887969 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2068: u = 7 + 2068*8 = 16551, B = 9533458, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 9533458 = 1 ∧ iter 101 85801121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9533458 ↔ P 85801121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 12755. -/
theorem cell2_meet : iter 46 9533458 = iter 46 85801121 := by
  decide +kernel
/-- Cell 3 at j = 2068: u = 11 + 2068*16 = 33099, B = 19065106, arrivals 102/129. -/
theorem cell3_arrivals :
    iter 102 19065106 = 1 ∧ iter 129 171585953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19065106 ↔ P 171585953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19065106 ≠ iter k 171585953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2068: u = 19 + 2068*32 = 66195, B = 38128402, arrivals 103/103. -/
theorem cell4_arrivals :
    iter 103 38128402 = 1 ∧ iter 103 343155617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38128402 ↔ P 343155617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 95537. -/
theorem cell4_meet : iter 34 38128402 = iter 34 343155617 := by
  decide +kernel
/-- Cell 5 at j = 2068: u = 3 + 2068*64 = 132355, B = 76236562, arrivals 120/131. -/
theorem cell5_arrivals :
    iter 120 76236562 = 1 ∧ iter 131 686129057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76236562 ↔ P 686129057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76236562 ≠ iter k 686129057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2068: u = 99 + 2068*128 = 264803, B = 152526610, arrivals 124/186. -/
theorem cell6_arrivals :
    iter 124 152526610 = 1 ∧ iter 186 1372739489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152526610 ↔ P 1372739489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 185, value 2. -/
theorem cell6_meet : iter 185 152526610 = iter 185 1372739489 := by
  decide +kernel
/-- Cell 7 at j = 2068: u = 35 + 2068*256 = 529443, B = 304959250, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 304959250 = 1 ∧ iter 106 2744633249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304959250 ↔ P 2744633249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30530360. -/
theorem cell7_meet : iter 16 304959250 = iter 16 2744633249 := by
  decide +kernel
/-- Cell 8 at j = 2068: u = 419 + 2068*512 = 1059235, B = 610119442, arrivals 302/107. -/
theorem cell8_arrivals :
    iter 302 610119442 = 1 ∧ iter 107 5491074977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610119442 ↔ P 5491074977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 610119442 ≠ iter k 5491074977 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2068: u = 675 + 2068*1024 = 2118307, B = 1220144914, arrivals 97/189. -/
theorem cell9_arrivals :
    iter 97 1220144914 = 1 ∧ iter 189 10981304225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220144914 ↔ P 10981304225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 1220144914 = iter 188 10981304225 := by
  decide +kernel
/-- Cell 10 at j = 2068: u = 163 + 2068*2048 = 4235427, B = 2439606034, arrivals 163/174. -/
theorem cell10_arrivals :
    iter 163 2439606034 = 1 ∧ iter 174 21956454305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2439606034 ↔ P 21956454305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2439606034 ≠ iter k 21956454305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2068: u = 1187 + 2068*4096 = 8471715, B = 4879707922, arrivals 107/107. -/
theorem cell11_arrivals :
    iter 107 4879707922 = 1 ∧ iter 107 43917371297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4879707922 ↔ P 43917371297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 2717075. -/
theorem cell11_meet : iter 33 4879707922 = iter 33 43917371297 := by
  decide +kernel
/-- Cell 12 at j = 2068: u = 7331 + 2068*8192 = 16948387, B = 9762270994, arrivals 111/165. -/
theorem cell12_arrivals :
    iter 111 9762270994 = 1 ∧ iter 165 87860438945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9762270994 ↔ P 87860438945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 9762270994 = iter 164 87860438945 := by
  decide +kernel
/-- Cell 13 at j = 2068: u = 3235 + 2068*16384 = 33885347, B = 19517959954, arrivals 177/169. -/
theorem cell13_arrivals :
    iter 177 19517959954 = 1 ∧ iter 169 175661639585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19517959954 ↔ P 175661639585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 19517959954 = iter 176 175661639585 := by
  decide +kernel
/-- Cell 14 at j = 2068: u = 11427 + 2068*32768 = 67775651, B = 39038775058, arrivals 121/232. -/
theorem cell14_arrivals :
    iter 121 39038775058 = 1 ∧ iter 232 351348975521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39038775058 ↔ P 351348975521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39038775058 ≠ iter k 351348975521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2068: u = 27811 + 2068*131072 = 271084707, B = 156144791314, arrivals 169/199. -/
theorem cell16_arrivals :
    iter 169 156144791314 = 1 ∧ iter 199 1405303121825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156144791314 ↔ P 1405303121825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 198, value 2. -/
theorem cell16_meet : iter 198 156144791314 = iter 198 1405303121825 := by
  decide +kernel
/-- Cell 17 at j = 2068: u = 224419 + 2068*262144 = 542338211, B = 312386809618, arrivals 116/132. -/
theorem cell17_arrivals :
    iter 116 312386809618 = 1 ∧ iter 132 2811481286561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312386809618 ↔ P 2811481286561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 131, value 2. -/
theorem cell17_meet : iter 131 312386809618 = iter 131 2811481286561 := by
  decide +kernel
/-- Cell 18 at j = 2068: u = 93347 + 2068*524288 = 1084320931, B = 624568856338, arrivals 209/171. -/
theorem cell18_arrivals :
    iter 209 624568856338 = 1 ∧ iter 171 5621119707041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624568856338 ↔ P 5621119707041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 624568856338 = iter 208 5621119707041 := by
  decide +kernel
/-- Cell 28 at j = 2068: u = 409824419 + 2068*452984832 = 937182456995, B = 539817095229202, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 539817095229202 = 1 ∧ iter 176 4858353857062817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539817095229202 ↔ P 4858353857062817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 120, value 637616. -/
theorem cell28_meet : iter 120 539817095229202 = iter 120 4858353857062817 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2068: [0, 1, 3, 5, 8, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2382418 ≠ iter k 21441761 ∧
    iter k 4765330 ≠ iter k 42887969 ∧
    iter k 19065106 ≠ iter k 171585953 ∧
    iter k 76236562 ≠ iter k 686129057 ∧
    iter k 610119442 ≠ iter k 5491074977 ∧
    iter k 2439606034 ≠ iter k 21956454305 ∧
    iter k 39038775058 ≠ iter k 351348975521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2068
