set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2123.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2123, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2123 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2123.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2123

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










/-- Cell 0 at j = 2123: u = 0 + 2123*2 = 4246, B = 2445778, arrivals 96/134. -/
theorem cell0_arrivals :
    iter 96 2445778 = 1 ∧ iter 134 22012001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2445778 ↔ P 22012001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 2445778 = iter 133 22012001 := by
  decide +kernel
/-- Cell 1 at j = 2123: u = 1 + 2123*4 = 8493, B = 4892050, arrivals 135/116. -/
theorem cell1_arrivals :
    iter 135 4892050 = 1 ∧ iter 116 44028449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4892050 ↔ P 44028449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4892050 ≠ iter k 44028449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2123: u = 7 + 2123*8 = 16991, B = 9786898, arrivals 117/120. -/
theorem cell2_arrivals :
    iter 117 9786898 = 1 ∧ iter 120 88082081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9786898 ↔ P 88082081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9786898 ≠ iter k 88082081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2123: u = 11 + 2123*16 = 33979, B = 19571986, arrivals 137/175. -/
theorem cell3_arrivals :
    iter 137 19571986 = 1 ∧ iter 175 176147873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19571986 ↔ P 176147873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 19571986 = iter 174 176147873 := by
  decide +kernel
/-- Cell 4 at j = 2123: u = 19 + 2123*32 = 67955, B = 39142162, arrivals 119/100. -/
theorem cell4_arrivals :
    iter 119 39142162 = 1 ∧ iter 100 352279457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39142162 ↔ P 352279457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39142162 ≠ iter k 352279457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2123: u = 3 + 2123*64 = 135875, B = 78264082, arrivals 120/120. -/
theorem cell5_arrivals :
    iter 120 78264082 = 1 ∧ iter 120 704376737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78264082 ↔ P 704376737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 5578022. -/
theorem cell5_meet : iter 26 78264082 = iter 26 704376737 := by
  decide +kernel
/-- Cell 6 at j = 2123: u = 99 + 2123*128 = 271843, B = 156581650, arrivals 197/124. -/
theorem cell6_arrivals :
    iter 197 156581650 = 1 ∧ iter 124 1409234849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156581650 ↔ P 1409234849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 156581650 ≠ iter k 1409234849 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2123: u = 35 + 2123*256 = 543523, B = 313069330, arrivals 133/122. -/
theorem cell7_arrivals :
    iter 133 313069330 = 1 ∧ iter 122 2817623969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313069330 ↔ P 2817623969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 313069330 ≠ iter k 2817623969 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2123: u = 419 + 2123*512 = 1087395, B = 626339602, arrivals 104/161. -/
theorem cell8_arrivals :
    iter 104 626339602 = 1 ∧ iter 161 5637056417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626339602 ↔ P 5637056417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 626339602 ≠ iter k 5637056417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2123: u = 675 + 2123*1024 = 2174627, B = 1252585234, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 1252585234 = 1 ∧ iter 143 11273267105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1252585234 ↔ P 11273267105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 2789813. -/
theorem cell9_meet : iter 31 1252585234 = iter 31 11273267105 := by
  decide +kernel
/-- Cell 10 at j = 2123: u = 163 + 2123*2048 = 4348067, B = 2504486674, arrivals 125/125. -/
theorem cell10_arrivals :
    iter 125 2504486674 = 1 ∧ iter 125 22540380065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2504486674 ↔ P 22540380065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 106, value 200. -/
theorem cell10_meet : iter 106 2504486674 = iter 106 22540380065 := by
  decide +kernel
/-- Cell 11 at j = 2123: u = 1187 + 2123*4096 = 8696995, B = 5009469202, arrivals 237/237. -/
theorem cell11_arrivals :
    iter 237 5009469202 = 1 ∧ iter 237 45085222817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5009469202 ↔ P 45085222817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 80, value 453404. -/
theorem cell11_meet : iter 80 5009469202 = iter 80 45085222817 := by
  decide +kernel
/-- Cell 12 at j = 2123: u = 7331 + 2123*8192 = 17398947, B = 10021793554, arrivals 130/108. -/
theorem cell12_arrivals :
    iter 130 10021793554 = 1 ∧ iter 108 90196141985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10021793554 ↔ P 90196141985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 129, value 2. -/
theorem cell12_meet : iter 129 10021793554 = iter 129 90196141985 := by
  decide +kernel
/-- Cell 13 at j = 2123: u = 3235 + 2123*16384 = 34786467, B = 20037005074, arrivals 147/239. -/
theorem cell13_arrivals :
    iter 147 20037005074 = 1 ∧ iter 239 180333045665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20037005074 ↔ P 180333045665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 238, value 2. -/
theorem cell13_meet : iter 238 20037005074 = iter 238 180333045665 := by
  decide +kernel
/-- Cell 14 at j = 2123: u = 11427 + 2123*32768 = 69577891, B = 40076865298, arrivals 129/213. -/
theorem cell14_arrivals :
    iter 129 40076865298 = 1 ∧ iter 213 360691787681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40076865298 ↔ P 360691787681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 40076865298 = iter 212 360691787681 := by
  decide +kernel
/-- Cell 16 at j = 2123: u = 27811 + 2123*131072 = 278293667, B = 160297152274, arrivals 169/150. -/
theorem cell16_arrivals :
    iter 169 160297152274 = 1 ∧ iter 150 1442674370465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160297152274 ↔ P 1442674370465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 160297152274 ≠ iter k 1442674370465 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2123: u = 224419 + 2123*262144 = 556756131, B = 320691531538, arrivals 216/146. -/
theorem cell17_arrivals :
    iter 216 320691531538 = 1 ∧ iter 146 2886223783841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320691531538 ↔ P 2886223783841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 320691531538 = iter 215 2886223783841 := by
  decide +kernel
/-- Cell 18 at j = 2123: u = 93347 + 2123*524288 = 1113156771, B = 641178300178, arrivals 152/274. -/
theorem cell18_arrivals :
    iter 152 641178300178 = 1 ∧ iter 274 5770604701601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641178300178 ↔ P 5770604701601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 273, value 2. -/
theorem cell18_meet : iter 273 641178300178 = iter 273 5770604701601 := by
  decide +kernel
/-- Cell 28 at j = 2123: u = 409824419 + 2123*452984832 = 962096622755, B = 554167654706962, arrivals 138/241. -/
theorem cell28_arrivals :
    iter 138 554167654706962 = 1 ∧ iter 241 4987508892362657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554167654706962 ↔ P 4987508892362657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 554167654706962 ≠ iter k 4987508892362657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2123: [1, 2, 4, 6, 7, 8, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4892050 ≠ iter k 44028449 ∧
    iter k 9786898 ≠ iter k 88082081 ∧
    iter k 39142162 ≠ iter k 352279457 ∧
    iter k 156581650 ≠ iter k 1409234849 ∧
    iter k 313069330 ≠ iter k 2817623969 ∧
    iter k 626339602 ≠ iter k 5637056417 ∧
    iter k 160297152274 ≠ iter k 1442674370465 ∧
    iter k 554167654706962 ≠ iter k 4987508892362657 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2123
