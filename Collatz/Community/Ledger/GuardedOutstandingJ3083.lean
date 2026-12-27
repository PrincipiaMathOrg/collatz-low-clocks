set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3083.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3083, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3083 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3083.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3083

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










/-- Cell 0 at j = 3083: u = 0 + 3083*2 = 6166, B = 3551698, arrivals 171/190. -/
theorem cell0_arrivals :
    iter 171 3551698 = 1 ∧ iter 190 31965281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3551698 ↔ P 31965281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3551698 ≠ iter k 31965281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3083: u = 1 + 3083*4 = 12333, B = 7103890, arrivals 126/83. -/
theorem cell1_arrivals :
    iter 126 7103890 = 1 ∧ iter 83 63935009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7103890 ↔ P 63935009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7103890 ≠ iter k 63935009 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3083: u = 7 + 3083*8 = 24671, B = 14210578, arrivals 200/100. -/
theorem cell2_arrivals :
    iter 200 14210578 = 1 ∧ iter 100 127895201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14210578 ↔ P 127895201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 199, value 2. -/
theorem cell2_meet : iter 199 14210578 = iter 199 127895201 := by
  decide +kernel
/-- Cell 3 at j = 3083: u = 11 + 3083*16 = 49339, B = 28419346, arrivals 101/128. -/
theorem cell3_arrivals :
    iter 101 28419346 = 1 ∧ iter 128 255774113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28419346 ↔ P 255774113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28419346 ≠ iter k 255774113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3083: u = 19 + 3083*32 = 98675, B = 56836882, arrivals 129/102. -/
theorem cell4_arrivals :
    iter 129 56836882 = 1 ∧ iter 102 511531937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56836882 ↔ P 511531937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56836882 ≠ iter k 511531937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3083: u = 3 + 3083*64 = 197315, B = 113653522, arrivals 195/149. -/
theorem cell5_arrivals :
    iter 195 113653522 = 1 ∧ iter 149 1022881697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113653522 ↔ P 1022881697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 113653522 = iter 194 1022881697 := by
  decide +kernel
/-- Cell 6 at j = 3083: u = 99 + 3083*128 = 394723, B = 227360530, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 227360530 = 1 ∧ iter 150 2046244769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227360530 ↔ P 2046244769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 15381515. -/
theorem cell6_meet : iter 34 227360530 = iter 34 2046244769 := by
  decide +kernel
/-- Cell 7 at j = 3083: u = 35 + 3083*256 = 789283, B = 454627090, arrivals 262/178. -/
theorem cell7_arrivals :
    iter 262 454627090 = 1 ∧ iter 178 4091643809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454627090 ↔ P 4091643809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 261, value 2. -/
theorem cell7_meet : iter 261 454627090 = iter 261 4091643809 := by
  decide +kernel
/-- Cell 8 at j = 3083: u = 419 + 3083*512 = 1578915, B = 909455122, arrivals 125/152. -/
theorem cell8_arrivals :
    iter 125 909455122 = 1 ∧ iter 152 8185096097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909455122 ↔ P 8185096097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 909455122 ≠ iter k 8185096097 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3083: u = 675 + 3083*1024 = 3157667, B = 1818816274, arrivals 142/161. -/
theorem cell9_arrivals :
    iter 142 1818816274 = 1 ∧ iter 161 16369346465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1818816274 ↔ P 16369346465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1818816274 ≠ iter k 16369346465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3083: u = 163 + 3083*2048 = 6314147, B = 3636948754, arrivals 92/154. -/
theorem cell10_arrivals :
    iter 92 3636948754 = 1 ∧ iter 154 32732538785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3636948754 ↔ P 32732538785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3636948754 = iter 153 32732538785 := by
  decide +kernel
/-- Cell 11 at j = 3083: u = 1187 + 3083*4096 = 12629155, B = 7274393362, arrivals 209/182. -/
theorem cell11_arrivals :
    iter 209 7274393362 = 1 ∧ iter 182 65469540257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7274393362 ↔ P 65469540257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7274393362 ≠ iter k 65469540257 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3083: u = 7331 + 3083*8192 = 25263267, B = 14551641874, arrivals 110/110. -/
theorem cell12_arrivals :
    iter 110 14551641874 = 1 ∧ iter 110 130964776865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14551641874 ↔ P 130964776865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 91361. -/
theorem cell12_meet : iter 68 14551641874 = iter 68 130964776865 := by
  decide +kernel
/-- Cell 13 at j = 3083: u = 3235 + 3083*16384 = 50515107, B = 29096701714, arrivals 184/268. -/
theorem cell13_arrivals :
    iter 184 29096701714 = 1 ∧ iter 268 261870315425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29096701714 ↔ P 261870315425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 267, value 2. -/
theorem cell13_meet : iter 267 29096701714 = iter 267 261870315425 := by
  decide +kernel
/-- Cell 14 at j = 3083: u = 11427 + 3083*32768 = 101035171, B = 58196258578, arrivals 131/166. -/
theorem cell14_arrivals :
    iter 131 58196258578 = 1 ∧ iter 166 523766327201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58196258578 ↔ P 523766327201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58196258578 ≠ iter k 523766327201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3083: u = 27811 + 3083*131072 = 404122787, B = 232774725394, arrivals 271/114. -/
theorem cell16_arrivals :
    iter 271 232774725394 = 1 ∧ iter 114 2094972528545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232774725394 ↔ P 2094972528545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 232774725394 ≠ iter k 2094972528545 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3083: u = 224419 + 3083*262144 = 808414371, B = 465646677778, arrivals 134/272. -/
theorem cell17_arrivals :
    iter 134 465646677778 = 1 ∧ iter 272 4190820100001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465646677778 ↔ P 4190820100001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 271, value 2. -/
theorem cell17_meet : iter 271 465646677778 = iter 271 4190820100001 := by
  decide +kernel
/-- Cell 18 at j = 3083: u = 93347 + 3083*524288 = 1616473251, B = 931088592658, arrivals 162/116. -/
theorem cell18_arrivals :
    iter 162 931088592658 = 1 ∧ iter 116 8379797333921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931088592658 ↔ P 8379797333921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 931088592658 = iter 161 8379797333921 := by
  decide +kernel
/-- Cell 28 at j = 3083: u = 409824419 + 3083*452984832 = 1396962061475, B = 804650147409682, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 804650147409682 = 1 ∧ iter 213 7241851326687137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804650147409682 ↔ P 7241851326687137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 212643012845. -/
theorem cell28_meet : iter 42 804650147409682 = iter 42 7241851326687137 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3083: [0, 1, 3, 4, 8, 9, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3551698 ≠ iter k 31965281 ∧
    iter k 7103890 ≠ iter k 63935009 ∧
    iter k 28419346 ≠ iter k 255774113 ∧
    iter k 56836882 ≠ iter k 511531937 ∧
    iter k 909455122 ≠ iter k 8185096097 ∧
    iter k 1818816274 ≠ iter k 16369346465 ∧
    iter k 7274393362 ≠ iter k 65469540257 ∧
    iter k 58196258578 ≠ iter k 523766327201 ∧
    iter k 232774725394 ≠ iter k 2094972528545 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3083
