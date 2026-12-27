set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1184.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1184, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1184 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1184.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1184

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










/-- Cell 0 at j = 1184: u = 0 + 1184*2 = 2368, B = 1364050, arrivals 76/125. -/
theorem cell0_arrivals :
    iter 76 1364050 = 1 ∧ iter 125 12276449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1364050 ↔ P 12276449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1364050 ≠ iter k 12276449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1184: u = 1 + 1184*4 = 4737, B = 2728594, arrivals 66/112. -/
theorem cell1_arrivals :
    iter 66 2728594 = 1 ∧ iter 112 24557345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2728594 ↔ P 24557345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 2728594 = iter 111 24557345 := by
  decide +kernel
/-- Cell 2 at j = 1184: u = 7 + 1184*8 = 9479, B = 5459986, arrivals 151/151. -/
theorem cell2_arrivals :
    iter 151 5459986 = 1 ∧ iter 151 49139873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5459986 ↔ P 49139873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 23087. -/
theorem cell2_meet : iter 38 5459986 = iter 38 49139873 := by
  decide +kernel
/-- Cell 3 at j = 1184: u = 11 + 1184*16 = 18955, B = 10918162, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 10918162 = 1 ∧ iter 114 98263457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10918162 ↔ P 98263457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 60, value 157934. -/
theorem cell3_meet : iter 60 10918162 = iter 60 98263457 := by
  decide +kernel
/-- Cell 4 at j = 1184: u = 19 + 1184*32 = 37907, B = 21834514, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 21834514 = 1 ∧ iter 153 196510625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21834514 ↔ P 196510625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 77, value 587. -/
theorem cell4_meet : iter 77 21834514 = iter 77 196510625 := by
  decide +kernel
/-- Cell 5 at j = 1184: u = 3 + 1184*64 = 75779, B = 43648786, arrivals 200/116. -/
theorem cell5_arrivals :
    iter 200 43648786 = 1 ∧ iter 116 392839073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43648786 ↔ P 392839073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 43648786 = iter 199 392839073 := by
  decide +kernel
/-- Cell 6 at j = 1184: u = 99 + 1184*128 = 151651, B = 87351058, arrivals 82/136. -/
theorem cell6_arrivals :
    iter 82 87351058 = 1 ∧ iter 136 786159521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87351058 ↔ P 786159521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 87351058 = iter 135 786159521 := by
  decide +kernel
/-- Cell 7 at j = 1184: u = 35 + 1184*256 = 303139, B = 174608146, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 174608146 = 1 ∧ iter 118 1571473313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174608146 ↔ P 1571473313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17480531. -/
theorem cell7_meet : iter 16 174608146 = iter 16 1571473313 := by
  decide +kernel
/-- Cell 8 at j = 1184: u = 419 + 1184*512 = 606627, B = 349417234, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 349417234 = 1 ∧ iter 149 3144755105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349417234 ↔ P 3144755105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 26235884. -/
theorem cell8_meet : iter 18 349417234 = iter 18 3144755105 := by
  decide +kernel
/-- Cell 9 at j = 1184: u = 675 + 1184*1024 = 1213091, B = 698740498, arrivals 204/158. -/
theorem cell9_arrivals :
    iter 204 698740498 = 1 ∧ iter 158 6288664481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698740498 ↔ P 6288664481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 698740498 = iter 203 6288664481 := by
  decide +kernel
/-- Cell 10 at j = 1184: u = 163 + 1184*2048 = 2424995, B = 1396797202, arrivals 75/219. -/
theorem cell10_arrivals :
    iter 75 1396797202 = 1 ∧ iter 219 12571174817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1396797202 ↔ P 12571174817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 1396797202 = iter 218 12571174817 := by
  decide +kernel
/-- Cell 11 at j = 1184: u = 1187 + 1184*4096 = 4850851, B = 2794090258, arrivals 141/122. -/
theorem cell11_arrivals :
    iter 141 2794090258 = 1 ∧ iter 122 25146812321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2794090258 ↔ P 25146812321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2794090258 ≠ iter k 25146812321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1184: u = 7331 + 1184*8192 = 9706659, B = 5591035666, arrivals 161/188. -/
theorem cell12_arrivals :
    iter 161 5591035666 = 1 ∧ iter 188 50319320993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5591035666 ↔ P 50319320993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5591035666 ≠ iter k 50319320993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1184: u = 3235 + 1184*16384 = 19401891, B = 11175489298, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 11175489298 = 1 ∧ iter 170 100579403681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11175489298 ↔ P 100579403681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 21287918. -/
theorem cell13_meet : iter 55 11175489298 = iter 55 100579403681 := by
  decide +kernel
/-- Cell 14 at j = 1184: u = 11427 + 1184*32768 = 38808739, B = 22353833746, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 22353833746 = 1 ∧ iter 155 201184503713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22353833746 ↔ P 201184503713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 74681147. -/
theorem cell14_meet : iter 32 22353833746 = iter 32 201184503713 := by
  decide +kernel
/-- Cell 16 at j = 1184: u = 27811 + 1184*131072 = 155217059, B = 89405026066, arrivals 127/211. -/
theorem cell16_arrivals :
    iter 127 89405026066 = 1 ∧ iter 211 804645234593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89405026066 ↔ P 804645234593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 89405026066 = iter 210 804645234593 := by
  decide +kernel
/-- Cell 17 at j = 1184: u = 224419 + 1184*262144 = 310602915, B = 178907279122, arrivals 128/193. -/
theorem cell17_arrivals :
    iter 128 178907279122 = 1 ∧ iter 193 1610165512097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178907279122 ↔ P 1610165512097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 178907279122 ≠ iter k 1610165512097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1184: u = 93347 + 1184*524288 = 620850339, B = 357609795346, arrivals 94/121. -/
theorem cell18_arrivals :
    iter 94 357609795346 = 1 ∧ iter 121 3218488158113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357609795346 ↔ P 3218488158113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 357609795346 ≠ iter k 3218488158113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1184: u = 409824419 + 1184*452984832 = 536743865507, B = 309164466532114, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 309164466532114 = 1 ∧ iter 218 2782480198789025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309164466532114 ↔ P 2782480198789025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 68936206457. -/
theorem cell28_meet : iter 47 309164466532114 = iter 47 2782480198789025 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1184: [0, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1364050 ≠ iter k 12276449 ∧
    iter k 2794090258 ≠ iter k 25146812321 ∧
    iter k 5591035666 ≠ iter k 50319320993 ∧
    iter k 178907279122 ≠ iter k 1610165512097 ∧
    iter k 357609795346 ≠ iter k 3218488158113 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1184
