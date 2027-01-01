set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3467.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3467, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3467 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3467.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3467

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










/-- Cell 0 at j = 3467: u = 0 + 3467*2 = 6934, B = 3994066, arrivals 79/114. -/
theorem cell0_arrivals :
    iter 79 3994066 = 1 ∧ iter 114 35946593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3994066 ↔ P 35946593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3994066 ≠ iter k 35946593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3467: u = 1 + 3467*4 = 13869, B = 7988626, arrivals 80/142. -/
theorem cell1_arrivals :
    iter 80 7988626 = 1 ∧ iter 142 71897633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7988626 ↔ P 71897633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 7988626 = iter 141 71897633 := by
  decide +kernel
/-- Cell 2 at j = 3467: u = 7 + 3467*8 = 27743, B = 15980050, arrivals 113/81. -/
theorem cell2_arrivals :
    iter 113 15980050 = 1 ∧ iter 81 143820449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15980050 ↔ P 143820449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 15980050 = iter 112 143820449 := by
  decide +kernel
/-- Cell 3 at j = 3467: u = 11 + 3467*16 = 55483, B = 31958290, arrivals 163/144. -/
theorem cell3_arrivals :
    iter 163 31958290 = 1 ∧ iter 144 287624609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31958290 ↔ P 287624609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31958290 ≠ iter k 287624609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3467: u = 19 + 3467*32 = 110963, B = 63914770, arrivals 145/134. -/
theorem cell4_arrivals :
    iter 145 63914770 = 1 ∧ iter 134 575232929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63914770 ↔ P 575232929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63914770 ≠ iter k 575232929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3467: u = 3 + 3467*64 = 221891, B = 127809298, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 127809298 = 1 ∧ iter 119 1150283681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127809298 ↔ P 1150283681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 11528831. -/
theorem cell5_meet : iter 32 127809298 = iter 32 1150283681 := by
  decide +kernel
/-- Cell 6 at j = 3467: u = 99 + 3467*128 = 443875, B = 255672082, arrivals 174/85. -/
theorem cell6_arrivals :
    iter 174 255672082 = 1 ∧ iter 85 2301048737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255672082 ↔ P 2301048737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 255672082 ≠ iter k 2301048737 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3467: u = 35 + 3467*256 = 887587, B = 511250194, arrivals 121/86. -/
theorem cell7_arrivals :
    iter 121 511250194 = 1 ∧ iter 86 4601251745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511250194 ↔ P 4601251745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 511250194 ≠ iter k 4601251745 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3467: u = 419 + 3467*512 = 1775523, B = 1022701330, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 1022701330 = 1 ∧ iter 149 9204311969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022701330 ↔ P 9204311969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 6074147. -/
theorem cell8_meet : iter 28 1022701330 = iter 28 9204311969 := by
  decide +kernel
/-- Cell 9 at j = 3467: u = 675 + 3467*1024 = 3550883, B = 2045308690, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 2045308690 = 1 ∧ iter 172 18407778209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2045308690 ↔ P 18407778209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 144299. -/
theorem cell9_meet : iter 55 2045308690 = iter 55 18407778209 := by
  decide +kernel
/-- Cell 10 at j = 3467: u = 163 + 3467*2048 = 7100579, B = 4089933586, arrivals 121/124. -/
theorem cell10_arrivals :
    iter 121 4089933586 = 1 ∧ iter 124 36809402273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4089933586 ↔ P 36809402273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4089933586 ≠ iter k 36809402273 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3467: u = 1187 + 3467*4096 = 14202019, B = 8180363026, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8180363026 = 1 ∧ iter 122 73623267233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8180363026 ↔ P 73623267233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 15372839. -/
theorem cell11_meet : iter 36 8180363026 = iter 36 73623267233 := by
  decide +kernel
/-- Cell 12 at j = 3467: u = 7331 + 3467*8192 = 28408995, B = 16363581202, arrivals 172/134. -/
theorem cell12_arrivals :
    iter 172 16363581202 = 1 ∧ iter 134 147272230817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16363581202 ↔ P 147272230817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 16363581202 = iter 171 147272230817 := by
  decide +kernel
/-- Cell 13 at j = 3467: u = 3235 + 3467*16384 = 56806563, B = 32720580370, arrivals 127/208. -/
theorem cell13_arrivals :
    iter 127 32720580370 = 1 ∧ iter 208 294485223329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32720580370 ↔ P 294485223329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32720580370 ≠ iter k 294485223329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3467: u = 11427 + 3467*32768 = 113618083, B = 65444015890, arrivals 174/93. -/
theorem cell14_arrivals :
    iter 174 65444015890 = 1 ∧ iter 93 588996143009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65444015890 ↔ P 588996143009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65444015890 ≠ iter k 588996143009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3467: u = 27811 + 3467*131072 = 454454435, B = 261765754642, arrivals 127/168. -/
theorem cell16_arrivals :
    iter 127 261765754642 = 1 ∧ iter 168 2355891791777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261765754642 ↔ P 2355891791777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 261765754642 ≠ iter k 2355891791777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3467: u = 224419 + 3467*262144 = 909077667, B = 523628736274, arrivals 139/169. -/
theorem cell17_arrivals :
    iter 139 523628736274 = 1 ∧ iter 169 4712658626465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523628736274 ↔ P 4712658626465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 523628736274 = iter 168 4712658626465 := by
  decide +kernel
/-- Cell 18 at j = 3467: u = 93347 + 3467*524288 = 1817799843, B = 1047052709650, arrivals 167/170. -/
theorem cell18_arrivals :
    iter 167 1047052709650 = 1 ∧ iter 170 9423474386849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047052709650 ↔ P 9423474386849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1047052709650 ≠ iter k 9423474386849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3467: u = 409824419 + 3467*452984832 = 1570908236963, B = 904843144490770, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 904843144490770 = 1 ∧ iter 175 8143588300416929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904843144490770 ↔ P 8143588300416929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 10639590455. -/
theorem cell28_meet : iter 56 904843144490770 = iter 56 8143588300416929 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3467: [0, 3, 4, 6, 7, 10, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3994066 ≠ iter k 35946593 ∧
    iter k 31958290 ≠ iter k 287624609 ∧
    iter k 63914770 ≠ iter k 575232929 ∧
    iter k 255672082 ≠ iter k 2301048737 ∧
    iter k 511250194 ≠ iter k 4601251745 ∧
    iter k 4089933586 ≠ iter k 36809402273 ∧
    iter k 32720580370 ≠ iter k 294485223329 ∧
    iter k 65444015890 ≠ iter k 588996143009 ∧
    iter k 261765754642 ≠ iter k 2355891791777 ∧
    iter k 1047052709650 ≠ iter k 9423474386849 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3467
