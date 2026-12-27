set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3183.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3183, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3183 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3183.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3183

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










/-- Cell 0 at j = 3183: u = 0 + 3183*2 = 6366, B = 3666898, arrivals 125/163. -/
theorem cell0_arrivals :
    iter 125 3666898 = 1 ∧ iter 163 33002081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3666898 ↔ P 33002081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3666898 = iter 162 33002081 := by
  decide +kernel
/-- Cell 1 at j = 3183: u = 1 + 3183*4 = 12733, B = 7334290, arrivals 69/142. -/
theorem cell1_arrivals :
    iter 69 7334290 = 1 ∧ iter 142 66008609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7334290 ↔ P 66008609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7334290 ≠ iter k 66008609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3183: u = 7 + 3183*8 = 25471, B = 14671378, arrivals 154/116. -/
theorem cell2_arrivals :
    iter 154 14671378 = 1 ∧ iter 116 132042401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14671378 ↔ P 132042401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14671378 = iter 153 132042401 := by
  decide +kernel
/-- Cell 3 at j = 3183: u = 11 + 3183*16 = 50939, B = 29340946, arrivals 98/155. -/
theorem cell3_arrivals :
    iter 98 29340946 = 1 ∧ iter 155 264068513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29340946 ↔ P 264068513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29340946 ≠ iter k 264068513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3183: u = 19 + 3183*32 = 101875, B = 58680082, arrivals 80/164. -/
theorem cell4_arrivals :
    iter 80 58680082 = 1 ∧ iter 164 528120737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58680082 ↔ P 528120737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 58680082 = iter 163 528120737 := by
  decide +kernel
/-- Cell 5 at j = 3183: u = 3 + 3183*64 = 203715, B = 117339922, arrivals 130/203. -/
theorem cell5_arrivals :
    iter 130 117339922 = 1 ∧ iter 203 1056059297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117339922 ↔ P 1056059297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117339922 ≠ iter k 1056059297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3183: u = 99 + 3183*128 = 407523, B = 234733330, arrivals 169/158. -/
theorem cell6_arrivals :
    iter 169 234733330 = 1 ∧ iter 158 2112599969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234733330 ↔ P 2112599969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 234733330 ≠ iter k 2112599969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3183: u = 35 + 3183*256 = 814883, B = 469372690, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 469372690 = 1 ∧ iter 121 4224354209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469372690 ↔ P 4224354209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 105728105. -/
theorem cell7_meet : iter 18 469372690 = iter 18 4224354209 := by
  decide +kernel
/-- Cell 8 at j = 3183: u = 419 + 3183*512 = 1630115, B = 938946322, arrivals 160/122. -/
theorem cell8_arrivals :
    iter 160 938946322 = 1 ∧ iter 122 8450516897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938946322 ↔ P 8450516897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 938946322 = iter 159 8450516897 := by
  decide +kernel
/-- Cell 9 at j = 3183: u = 675 + 3183*1024 = 3260067, B = 1877798674, arrivals 123/150. -/
theorem cell9_arrivals :
    iter 123 1877798674 = 1 ∧ iter 150 16900188065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1877798674 ↔ P 16900188065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1877798674 ≠ iter k 16900188065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3183: u = 163 + 3183*2048 = 6518947, B = 3754913554, arrivals 143/124. -/
theorem cell10_arrivals :
    iter 143 3754913554 = 1 ∧ iter 124 33794221985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3754913554 ↔ P 33794221985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3754913554 ≠ iter k 33794221985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3183: u = 1187 + 3183*4096 = 13038755, B = 7510322962, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 7510322962 = 1 ∧ iter 152 67592906657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7510322962 ↔ P 67592906657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 1984736. -/
theorem cell11_meet : iter 42 7510322962 = iter 42 67592906657 := by
  decide +kernel
/-- Cell 12 at j = 3183: u = 7331 + 3183*8192 = 26082467, B = 15023501074, arrivals 164/164. -/
theorem cell12_arrivals :
    iter 164 15023501074 = 1 ∧ iter 164 135211509665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15023501074 ↔ P 135211509665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 3494. -/
theorem cell12_meet : iter 68 15023501074 = iter 68 135211509665 := by
  decide +kernel
/-- Cell 13 at j = 3183: u = 3235 + 3183*16384 = 52153507, B = 30040420114, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 30040420114 = 1 ∧ iter 127 270363781025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30040420114 ↔ P 270363781025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 15877424. -/
theorem cell13_meet : iter 41 30040420114 = iter 41 270363781025 := by
  decide +kernel
/-- Cell 14 at j = 3183: u = 11427 + 3183*32768 = 104311971, B = 60083695378, arrivals 155/315. -/
theorem cell14_arrivals :
    iter 155 60083695378 = 1 ∧ iter 315 540753258401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60083695378 ↔ P 540753258401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 314, value 2. -/
theorem cell14_meet : iter 314 60083695378 = iter 314 540753258401 := by
  decide +kernel
/-- Cell 16 at j = 3183: u = 27811 + 3183*131072 = 417229987, B = 240324472594, arrivals 92/92. -/
theorem cell16_arrivals :
    iter 92 240324472594 = 1 ∧ iter 92 2162920253345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240324472594 ↔ P 2162920253345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 63509987. -/
theorem cell16_meet : iter 42 240324472594 = iter 42 2162920253345 := by
  decide +kernel
/-- Cell 17 at j = 3183: u = 224419 + 3183*262144 = 834628771, B = 480746172178, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 480746172178 = 1 ∧ iter 158 4326715549601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480746172178 ↔ P 4326715549601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 15880709. -/
theorem cell17_meet : iter 45 480746172178 = iter 45 4326715549601 := by
  decide +kernel
/-- Cell 18 at j = 3183: u = 93347 + 3183*524288 = 1668902051, B = 961287581458, arrivals 151/132. -/
theorem cell18_arrivals :
    iter 151 961287581458 = 1 ∧ iter 132 8651588233121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961287581458 ↔ P 8651588233121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 961287581458 ≠ iter k 8651588233121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3183: u = 409824419 + 3183*452984832 = 1442260544675, B = 830742073732882, arrivals 175/221. -/
theorem cell28_arrivals :
    iter 175 830742073732882 = 1 ∧ iter 221 7476678663595937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830742073732882 ↔ P 7476678663595937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 830742073732882 = iter 220 7476678663595937 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3183: [1, 3, 5, 6, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7334290 ≠ iter k 66008609 ∧
    iter k 29340946 ≠ iter k 264068513 ∧
    iter k 117339922 ≠ iter k 1056059297 ∧
    iter k 234733330 ≠ iter k 2112599969 ∧
    iter k 1877798674 ≠ iter k 16900188065 ∧
    iter k 3754913554 ≠ iter k 33794221985 ∧
    iter k 961287581458 ≠ iter k 8651588233121 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3183
