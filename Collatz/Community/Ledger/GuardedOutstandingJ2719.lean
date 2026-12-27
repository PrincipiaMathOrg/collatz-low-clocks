set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2719.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2719, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2719 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2719.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2719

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










/-- Cell 0 at j = 2719: u = 0 + 2719*2 = 5438, B = 3132370, arrivals 117/136. -/
theorem cell0_arrivals :
    iter 117 3132370 = 1 ∧ iter 136 28191329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3132370 ↔ P 28191329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3132370 ≠ iter k 28191329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2719: u = 1 + 2719*4 = 10877, B = 6265234, arrivals 148/156. -/
theorem cell1_arrivals :
    iter 148 6265234 = 1 ∧ iter 156 56387105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6265234 ↔ P 56387105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6265234 = iter 155 56387105 := by
  decide +kernel
/-- Cell 2 at j = 2719: u = 7 + 2719*8 = 21759, B = 12533266, arrivals 76/92. -/
theorem cell2_arrivals :
    iter 76 12533266 = 1 ∧ iter 92 112799393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12533266 ↔ P 112799393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 2. -/
theorem cell2_meet : iter 91 12533266 = iter 91 112799393 := by
  decide +kernel
/-- Cell 3 at j = 2719: u = 11 + 2719*16 = 43515, B = 25064722, arrivals 120/77. -/
theorem cell3_arrivals :
    iter 120 25064722 = 1 ∧ iter 77 225582497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25064722 ↔ P 225582497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25064722 ≠ iter k 225582497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2719: u = 19 + 2719*32 = 87027, B = 50127634, arrivals 94/124. -/
theorem cell4_arrivals :
    iter 94 50127634 = 1 ∧ iter 124 451148705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50127634 ↔ P 451148705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 50127634 = iter 123 451148705 := by
  decide +kernel
/-- Cell 5 at j = 2719: u = 3 + 2719*64 = 174019, B = 100235026, arrivals 95/152. -/
theorem cell5_arrivals :
    iter 95 100235026 = 1 ∧ iter 152 902115233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100235026 ↔ P 902115233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100235026 ≠ iter k 902115233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2719: u = 99 + 2719*128 = 348131, B = 200523538, arrivals 264/61. -/
theorem cell6_arrivals :
    iter 264 200523538 = 1 ∧ iter 61 1804711841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200523538 ↔ P 1804711841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 200523538 ≠ iter k 1804711841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2719: u = 35 + 2719*256 = 696099, B = 400953106, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 400953106 = 1 ∧ iter 154 3608577953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400953106 ↔ P 3608577953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 90316316. -/
theorem cell7_meet : iter 18 400953106 = iter 18 3608577953 := by
  decide +kernel
/-- Cell 8 at j = 2719: u = 419 + 2719*512 = 1392547, B = 802107154, arrivals 128/98. -/
theorem cell8_arrivals :
    iter 128 802107154 = 1 ∧ iter 98 7218964385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802107154 ↔ P 7218964385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 127, value 2. -/
theorem cell8_meet : iter 127 802107154 = iter 127 7218964385 := by
  decide +kernel
/-- Cell 9 at j = 2719: u = 675 + 2719*1024 = 2784931, B = 1604120338, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1604120338 = 1 ∧ iter 129 14437083041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1604120338 ↔ P 14437083041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 763913. -/
theorem cell9_meet : iter 57 1604120338 = iter 57 14437083041 := by
  decide +kernel
/-- Cell 10 at j = 2719: u = 163 + 2719*2048 = 5568675, B = 3207556882, arrivals 176/165. -/
theorem cell10_arrivals :
    iter 176 3207556882 = 1 ∧ iter 165 28868011937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3207556882 ↔ P 28868011937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3207556882 ≠ iter k 28868011937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2719: u = 1187 + 2719*4096 = 11138211, B = 6415609618, arrivals 166/82. -/
theorem cell11_arrivals :
    iter 166 6415609618 = 1 ∧ iter 82 57740486561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6415609618 ↔ P 57740486561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 6415609618 = iter 165 57740486561 := by
  decide +kernel
/-- Cell 12 at j = 2719: u = 7331 + 2719*8192 = 22281379, B = 12834074386, arrivals 86/140. -/
theorem cell12_arrivals :
    iter 86 12834074386 = 1 ∧ iter 140 115506669473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12834074386 ↔ P 115506669473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 12834074386 = iter 139 115506669473 := by
  decide +kernel
/-- Cell 13 at j = 2719: u = 3235 + 2719*16384 = 44551331, B = 25661566738, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 25661566738 = 1 ∧ iter 187 230954100641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25661566738 ↔ P 230954100641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 17165729. -/
theorem cell13_meet : iter 47 25661566738 = iter 47 230954100641 := by
  decide +kernel
/-- Cell 14 at j = 2719: u = 11427 + 2719*32768 = 89107619, B = 51325988626, arrivals 161/199. -/
theorem cell14_arrivals :
    iter 161 51325988626 = 1 ∧ iter 199 461933897633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51325988626 ↔ P 461933897633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 51325988626 = iter 198 461933897633 := by
  decide +kernel
/-- Cell 16 at j = 2719: u = 27811 + 2719*131072 = 356412579, B = 205293645586, arrivals 193/136. -/
theorem cell16_arrivals :
    iter 193 205293645586 = 1 ∧ iter 136 1847642810273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205293645586 ↔ P 1847642810273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 205293645586 ≠ iter k 1847642810273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2719: u = 224419 + 2719*262144 = 712993955, B = 410684518162, arrivals 91/156. -/
theorem cell17_arrivals :
    iter 91 410684518162 = 1 ∧ iter 156 3696160663457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410684518162 ↔ P 3696160663457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 410684518162 ≠ iter k 3696160663457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2719: u = 93347 + 2719*524288 = 1425632419, B = 821164273426, arrivals 138/276. -/
theorem cell18_arrivals :
    iter 138 821164273426 = 1 ∧ iter 276 7390478460833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821164273426 ↔ P 7390478460833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 275, value 2. -/
theorem cell18_meet : iter 275 821164273426 = iter 275 7390478460833 := by
  decide +kernel
/-- Cell 28 at j = 2719: u = 409824419 + 2719*452984832 = 1232075582627, B = 709675535593234, arrivals 254/208. -/
theorem cell28_arrivals :
    iter 254 709675535593234 = 1 ∧ iter 208 6387079820339105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709675535593234 ↔ P 6387079820339105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 709675535593234 = iter 253 6387079820339105 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2719: [0, 3, 5, 6, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3132370 ≠ iter k 28191329 ∧
    iter k 25064722 ≠ iter k 225582497 ∧
    iter k 100235026 ≠ iter k 902115233 ∧
    iter k 200523538 ≠ iter k 1804711841 ∧
    iter k 3207556882 ≠ iter k 28868011937 ∧
    iter k 205293645586 ≠ iter k 1847642810273 ∧
    iter k 410684518162 ≠ iter k 3696160663457 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2719
