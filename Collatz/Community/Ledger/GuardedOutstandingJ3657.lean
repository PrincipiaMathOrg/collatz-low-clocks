set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3657.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3657, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3657 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3657.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3657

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










/-- Cell 0 at j = 3657: u = 0 + 3657*2 = 7314, B = 4212946, arrivals 103/157. -/
theorem cell0_arrivals :
    iter 103 4212946 = 1 ∧ iter 157 37916513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4212946 ↔ P 37916513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4212946 = iter 156 37916513 := by
  decide +kernel
/-- Cell 1 at j = 3657: u = 1 + 3657*4 = 14629, B = 8426386, arrivals 123/177. -/
theorem cell1_arrivals :
    iter 123 8426386 = 1 ∧ iter 177 75837473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8426386 ↔ P 75837473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8426386 = iter 176 75837473 := by
  decide +kernel
/-- Cell 2 at j = 3657: u = 7 + 3657*8 = 29263, B = 16855570, arrivals 89/89. -/
theorem cell2_arrivals :
    iter 89 16855570 = 1 ∧ iter 89 151700129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16855570 ↔ P 151700129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 71, value 1073. -/
theorem cell2_meet : iter 71 16855570 = iter 71 151700129 := by
  decide +kernel
/-- Cell 3 at j = 3657: u = 11 + 3657*16 = 58523, B = 33709330, arrivals 179/179. -/
theorem cell3_arrivals :
    iter 179 33709330 = 1 ∧ iter 179 303383969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33709330 ↔ P 303383969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 91, value 3260. -/
theorem cell3_meet : iter 91 33709330 = iter 91 303383969 := by
  decide +kernel
/-- Cell 4 at j = 3657: u = 19 + 3657*32 = 117043, B = 67416850, arrivals 175/107. -/
theorem cell4_arrivals :
    iter 175 67416850 = 1 ∧ iter 107 606751649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67416850 ↔ P 606751649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 67416850 = iter 174 606751649 := by
  decide +kernel
/-- Cell 5 at j = 3657: u = 3 + 3657*64 = 234051, B = 134813458, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 134813458 = 1 ∧ iter 143 1213321121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134813458 ↔ P 1213321121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 115300766. -/
theorem cell5_meet : iter 24 134813458 = iter 24 1213321121 := by
  decide +kernel
/-- Cell 6 at j = 3657: u = 99 + 3657*128 = 468195, B = 269680402, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 269680402 = 1 ∧ iter 182 2427123617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269680402 ↔ P 2427123617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 45559955. -/
theorem cell6_meet : iter 20 269680402 = iter 20 2427123617 := by
  decide +kernel
/-- Cell 7 at j = 3657: u = 35 + 3657*256 = 936227, B = 539266834, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 539266834 = 1 ∧ iter 129 4853401505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539266834 ↔ P 4853401505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 80981363. -/
theorem cell7_meet : iter 17 539266834 = iter 17 4853401505 := by
  decide +kernel
/-- Cell 8 at j = 3657: u = 419 + 3657*512 = 1872803, B = 1078734610, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1078734610 = 1 ∧ iter 111 9708611489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078734610 ↔ P 9708611489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 60747338. -/
theorem cell8_meet : iter 20 1078734610 = iter 20 9708611489 := by
  decide +kernel
/-- Cell 9 at j = 3657: u = 675 + 3657*1024 = 3745443, B = 2157375250, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 2157375250 = 1 ∧ iter 112 19416377249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2157375250 ↔ P 19416377249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 60744692. -/
theorem cell9_meet : iter 21 2157375250 = iter 21 19416377249 := by
  decide +kernel
/-- Cell 10 at j = 3657: u = 163 + 3657*2048 = 7489699, B = 4314066706, arrivals 113/167. -/
theorem cell10_arrivals :
    iter 113 4314066706 = 1 ∧ iter 167 38826600353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4314066706 ↔ P 38826600353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4314066706 = iter 166 38826600353 := by
  decide +kernel
/-- Cell 11 at j = 3657: u = 1187 + 3657*4096 = 14980259, B = 8628629266, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8628629266 = 1 ∧ iter 187 77657663393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8628629266 ↔ P 77657663393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 4560536. -/
theorem cell11_meet : iter 41 8628629266 = iter 41 77657663393 := by
  decide +kernel
/-- Cell 12 at j = 3657: u = 7331 + 3657*8192 = 29965475, B = 17260113682, arrivals 115/199. -/
theorem cell12_arrivals :
    iter 115 17260113682 = 1 ∧ iter 199 155341023137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17260113682 ↔ P 155341023137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 17260113682 = iter 198 155341023137 := by
  decide +kernel
/-- Cell 13 at j = 3657: u = 3235 + 3657*16384 = 59919523, B = 34513645330, arrivals 135/170. -/
theorem cell13_arrivals :
    iter 135 34513645330 = 1 ∧ iter 170 310622807969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34513645330 ↔ P 310622807969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34513645330 ≠ iter k 310622807969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3657: u = 11427 + 3657*32768 = 119844003, B = 69030145810, arrivals 377/133. -/
theorem cell14_arrivals :
    iter 377 69030145810 = 1 ∧ iter 133 621271312289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69030145810 ↔ P 621271312289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 376, value 2. -/
theorem cell14_meet : iter 376 69030145810 = iter 376 621271312289 := by
  decide +kernel
/-- Cell 16 at j = 3657: u = 27811 + 3657*131072 = 479358115, B = 276110274322, arrivals 103/135. -/
theorem cell16_arrivals :
    iter 103 276110274322 = 1 ∧ iter 135 2484992468897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276110274322 ↔ P 2484992468897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 2. -/
theorem cell16_meet : iter 134 276110274322 = iter 134 2484992468897 := by
  decide +kernel
/-- Cell 17 at j = 3657: u = 224419 + 3657*262144 = 958885027, B = 552317775634, arrivals 193/174. -/
theorem cell17_arrivals :
    iter 193 552317775634 = 1 ∧ iter 174 4970859980705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552317775634 ↔ P 4970859980705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 552317775634 ≠ iter k 4970859980705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3657: u = 93347 + 3657*524288 = 1917414563, B = 1104430788370, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1104430788370 = 1 ∧ iter 175 9939877095329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104430788370 ↔ P 9939877095329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 141, value 8930. -/
theorem cell18_meet : iter 141 1104430788370 = iter 141 9939877095329 := by
  decide +kernel
/-- Cell 28 at j = 3657: u = 409824419 + 3657*452984832 = 1656975355043, B = 954417804504850, arrivals 226/302. -/
theorem cell28_arrivals :
    iter 226 954417804504850 = 1 ∧ iter 302 8589760240543649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954417804504850 ↔ P 8589760240543649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 301, value 2. -/
theorem cell28_meet : iter 301 954417804504850 = iter 301 8589760240543649 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3657: [13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34513645330 ≠ iter k 310622807969 ∧
    iter k 552317775634 ≠ iter k 4970859980705 :=
  ⟨cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3657
