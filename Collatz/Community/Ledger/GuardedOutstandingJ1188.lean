set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1188.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1188, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1188 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1188.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1188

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










/-- Cell 0 at j = 1188: u = 0 + 1188*2 = 2376, B = 1368658, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 1368658 = 1 ∧ iter 92 12317921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1368658 ↔ P 12317921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 1739. -/
theorem cell0_meet : iter 54 1368658 = iter 54 12317921 := by
  decide +kernel
/-- Cell 1 at j = 1188: u = 1 + 1188*4 = 4753, B = 2737810, arrivals 112/126. -/
theorem cell1_arrivals :
    iter 112 2737810 = 1 ∧ iter 126 24640289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2737810 ↔ P 24640289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 2737810 = iter 125 24640289 := by
  decide +kernel
/-- Cell 2 at j = 1188: u = 7 + 1188*8 = 9511, B = 5478418, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 5478418 = 1 ∧ iter 113 49305761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5478418 ↔ P 49305761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 27, value 195230. -/
theorem cell2_meet : iter 27 5478418 = iter 27 49305761 := by
  decide +kernel
/-- Cell 3 at j = 1188: u = 11 + 1188*16 = 19019, B = 10955026, arrivals 128/152. -/
theorem cell3_arrivals :
    iter 128 10955026 = 1 ∧ iter 152 98595233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10955026 ↔ P 98595233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 10955026 = iter 151 98595233 := by
  decide +kernel
/-- Cell 4 at j = 1188: u = 19 + 1188*32 = 38035, B = 21908242, arrivals 77/77. -/
theorem cell4_arrivals :
    iter 77 21908242 = 1 ∧ iter 77 197174177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21908242 ↔ P 197174177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 1233731. -/
theorem cell4_meet : iter 20 21908242 = iter 20 197174177 := by
  decide +kernel
/-- Cell 5 at j = 1188: u = 3 + 1188*64 = 76035, B = 43796242, arrivals 146/116. -/
theorem cell5_arrivals :
    iter 146 43796242 = 1 ∧ iter 116 394166177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43796242 ↔ P 394166177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 43796242 = iter 145 394166177 := by
  decide +kernel
/-- Cell 6 at j = 1188: u = 99 + 1188*128 = 152163, B = 87645970, arrivals 136/98. -/
theorem cell6_arrivals :
    iter 136 87645970 = 1 ∧ iter 98 788813729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87645970 ↔ P 788813729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 87645970 = iter 135 788813729 := by
  decide +kernel
/-- Cell 7 at j = 1188: u = 35 + 1188*256 = 304163, B = 175197970, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 175197970 = 1 ∧ iter 118 1576781729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175197970 ↔ P 1576781729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17539580. -/
theorem cell7_meet : iter 16 175197970 = iter 16 1576781729 := by
  decide +kernel
/-- Cell 8 at j = 1188: u = 419 + 1188*512 = 608675, B = 350596882, arrivals 195/119. -/
theorem cell8_arrivals :
    iter 195 350596882 = 1 ∧ iter 119 3155371937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350596882 ↔ P 3155371937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 194, value 2. -/
theorem cell8_meet : iter 194 350596882 = iter 194 3155371937 := by
  decide +kernel
/-- Cell 9 at j = 1188: u = 675 + 1188*1024 = 1217187, B = 701099794, arrivals 120/196. -/
theorem cell9_arrivals :
    iter 120 701099794 = 1 ∧ iter 196 6309898145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701099794 ↔ P 6309898145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 195, value 2. -/
theorem cell9_meet : iter 195 701099794 = iter 195 6309898145 := by
  decide +kernel
/-- Cell 10 at j = 1188: u = 163 + 1188*2048 = 2433187, B = 1401515794, arrivals 102/121. -/
theorem cell10_arrivals :
    iter 102 1401515794 = 1 ∧ iter 121 12613642145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1401515794 ↔ P 12613642145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1401515794 ≠ iter k 12613642145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1188: u = 1187 + 1188*4096 = 4867235, B = 2803527442, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 2803527442 = 1 ∧ iter 122 25231746977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2803527442 ↔ P 25231746977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 44402762. -/
theorem cell11_meet : iter 25 2803527442 = iter 25 25231746977 := by
  decide +kernel
/-- Cell 12 at j = 1188: u = 7331 + 1188*8192 = 9739427, B = 5609910034, arrivals 123/153. -/
theorem cell12_arrivals :
    iter 123 5609910034 = 1 ∧ iter 153 50489190305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5609910034 ↔ P 50489190305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 5609910034 = iter 152 50489190305 := by
  decide +kernel
/-- Cell 13 at j = 1188: u = 3235 + 1188*16384 = 19467427, B = 11213238034, arrivals 162/227. -/
theorem cell13_arrivals :
    iter 162 11213238034 = 1 ∧ iter 227 100919142305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11213238034 ↔ P 100919142305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11213238034 ≠ iter k 100919142305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1188: u = 11427 + 1188*32768 = 38939811, B = 22429331218, arrivals 125/228. -/
theorem cell14_arrivals :
    iter 125 22429331218 = 1 ∧ iter 228 201863980961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22429331218 ↔ P 201863980961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22429331218 ≠ iter k 201863980961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1188: u = 27811 + 1188*131072 = 155741347, B = 89707015954, arrivals 165/141. -/
theorem cell16_arrivals :
    iter 165 89707015954 = 1 ∧ iter 141 807363143585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89707015954 ↔ P 807363143585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 89707015954 = iter 164 807363143585 := by
  decide +kernel
/-- Cell 17 at j = 1188: u = 224419 + 1188*262144 = 311651491, B = 179511258898, arrivals 166/142. -/
theorem cell17_arrivals :
    iter 166 179511258898 = 1 ∧ iter 142 1615601330081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179511258898 ↔ P 1615601330081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 179511258898 = iter 165 1615601330081 := by
  decide +kernel
/-- Cell 18 at j = 1188: u = 93347 + 1188*524288 = 622947491, B = 358817754898, arrivals 213/213. -/
theorem cell18_arrivals :
    iter 213 358817754898 = 1 ∧ iter 213 3229359794081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358817754898 ↔ P 3229359794081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 42143969. -/
theorem cell18_meet : iter 40 358817754898 = iter 40 3229359794081 := by
  decide +kernel
/-- Cell 28 at j = 1188: u = 409824419 + 1188*452984832 = 538555804835, B = 310208143585042, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 310208143585042 = 1 ∧ iter 164 2791873292265377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310208143585042 ↔ P 2791873292265377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 106, value 101666. -/
theorem cell28_meet : iter 106 310208143585042 = iter 106 2791873292265377 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1188: [10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1401515794 ≠ iter k 12613642145 ∧
    iter k 11213238034 ≠ iter k 100919142305 ∧
    iter k 22429331218 ≠ iter k 201863980961 :=
  ⟨cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1188
