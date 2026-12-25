set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1761.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1761, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1761 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1761.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1761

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










/-- Cell 0 at j = 1761: u = 0 + 1761*2 = 3522, B = 2028754, arrivals 148/175. -/
theorem cell0_arrivals :
    iter 148 2028754 = 1 ∧ iter 175 18258785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2028754 ↔ P 18258785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2028754 ≠ iter k 18258785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1761: u = 1 + 1761*4 = 7045, B = 4058002, arrivals 46/149. -/
theorem cell1_arrivals :
    iter 46 4058002 = 1 ∧ iter 149 36522017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4058002 ↔ P 36522017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4058002 ≠ iter k 36522017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1761: u = 7 + 1761*8 = 14095, B = 8118802, arrivals 158/112. -/
theorem cell2_arrivals :
    iter 158 8118802 = 1 ∧ iter 112 73069217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8118802 ↔ P 73069217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 157, value 2. -/
theorem cell2_meet : iter 157 8118802 = iter 157 73069217 := by
  decide +kernel
/-- Cell 3 at j = 1761: u = 11 + 1761*16 = 28187, B = 16235794, arrivals 113/94. -/
theorem cell3_arrivals :
    iter 113 16235794 = 1 ∧ iter 94 146122145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16235794 ↔ P 146122145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16235794 ≠ iter k 146122145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1761: u = 19 + 1761*32 = 56371, B = 32469778, arrivals 133/95. -/
theorem cell4_arrivals :
    iter 133 32469778 = 1 ∧ iter 95 292228001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32469778 ↔ P 292228001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 32469778 = iter 132 292228001 := by
  decide +kernel
/-- Cell 5 at j = 1761: u = 3 + 1761*64 = 112707, B = 64919314, arrivals 153/153. -/
theorem cell5_arrivals :
    iter 153 64919314 = 1 ∧ iter 153 584273825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64919314 ↔ P 584273825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 308810. -/
theorem cell5_meet : iter 41 64919314 = iter 41 584273825 := by
  decide +kernel
/-- Cell 6 at j = 1761: u = 99 + 1761*128 = 225507, B = 129892114, arrivals 192/116. -/
theorem cell6_arrivals :
    iter 192 129892114 = 1 ∧ iter 116 1169029025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129892114 ↔ P 1169029025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 191, value 2. -/
theorem cell6_meet : iter 191 129892114 = iter 191 1169029025 := by
  decide +kernel
/-- Cell 7 at j = 1761: u = 35 + 1761*256 = 450851, B = 259690258, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 259690258 = 1 ∧ iter 174 2337212321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259690258 ↔ P 2337212321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 38997524. -/
theorem cell7_meet : iter 17 259690258 = iter 17 2337212321 := by
  decide +kernel
/-- Cell 8 at j = 1761: u = 419 + 1761*512 = 902051, B = 519581458, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 519581458 = 1 ∧ iter 118 4676233121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519581458 ↔ P 4676233121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 1390250. -/
theorem cell8_meet : iter 45 519581458 = iter 45 4676233121 := by
  decide +kernel
/-- Cell 9 at j = 1761: u = 675 + 1761*1024 = 1803939, B = 1039068946, arrivals 195/195. -/
theorem cell9_arrivals :
    iter 195 1039068946 = 1 ∧ iter 195 9351620513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039068946 ↔ P 9351620513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 65827829. -/
theorem cell9_meet : iter 23 1039068946 = iter 23 9351620513 := by
  decide +kernel
/-- Cell 10 at j = 1761: u = 163 + 1761*2048 = 3606691, B = 2077454098, arrivals 196/120. -/
theorem cell10_arrivals :
    iter 196 2077454098 = 1 ∧ iter 120 18697086881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2077454098 ↔ P 18697086881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 195, value 2. -/
theorem cell10_meet : iter 195 2077454098 = iter 195 18697086881 := by
  decide +kernel
/-- Cell 11 at j = 1761: u = 1187 + 1761*4096 = 7214243, B = 4155404050, arrivals 124/178. -/
theorem cell11_arrivals :
    iter 124 4155404050 = 1 ∧ iter 178 37398636449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4155404050 ↔ P 37398636449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 4155404050 = iter 177 37398636449 := by
  decide +kernel
/-- Cell 12 at j = 1761: u = 7331 + 1761*8192 = 14433443, B = 8313663250, arrivals 122/155. -/
theorem cell12_arrivals :
    iter 122 8313663250 = 1 ∧ iter 155 74822969249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8313663250 ↔ P 74822969249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8313663250 ≠ iter k 74822969249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1761: u = 3235 + 1761*16384 = 28855459, B = 16620744466, arrivals 161/188. -/
theorem cell13_arrivals :
    iter 161 16620744466 = 1 ∧ iter 188 149586700193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16620744466 ↔ P 149586700193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16620744466 ≠ iter k 149586700193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1761: u = 11427 + 1761*32768 = 57715875, B = 33244344082, arrivals 89/189. -/
theorem cell14_arrivals :
    iter 89 33244344082 = 1 ∧ iter 189 299199096737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33244344082 ↔ P 299199096737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 33244344082 = iter 188 299199096737 := by
  decide +kernel
/-- Cell 16 at j = 1761: u = 27811 + 1761*131072 = 230845603, B = 132967067410, arrivals 129/129. -/
theorem cell16_arrivals :
    iter 129 132967067410 = 1 ∧ iter 129 1196703606689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132967067410 ↔ P 1196703606689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 249876596. -/
theorem cell16_meet : iter 36 132967067410 = iter 36 1196703606689 := by
  decide +kernel
/-- Cell 17 at j = 1761: u = 224419 + 1761*262144 = 461860003, B = 266031361810, arrivals 92/230. -/
theorem cell17_arrivals :
    iter 92 266031361810 = 1 ∧ iter 230 2394282256289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266031361810 ↔ P 2394282256289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 266031361810 = iter 229 2394282256289 := by
  decide +kernel
/-- Cell 18 at j = 1761: u = 93347 + 1761*524288 = 923364515, B = 531857960722, arrivals 185/185. -/
theorem cell18_arrivals :
    iter 185 531857960722 = 1 ∧ iter 185 4786721646497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531857960722 ↔ P 4786721646497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 79, value 3565784. -/
theorem cell18_meet : iter 79 531857960722 = iter 79 4786721646497 := by
  decide +kernel
/-- Cell 28 at j = 1761: u = 409824419 + 1761*452984832 = 798116113571, B = 459714881416978, arrivals 182/182. -/
theorem cell28_arrivals :
    iter 182 459714881416978 = 1 ∧ iter 182 4137433932752801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459714881416978 ↔ P 4137433932752801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 111, value 381368. -/
theorem cell28_meet : iter 111 459714881416978 = iter 111 4137433932752801 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1761: [0, 1, 3, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2028754 ≠ iter k 18258785 ∧
    iter k 4058002 ≠ iter k 36522017 ∧
    iter k 16235794 ≠ iter k 146122145 ∧
    iter k 8313663250 ≠ iter k 74822969249 ∧
    iter k 16620744466 ≠ iter k 149586700193 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1761
