set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1805.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1805, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1805 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1805.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1805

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










/-- Cell 0 at j = 1805: u = 0 + 1805*2 = 3610, B = 2079442, arrivals 110/121. -/
theorem cell0_arrivals :
    iter 110 2079442 = 1 ∧ iter 121 18714977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2079442 ↔ P 18714977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2079442 ≠ iter k 18714977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1805: u = 1 + 1805*4 = 7221, B = 4159378, arrivals 65/92. -/
theorem cell1_arrivals :
    iter 65 4159378 = 1 ∧ iter 92 37434401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4159378 ↔ P 37434401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4159378 ≠ iter k 37434401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1805: u = 7 + 1805*8 = 14447, B = 8321554, arrivals 93/196. -/
theorem cell2_arrivals :
    iter 93 8321554 = 1 ∧ iter 196 74893985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8321554 ↔ P 74893985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8321554 ≠ iter k 74893985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1805: u = 11 + 1805*16 = 28891, B = 16641298, arrivals 59/140. -/
theorem cell3_arrivals :
    iter 59 16641298 = 1 ∧ iter 140 149771681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16641298 ↔ P 149771681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16641298 ≠ iter k 149771681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1805: u = 19 + 1805*32 = 57779, B = 33280786, arrivals 109/98. -/
theorem cell4_arrivals :
    iter 109 33280786 = 1 ∧ iter 98 299527073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33280786 ↔ P 299527073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33280786 ≠ iter k 299527073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1805: u = 3 + 1805*64 = 115523, B = 66541330, arrivals 126/110. -/
theorem cell5_arrivals :
    iter 126 66541330 = 1 ∧ iter 110 598871969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66541330 ↔ P 598871969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 125, value 2. -/
theorem cell5_meet : iter 125 66541330 = iter 125 598871969 := by
  decide +kernel
/-- Cell 6 at j = 1805: u = 99 + 1805*128 = 231139, B = 133136146, arrivals 143/200. -/
theorem cell6_arrivals :
    iter 143 133136146 = 1 ∧ iter 200 1198225313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133136146 ↔ P 1198225313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 133136146 ≠ iter k 1198225313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1805: u = 35 + 1805*256 = 462115, B = 266178322, arrivals 98/128. -/
theorem cell7_arrivals :
    iter 98 266178322 = 1 ∧ iter 128 2395604897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266178322 ↔ P 2395604897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 127, value 2. -/
theorem cell7_meet : iter 127 266178322 = iter 127 2395604897 := by
  decide +kernel
/-- Cell 8 at j = 1805: u = 419 + 1805*512 = 924579, B = 532557586, arrivals 102/202. -/
theorem cell8_arrivals :
    iter 102 532557586 = 1 ∧ iter 202 4793018273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532557586 ↔ P 4793018273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 201, value 2. -/
theorem cell8_meet : iter 201 532557586 = iter 201 4793018273 := by
  decide +kernel
/-- Cell 9 at j = 1805: u = 675 + 1805*1024 = 1848995, B = 1065021202, arrivals 111/103. -/
theorem cell9_arrivals :
    iter 111 1065021202 = 1 ∧ iter 103 9585190817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065021202 ↔ P 9585190817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 110, value 2. -/
theorem cell9_meet : iter 110 1065021202 = iter 110 9585190817 := by
  decide +kernel
/-- Cell 10 at j = 1805: u = 163 + 1805*2048 = 3696803, B = 2129358610, arrivals 131/242. -/
theorem cell10_arrivals :
    iter 131 2129358610 = 1 ∧ iter 242 19164227489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2129358610 ↔ P 19164227489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2129358610 ≠ iter k 19164227489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1805: u = 1187 + 1805*4096 = 7394467, B = 4259213074, arrivals 102/170. -/
theorem cell11_arrivals :
    iter 102 4259213074 = 1 ∧ iter 170 38332917665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4259213074 ↔ P 38332917665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 4259213074 = iter 169 38332917665 := by
  decide +kernel
/-- Cell 12 at j = 1805: u = 7331 + 1805*8192 = 14793891, B = 8521281298, arrivals 106/206. -/
theorem cell12_arrivals :
    iter 106 8521281298 = 1 ∧ iter 206 76691531681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8521281298 ↔ P 76691531681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 205, value 2. -/
theorem cell12_meet : iter 205 8521281298 = iter 205 76691531681 := by
  decide +kernel
/-- Cell 13 at j = 1805: u = 3235 + 1805*16384 = 29576355, B = 17035980562, arrivals 142/142. -/
theorem cell13_arrivals :
    iter 142 17035980562 = 1 ∧ iter 142 153323825057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17035980562 ↔ P 153323825057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 75, value 203051. -/
theorem cell13_meet : iter 75 17035980562 = iter 75 153323825057 := by
  decide +kernel
/-- Cell 14 at j = 1805: u = 11427 + 1805*32768 = 59157667, B = 34074816274, arrivals 173/135. -/
theorem cell14_arrivals :
    iter 173 34074816274 = 1 ∧ iter 135 306673346465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34074816274 ↔ P 306673346465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 2. -/
theorem cell14_meet : iter 172 34074816274 = iter 172 306673346465 := by
  decide +kernel
/-- Cell 16 at j = 1805: u = 27811 + 1805*131072 = 236612771, B = 136288956178, arrivals 121/183. -/
theorem cell16_arrivals :
    iter 121 136288956178 = 1 ∧ iter 183 1226600605601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136288956178 ↔ P 1226600605601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 136288956178 = iter 182 1226600605601 := by
  decide +kernel
/-- Cell 17 at j = 1805: u = 224419 + 1805*262144 = 473394339, B = 272675139346, arrivals 111/211. -/
theorem cell17_arrivals :
    iter 111 272675139346 = 1 ∧ iter 211 2454076254113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272675139346 ↔ P 2454076254113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 210, value 2. -/
theorem cell17_meet : iter 210 272675139346 = iter 210 2454076254113 := by
  decide +kernel
/-- Cell 18 at j = 1805: u = 93347 + 1805*524288 = 946433187, B = 545145515794, arrivals 120/177. -/
theorem cell18_arrivals :
    iter 120 545145515794 = 1 ∧ iter 177 4906309642145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545145515794 ↔ P 4906309642145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 545145515794 ≠ iter k 4906309642145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1805: u = 409824419 + 1805*452984832 = 818047446179, B = 471195328999186, arrivals 244/244. -/
theorem cell28_arrivals :
    iter 244 471195328999186 = 1 ∧ iter 244 4240757960992673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471195328999186 ↔ P 4240757960992673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 8310819431. -/
theorem cell28_meet : iter 57 471195328999186 = iter 57 4240757960992673 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1805: [0, 1, 2, 3, 4, 6, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2079442 ≠ iter k 18714977 ∧
    iter k 4159378 ≠ iter k 37434401 ∧
    iter k 8321554 ≠ iter k 74893985 ∧
    iter k 16641298 ≠ iter k 149771681 ∧
    iter k 33280786 ≠ iter k 299527073 ∧
    iter k 133136146 ≠ iter k 1198225313 ∧
    iter k 2129358610 ≠ iter k 19164227489 ∧
    iter k 545145515794 ≠ iter k 4906309642145 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1805
