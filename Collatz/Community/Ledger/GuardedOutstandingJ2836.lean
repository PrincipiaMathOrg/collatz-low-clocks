set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2836.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2836, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2836 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2836.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2836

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










/-- Cell 0 at j = 2836: u = 0 + 2836*2 = 5672, B = 3267154, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 3267154 = 1 ∧ iter 117 29404385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3267154 ↔ P 29404385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 101. -/
theorem cell0_meet : iter 99 3267154 = iter 99 29404385 := by
  decide +kernel
/-- Cell 1 at j = 2836: u = 1 + 2836*4 = 11345, B = 6534802, arrivals 64/83. -/
theorem cell1_arrivals :
    iter 64 6534802 = 1 ∧ iter 83 58813217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6534802 ↔ P 58813217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6534802 ≠ iter k 58813217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2836: u = 7 + 2836*8 = 22695, B = 13072402, arrivals 119/119. -/
theorem cell2_arrivals :
    iter 119 13072402 = 1 ∧ iter 119 117651617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13072402 ↔ P 117651617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 1119296. -/
theorem cell2_meet : iter 40 13072402 = iter 40 117651617 := by
  decide +kernel
/-- Cell 3 at j = 2836: u = 11 + 2836*16 = 45387, B = 26142994, arrivals 120/139. -/
theorem cell3_arrivals :
    iter 120 26142994 = 1 ∧ iter 139 235286945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26142994 ↔ P 235286945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26142994 ≠ iter k 235286945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2836: u = 19 + 2836*32 = 90771, B = 52284178, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 52284178 = 1 ∧ iter 121 470557601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52284178 ↔ P 470557601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 124355. -/
theorem cell4_meet : iter 42 52284178 = iter 42 470557601 := by
  decide +kernel
/-- Cell 5 at j = 2836: u = 3 + 2836*64 = 181507, B = 104548114, arrivals 122/160. -/
theorem cell5_arrivals :
    iter 122 104548114 = 1 ∧ iter 160 940933025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104548114 ↔ P 940933025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 104548114 = iter 159 940933025 := by
  decide +kernel
/-- Cell 6 at j = 2836: u = 99 + 2836*128 = 363107, B = 209149714, arrivals 123/161. -/
theorem cell6_arrivals :
    iter 123 209149714 = 1 ∧ iter 161 1882347425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209149714 ↔ P 1882347425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 209149714 = iter 160 1882347425 := by
  decide +kernel
/-- Cell 7 at j = 2836: u = 35 + 2836*256 = 726051, B = 418205458, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 418205458 = 1 ∧ iter 162 3763849121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418205458 ↔ P 3763849121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41867768. -/
theorem cell7_meet : iter 16 418205458 = iter 16 3763849121 := by
  decide +kernel
/-- Cell 8 at j = 2836: u = 419 + 2836*512 = 1452451, B = 836611858, arrivals 163/209. -/
theorem cell8_arrivals :
    iter 163 836611858 = 1 ∧ iter 209 7529506721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836611858 ↔ P 7529506721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 208, value 2. -/
theorem cell8_meet : iter 208 836611858 = iter 208 7529506721 := by
  decide +kernel
/-- Cell 9 at j = 2836: u = 675 + 2836*1024 = 2904739, B = 1673129746, arrivals 275/126. -/
theorem cell9_arrivals :
    iter 275 1673129746 = 1 ∧ iter 126 15058167713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1673129746 ↔ P 15058167713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1673129746 ≠ iter k 15058167713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2836: u = 163 + 2836*2048 = 5808291, B = 3345575698, arrivals 230/268. -/
theorem cell10_arrivals :
    iter 230 3345575698 = 1 ∧ iter 268 30110181281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3345575698 ↔ P 30110181281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 267, value 2. -/
theorem cell10_meet : iter 267 3345575698 = iter 267 30110181281 := by
  decide +kernel
/-- Cell 11 at j = 2836: u = 1187 + 2836*4096 = 11617443, B = 6691647250, arrivals 147/185. -/
theorem cell11_arrivals :
    iter 147 6691647250 = 1 ∧ iter 185 60224825249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6691647250 ↔ P 60224825249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 6691647250 = iter 184 60224825249 := by
  decide +kernel
/-- Cell 12 at j = 2836: u = 7331 + 2836*8192 = 23239843, B = 13386149650, arrivals 156/224. -/
theorem cell12_arrivals :
    iter 156 13386149650 = 1 ∧ iter 224 120475346849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13386149650 ↔ P 120475346849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 13386149650 = iter 223 120475346849 := by
  decide +kernel
/-- Cell 13 at j = 2836: u = 3235 + 2836*16384 = 46468259, B = 26765717266, arrivals 317/187. -/
theorem cell13_arrivals :
    iter 317 26765717266 = 1 ∧ iter 187 240891455393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26765717266 ↔ P 240891455393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 316, value 2. -/
theorem cell13_meet : iter 316 26765717266 = iter 316 240891455393 := by
  decide +kernel
/-- Cell 14 at j = 2836: u = 11427 + 2836*32768 = 92941475, B = 53534289682, arrivals 158/234. -/
theorem cell14_arrivals :
    iter 158 53534289682 = 1 ∧ iter 234 481808607137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53534289682 ↔ P 481808607137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 53534289682 = iter 233 481808607137 := by
  decide +kernel
/-- Cell 16 at j = 2836: u = 27811 + 2836*131072 = 371748003, B = 214126849810, arrivals 198/190. -/
theorem cell16_arrivals :
    iter 198 214126849810 = 1 ∧ iter 190 1927141648289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214126849810 ↔ P 1927141648289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 214126849810 = iter 197 1927141648289 := by
  decide +kernel
/-- Cell 17 at j = 2836: u = 224419 + 2836*262144 = 743664803, B = 428350926610, arrivals 99/237. -/
theorem cell17_arrivals :
    iter 99 428350926610 = 1 ∧ iter 237 3855158339489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428350926610 ↔ P 3855158339489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 236, value 2. -/
theorem cell17_meet : iter 236 428350926610 = iter 236 3855158339489 := by
  decide +kernel
/-- Cell 18 at j = 2836: u = 93347 + 2836*524288 = 1486974115, B = 856497090322, arrivals 154/219. -/
theorem cell18_arrivals :
    iter 154 856497090322 = 1 ∧ iter 219 7708473812897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856497090322 ↔ P 7708473812897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 856497090322 ≠ iter k 7708473812897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2836: u = 409824419 + 2836*452984832 = 1285074807971, B = 740203089391378, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 740203089391378 = 1 ∧ iter 243 6661827804522401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740203089391378 ↔ P 6661827804522401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 135, value 175061. -/
theorem cell28_meet : iter 135 740203089391378 = iter 135 6661827804522401 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2836: [1, 3, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6534802 ≠ iter k 58813217 ∧
    iter k 26142994 ≠ iter k 235286945 ∧
    iter k 1673129746 ≠ iter k 15058167713 ∧
    iter k 856497090322 ≠ iter k 7708473812897 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2836
