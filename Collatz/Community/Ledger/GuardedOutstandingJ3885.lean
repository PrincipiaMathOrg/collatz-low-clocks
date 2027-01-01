set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3885.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3885, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3885 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3885.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3885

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










/-- Cell 0 at j = 3885: u = 0 + 3885*2 = 7770, B = 4475602, arrivals 81/146. -/
theorem cell0_arrivals :
    iter 81 4475602 = 1 ∧ iter 146 40280417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4475602 ↔ P 40280417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4475602 ≠ iter k 40280417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3885: u = 1 + 3885*4 = 15541, B = 8951698, arrivals 82/223. -/
theorem cell1_arrivals :
    iter 82 8951698 = 1 ∧ iter 223 80565281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8951698 ↔ P 80565281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8951698 ≠ iter k 80565281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3885: u = 7 + 3885*8 = 31087, B = 17906194, arrivals 110/186. -/
theorem cell2_arrivals :
    iter 110 17906194 = 1 ∧ iter 186 161155745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17906194 ↔ P 161155745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 17906194 = iter 185 161155745 := by
  decide +kernel
/-- Cell 3 at j = 3885: u = 11 + 3885*16 = 62171, B = 35810578, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 35810578 = 1 ∧ iter 168 322295201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35810578 ↔ P 322295201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 1622. -/
theorem cell3_meet : iter 81 35810578 = iter 81 322295201 := by
  decide +kernel
/-- Cell 4 at j = 3885: u = 19 + 3885*32 = 124339, B = 71619346, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 71619346 = 1 ∧ iter 142 644574113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71619346 ↔ P 644574113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 938. -/
theorem cell4_meet : iter 124 71619346 = iter 124 644574113 := by
  decide +kernel
/-- Cell 5 at j = 3885: u = 3 + 3885*64 = 248643, B = 143218450, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 143218450 = 1 ∧ iter 151 1288966049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143218450 ↔ P 1288966049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 28775. -/
theorem cell5_meet : iter 63 143218450 = iter 63 1288966049 := by
  decide +kernel
/-- Cell 6 at j = 3885: u = 99 + 3885*128 = 497379, B = 286490386, arrivals 250/190. -/
theorem cell6_arrivals :
    iter 250 286490386 = 1 ∧ iter 190 2578413473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286490386 ↔ P 2578413473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 249, value 2. -/
theorem cell6_meet : iter 249 286490386 = iter 249 2578413473 := by
  decide +kernel
/-- Cell 7 at j = 3885: u = 35 + 3885*256 = 994595, B = 572886802, arrivals 275/107. -/
theorem cell7_arrivals :
    iter 275 572886802 = 1 ∧ iter 107 5155981217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572886802 ↔ P 5155981217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 274, value 2. -/
theorem cell7_meet : iter 274 572886802 = iter 274 5155981217 := by
  decide +kernel
/-- Cell 8 at j = 3885: u = 419 + 3885*512 = 1989539, B = 1145974546, arrivals 173/192. -/
theorem cell8_arrivals :
    iter 173 1145974546 = 1 ∧ iter 192 10313770913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145974546 ↔ P 10313770913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1145974546 ≠ iter k 10313770913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3885: u = 675 + 3885*1024 = 3978915, B = 2291855122, arrivals 147/101. -/
theorem cell9_arrivals :
    iter 147 2291855122 = 1 ∧ iter 101 20626696097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2291855122 ↔ P 20626696097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 2291855122 = iter 146 20626696097 := by
  decide +kernel
/-- Cell 10 at j = 3885: u = 163 + 3885*2048 = 7956643, B = 4583026450, arrivals 91/240. -/
theorem cell10_arrivals :
    iter 91 4583026450 = 1 ∧ iter 240 41247238049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4583026450 ↔ P 41247238049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4583026450 ≠ iter k 41247238049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3885: u = 1187 + 3885*4096 = 15914147, B = 9166548754, arrivals 176/149. -/
theorem cell11_arrivals :
    iter 176 9166548754 = 1 ∧ iter 149 82498938785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9166548754 ↔ P 82498938785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9166548754 ≠ iter k 82498938785 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3885: u = 7331 + 3885*8192 = 31833251, B = 18335952658, arrivals 112/256. -/
theorem cell12_arrivals :
    iter 112 18335952658 = 1 ∧ iter 256 165023573921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18335952658 ↔ P 165023573921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 255, value 2. -/
theorem cell12_meet : iter 255 18335952658 = iter 255 165023573921 := by
  decide +kernel
/-- Cell 13 at j = 3885: u = 3235 + 3885*16384 = 63655075, B = 36665323282, arrivals 113/113. -/
theorem cell13_arrivals :
    iter 113 36665323282 = 1 ∧ iter 113 329987909537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36665323282 ↔ P 329987909537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 71, value 776909. -/
theorem cell13_meet : iter 71 36665323282 = iter 71 329987909537 := by
  decide +kernel
/-- Cell 14 at j = 3885: u = 11427 + 3885*32768 = 127315107, B = 73333501714, arrivals 152/244. -/
theorem cell14_arrivals :
    iter 152 73333501714 = 1 ∧ iter 244 660001515425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73333501714 ↔ P 660001515425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 73333501714 = iter 243 660001515425 := by
  decide +kernel
/-- Cell 16 at j = 3885: u = 27811 + 3885*131072 = 509242531, B = 293323697938, arrivals 238/238. -/
theorem cell16_arrivals :
    iter 238 293323697938 = 1 ∧ iter 238 2639913281441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293323697938 ↔ P 2639913281441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 104, value 840962. -/
theorem cell16_meet : iter 104 293323697938 = iter 104 2639913281441 := by
  decide +kernel
/-- Cell 17 at j = 3885: u = 224419 + 3885*262144 = 1018653859, B = 586744622866, arrivals 98/201. -/
theorem cell17_arrivals :
    iter 98 586744622866 = 1 ∧ iter 201 5280701605793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586744622866 ↔ P 5280701605793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 586744622866 ≠ iter k 5280701605793 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3885: u = 93347 + 3885*524288 = 2036952227, B = 1173284482834, arrivals 202/286. -/
theorem cell18_arrivals :
    iter 202 1173284482834 = 1 ∧ iter 286 10559560345505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173284482834 ↔ P 10559560345505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 285, value 2. -/
theorem cell18_meet : iter 285 1173284482834 = iter 285 10559560345505 := by
  decide +kernel
/-- Cell 28 at j = 3885: u = 409824419 + 3885*452984832 = 1760255896739, B = 1013907396521746, arrivals 123/218. -/
theorem cell28_arrivals :
    iter 123 1013907396521746 = 1 ∧ iter 218 9125166568695713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013907396521746 ↔ P 9125166568695713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1013907396521746 ≠ iter k 9125166568695713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3885: [0, 1, 8, 10, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4475602 ≠ iter k 40280417 ∧
    iter k 8951698 ≠ iter k 80565281 ∧
    iter k 1145974546 ≠ iter k 10313770913 ∧
    iter k 4583026450 ≠ iter k 41247238049 ∧
    iter k 9166548754 ≠ iter k 82498938785 ∧
    iter k 586744622866 ≠ iter k 5280701605793 ∧
    iter k 1013907396521746 ≠ iter k 9125166568695713 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3885
