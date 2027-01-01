set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3841.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3841, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3841 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3841.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3841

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










/-- Cell 0 at j = 3841: u = 0 + 3841*2 = 7682, B = 4424914, arrivals 165/157. -/
theorem cell0_arrivals :
    iter 165 4424914 = 1 ∧ iter 157 39824225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4424914 ↔ P 39824225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4424914 = iter 164 39824225 := by
  decide +kernel
/-- Cell 1 at j = 3841: u = 1 + 3841*4 = 15365, B = 8850322, arrivals 47/96. -/
theorem cell1_arrivals :
    iter 47 8850322 = 1 ∧ iter 96 79652897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8850322 ↔ P 79652897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8850322 ≠ iter k 79652897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3841: u = 7 + 3841*8 = 30735, B = 17703442, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 17703442 = 1 ∧ iter 121 159330977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17703442 ↔ P 159330977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 84, value 902. -/
theorem cell2_meet : iter 84 17703442 = iter 84 159330977 := by
  decide +kernel
/-- Cell 3 at j = 3841: u = 11 + 3841*16 = 61467, B = 35405074, arrivals 130/130. -/
theorem cell3_arrivals :
    iter 130 35405074 = 1 ∧ iter 130 318645665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35405074 ↔ P 318645665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 19161947. -/
theorem cell3_meet : iter 31 35405074 = iter 31 318645665 := by
  decide +kernel
/-- Cell 4 at j = 3841: u = 19 + 3841*32 = 122931, B = 70808338, arrivals 161/183. -/
theorem cell4_arrivals :
    iter 161 70808338 = 1 ∧ iter 183 637275041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70808338 ↔ P 637275041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 70808338 = iter 182 637275041 := by
  decide +kernel
/-- Cell 5 at j = 3841: u = 3 + 3841*64 = 245827, B = 141596434, arrivals 181/135. -/
theorem cell5_arrivals :
    iter 181 141596434 = 1 ∧ iter 135 1274367905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141596434 ↔ P 1274367905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 141596434 = iter 180 1274367905 := by
  decide +kernel
/-- Cell 6 at j = 3841: u = 99 + 3841*128 = 491747, B = 283246354, arrivals 79/106. -/
theorem cell6_arrivals :
    iter 79 283246354 = 1 ∧ iter 106 2549217185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283246354 ↔ P 2549217185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 283246354 ≠ iter k 2549217185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3841: u = 35 + 3841*256 = 983331, B = 566398738, arrivals 61/61. -/
theorem cell7_arrivals :
    iter 61 566398738 = 1 ∧ iter 61 5097588641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566398738 ↔ P 5097588641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 85055744. -/
theorem cell7_meet : iter 17 566398738 = iter 17 5097588641 := by
  decide +kernel
/-- Cell 8 at j = 3841: u = 419 + 3841*512 = 1967011, B = 1132998418, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1132998418 = 1 ∧ iter 165 10196985761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132998418 ↔ P 10196985761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 323003315. -/
theorem cell8_meet : iter 24 1132998418 = iter 24 10196985761 := by
  decide +kernel
/-- Cell 9 at j = 3841: u = 675 + 3841*1024 = 3933859, B = 2265902866, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2265902866 = 1 ∧ iter 136 20393125793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2265902866 ↔ P 20393125793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 215326613. -/
theorem cell9_meet : iter 24 2265902866 = iter 24 20393125793 := by
  decide +kernel
/-- Cell 10 at j = 3841: u = 163 + 3841*2048 = 7866531, B = 4531121938, arrivals 175/213. -/
theorem cell10_arrivals :
    iter 175 4531121938 = 1 ∧ iter 213 40780097441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4531121938 ↔ P 40780097441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4531121938 = iter 212 40780097441 := by
  decide +kernel
/-- Cell 11 at j = 3841: u = 1187 + 3841*4096 = 15733923, B = 9062739730, arrivals 130/111. -/
theorem cell11_arrivals :
    iter 130 9062739730 = 1 ∧ iter 111 81564657569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9062739730 ↔ P 81564657569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9062739730 ≠ iter k 81564657569 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3841: u = 7331 + 3841*8192 = 31472803, B = 18128334610, arrivals 131/207. -/
theorem cell12_arrivals :
    iter 131 18128334610 = 1 ∧ iter 207 163155011489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18128334610 ↔ P 163155011489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 18128334610 = iter 206 163155011489 := by
  decide +kernel
/-- Cell 13 at j = 3841: u = 3235 + 3841*16384 = 62934179, B = 36250087186, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 36250087186 = 1 ∧ iter 189 326250784673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36250087186 ↔ P 326250784673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 107, value 4331. -/
theorem cell13_meet : iter 107 36250087186 = iter 107 326250784673 := by
  decide +kernel
/-- Cell 14 at j = 3841: u = 11427 + 3841*32768 = 125873315, B = 72503029522, arrivals 179/193. -/
theorem cell14_arrivals :
    iter 179 72503029522 = 1 ∧ iter 193 652527265697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72503029522 ↔ P 652527265697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 72503029522 = iter 192 652527265697 := by
  decide +kernel
/-- Cell 16 at j = 3841: u = 27811 + 3841*131072 = 503475363, B = 290001809170, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 290001809170 = 1 ∧ iter 173 2610016282529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290001809170 ↔ P 2610016282529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 181660682. -/
theorem cell16_meet : iter 36 290001809170 = iter 36 2610016282529 := by
  decide +kernel
/-- Cell 17 at j = 3841: u = 224419 + 3841*262144 = 1007119523, B = 580100845330, arrivals 239/136. -/
theorem cell17_arrivals :
    iter 239 580100845330 = 1 ∧ iter 136 5220907607969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580100845330 ↔ P 5220907607969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 580100845330 ≠ iter k 5220907607969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3841: u = 93347 + 3841*524288 = 2013883555, B = 1159996927762, arrivals 175/194. -/
theorem cell18_arrivals :
    iter 175 1159996927762 = 1 ∧ iter 194 10439972349857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159996927762 ↔ P 10439972349857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1159996927762 ≠ iter k 10439972349857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3841: u = 409824419 + 3841*452984832 = 1740324564131, B = 1002426948939538, arrivals 218/150. -/
theorem cell28_arrivals :
    iter 218 1002426948939538 = 1 ∧ iter 150 9021842540455841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002426948939538 ↔ P 9021842540455841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 1002426948939538 = iter 217 9021842540455841 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3841: [1, 6, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8850322 ≠ iter k 79652897 ∧
    iter k 283246354 ≠ iter k 2549217185 ∧
    iter k 9062739730 ≠ iter k 81564657569 ∧
    iter k 580100845330 ≠ iter k 5220907607969 ∧
    iter k 1159996927762 ≠ iter k 10439972349857 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3841
