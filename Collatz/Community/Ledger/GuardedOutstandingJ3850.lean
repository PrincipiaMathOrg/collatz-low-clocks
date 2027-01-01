set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3850.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3850, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3850 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3850.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3850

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










/-- Cell 0 at j = 3850: u = 0 + 3850*2 = 7700, B = 4435282, arrivals 95/157. -/
theorem cell0_arrivals :
    iter 95 4435282 = 1 ∧ iter 157 39917537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4435282 ↔ P 39917537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4435282 = iter 156 39917537 := by
  decide +kernel
/-- Cell 1 at j = 3850: u = 1 + 3850*4 = 15401, B = 8871058, arrivals 96/139. -/
theorem cell1_arrivals :
    iter 96 8871058 = 1 ∧ iter 139 79839521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8871058 ↔ P 79839521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8871058 ≠ iter k 79839521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3850: u = 7 + 3850*8 = 30807, B = 17744914, arrivals 140/159. -/
theorem cell2_arrivals :
    iter 140 17744914 = 1 ∧ iter 159 159704225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17744914 ↔ P 159704225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17744914 ≠ iter k 159704225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3850: u = 11 + 3850*16 = 61611, B = 35488018, arrivals 133/98. -/
theorem cell3_arrivals :
    iter 133 35488018 = 1 ∧ iter 98 319392161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35488018 ↔ P 319392161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35488018 ≠ iter k 319392161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3850: u = 19 + 3850*32 = 123219, B = 70974226, arrivals 123/142. -/
theorem cell4_arrivals :
    iter 123 70974226 = 1 ∧ iter 142 638768033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70974226 ↔ P 638768033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70974226 ≠ iter k 638768033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3850: u = 3 + 3850*64 = 246403, B = 141928210, arrivals 100/116. -/
theorem cell5_arrivals :
    iter 100 141928210 = 1 ∧ iter 116 1277353889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141928210 ↔ P 1277353889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 2. -/
theorem cell5_meet : iter 115 141928210 = iter 115 1277353889 := by
  decide +kernel
/-- Cell 6 at j = 3850: u = 99 + 3850*128 = 492899, B = 283909906, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 283909906 = 1 ∧ iter 101 2555189153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283909906 ↔ P 2555189153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 1505. -/
theorem cell6_meet : iter 73 283909906 = iter 73 2555189153 := by
  decide +kernel
/-- Cell 7 at j = 3850: u = 35 + 3850*256 = 985635, B = 567725842, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 567725842 = 1 ∧ iter 118 5109532577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567725842 ↔ P 5109532577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 40462841. -/
theorem cell7_meet : iter 26 567725842 = iter 26 5109532577 := by
  decide +kernel
/-- Cell 8 at j = 3850: u = 419 + 3850*512 = 1971619, B = 1135652626, arrivals 257/257. -/
theorem cell8_arrivals :
    iter 257 1135652626 = 1 ∧ iter 257 10220873633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135652626 ↔ P 10220873633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 153659531. -/
theorem cell8_meet : iter 33 1135652626 = iter 33 10220873633 := by
  decide +kernel
/-- Cell 9 at j = 3850: u = 675 + 3850*1024 = 3943075, B = 2271211282, arrivals 104/188. -/
theorem cell9_arrivals :
    iter 104 2271211282 = 1 ∧ iter 188 20440901537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2271211282 ↔ P 20440901537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 2271211282 = iter 187 20440901537 := by
  decide +kernel
/-- Cell 10 at j = 3850: u = 163 + 3850*2048 = 7884963, B = 4541738770, arrivals 205/205. -/
theorem cell10_arrivals :
    iter 205 4541738770 = 1 ∧ iter 205 40875648929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4541738770 ↔ P 40875648929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 97, value 1666712. -/
theorem cell10_meet : iter 97 4541738770 = iter 97 40875648929 := by
  decide +kernel
/-- Cell 11 at j = 3850: u = 1187 + 3850*4096 = 15770787, B = 9083973394, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 9083973394 = 1 ∧ iter 106 81755760545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9083973394 ↔ P 81755760545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 121393325. -/
theorem cell11_meet : iter 30 9083973394 = iter 30 81755760545 := by
  decide +kernel
/-- Cell 12 at j = 3850: u = 7331 + 3850*8192 = 31546531, B = 18170801938, arrivals 169/177. -/
theorem cell12_arrivals :
    iter 169 18170801938 = 1 ∧ iter 177 163537217441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18170801938 ↔ P 163537217441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 18170801938 = iter 176 163537217441 := by
  decide +kernel
/-- Cell 13 at j = 3850: u = 3235 + 3850*16384 = 63081635, B = 36335021842, arrivals 124/192. -/
theorem cell13_arrivals :
    iter 124 36335021842 = 1 ∧ iter 192 327015196577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36335021842 ↔ P 327015196577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 36335021842 = iter 191 327015196577 := by
  decide +kernel
/-- Cell 14 at j = 3850: u = 11427 + 3850*32768 = 126168227, B = 72672898834, arrivals 144/320. -/
theorem cell14_arrivals :
    iter 144 72672898834 = 1 ∧ iter 320 654056089505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72672898834 ↔ P 654056089505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 319, value 2. -/
theorem cell14_meet : iter 319 72672898834 = iter 319 654056089505 := by
  decide +kernel
/-- Cell 16 at j = 3850: u = 27811 + 3850*131072 = 504655011, B = 290681286418, arrivals 154/127. -/
theorem cell16_arrivals :
    iter 154 290681286418 = 1 ∧ iter 127 2616131577761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290681286418 ↔ P 2616131577761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 290681286418 ≠ iter k 2616131577761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3850: u = 224419 + 3850*262144 = 1009478819, B = 581459799826, arrivals 155/196. -/
theorem cell17_arrivals :
    iter 155 581459799826 = 1 ∧ iter 196 5233138198433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581459799826 ↔ P 5233138198433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 581459799826 ≠ iter k 5233138198433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3850: u = 93347 + 3850*524288 = 2018602147, B = 1162714836754, arrivals 99/164. -/
theorem cell18_arrivals :
    iter 99 1162714836754 = 1 ∧ iter 164 10464433530785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162714836754 ↔ P 10464433530785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1162714836754 ≠ iter k 10464433530785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3850: u = 409824419 + 3850*452984832 = 1744401427619, B = 1004775222308626, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 1004775222308626 = 1 ∧ iter 256 9042977000777633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004775222308626 ↔ P 9042977000777633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 84, value 70170887. -/
theorem cell28_meet : iter 84 1004775222308626 = iter 84 9042977000777633 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3850: [1, 2, 3, 4, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8871058 ≠ iter k 79839521 ∧
    iter k 17744914 ≠ iter k 159704225 ∧
    iter k 35488018 ≠ iter k 319392161 ∧
    iter k 70974226 ≠ iter k 638768033 ∧
    iter k 290681286418 ≠ iter k 2616131577761 ∧
    iter k 581459799826 ≠ iter k 5233138198433 ∧
    iter k 1162714836754 ≠ iter k 10464433530785 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3850
