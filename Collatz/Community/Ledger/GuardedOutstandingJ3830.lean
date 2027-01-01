set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3830.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3830, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3830 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3830.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3830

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










/-- Cell 0 at j = 3830: u = 0 + 3830*2 = 7660, B = 4412242, arrivals 103/184. -/
theorem cell0_arrivals :
    iter 103 4412242 = 1 ∧ iter 184 39710177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4412242 ↔ P 39710177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4412242 ≠ iter k 39710177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3830: u = 1 + 3830*4 = 15321, B = 8824978, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 8824978 = 1 ∧ iter 101 79424801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8824978 ↔ P 79424801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 67250. -/
theorem cell1_meet : iter 53 8824978 = iter 53 79424801 := by
  decide +kernel
/-- Cell 2 at j = 3830: u = 7 + 3830*8 = 30647, B = 17652754, arrivals 121/197. -/
theorem cell2_arrivals :
    iter 121 17652754 = 1 ∧ iter 197 158874785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17652754 ↔ P 158874785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 17652754 = iter 196 158874785 := by
  decide +kernel
/-- Cell 3 at j = 3830: u = 11 + 3830*16 = 61291, B = 35303698, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 35303698 = 1 ∧ iter 103 317733281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35303698 ↔ P 317733281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 38. -/
theorem cell3_meet : iter 88 35303698 = iter 88 317733281 := by
  decide +kernel
/-- Cell 4 at j = 3830: u = 19 + 3830*32 = 122579, B = 70605586, arrivals 104/169. -/
theorem cell4_arrivals :
    iter 104 70605586 = 1 ∧ iter 169 635450273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70605586 ↔ P 635450273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70605586 ≠ iter k 635450273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3830: u = 3 + 3830*64 = 245123, B = 141190930, arrivals 108/170. -/
theorem cell5_arrivals :
    iter 108 141190930 = 1 ∧ iter 170 1270718369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141190930 ↔ P 1270718369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 141190930 = iter 169 1270718369 := by
  decide +kernel
/-- Cell 6 at j = 3830: u = 99 + 3830*128 = 490339, B = 282435346, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 282435346 = 1 ∧ iter 106 2541918113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282435346 ↔ P 2541918113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 7094. -/
theorem cell6_meet : iter 66 282435346 = iter 66 2541918113 := by
  decide +kernel
/-- Cell 7 at j = 3830: u = 35 + 3830*256 = 980515, B = 564776722, arrivals 118/126. -/
theorem cell7_arrivals :
    iter 118 564776722 = 1 ∧ iter 126 5082990497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564776722 ↔ P 5082990497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 125, value 2. -/
theorem cell7_meet : iter 125 564776722 = iter 125 5082990497 := by
  decide +kernel
/-- Cell 8 at j = 3830: u = 419 + 3830*512 = 1961379, B = 1129754386, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1129754386 = 1 ∧ iter 108 10167789473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129754386 ↔ P 10167789473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 26839874. -/
theorem cell8_meet : iter 26 1129754386 = iter 26 10167789473 := by
  decide +kernel
/-- Cell 9 at j = 3830: u = 675 + 3830*1024 = 3922595, B = 2259414802, arrivals 109/136. -/
theorem cell9_arrivals :
    iter 109 2259414802 = 1 ∧ iter 136 20334733217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2259414802 ↔ P 20334733217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2259414802 ≠ iter k 20334733217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3830: u = 163 + 3830*2048 = 7844003, B = 4518145810, arrivals 110/221. -/
theorem cell10_arrivals :
    iter 110 4518145810 = 1 ∧ iter 221 40663312289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4518145810 ↔ P 40663312289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4518145810 ≠ iter k 40663312289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3830: u = 1187 + 3830*4096 = 15688867, B = 9036787474, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 9036787474 = 1 ∧ iter 187 81331087265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9036787474 ↔ P 81331087265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 64479530. -/
theorem cell11_meet : iter 42 9036787474 = iter 42 81331087265 := by
  decide +kernel
/-- Cell 12 at j = 3830: u = 7331 + 3830*8192 = 31382691, B = 18076430098, arrivals 139/115. -/
theorem cell12_arrivals :
    iter 139 18076430098 = 1 ∧ iter 115 162687870881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18076430098 ↔ P 162687870881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 18076430098 = iter 138 162687870881 := by
  decide +kernel
/-- Cell 13 at j = 3830: u = 3235 + 3830*16384 = 62753955, B = 36146278162, arrivals 189/116. -/
theorem cell13_arrivals :
    iter 189 36146278162 = 1 ∧ iter 116 325316503457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36146278162 ↔ P 325316503457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36146278162 ≠ iter k 325316503457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3830: u = 11427 + 3830*32768 = 125512867, B = 72295411474, arrivals 133/152. -/
theorem cell14_arrivals :
    iter 133 72295411474 = 1 ∧ iter 152 650658703265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72295411474 ↔ P 650658703265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72295411474 ≠ iter k 650658703265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3830: u = 27811 + 3830*131072 = 502033571, B = 289171336978, arrivals 192/116. -/
theorem cell16_arrivals :
    iter 192 289171336978 = 1 ∧ iter 116 2602542032801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289171336978 ↔ P 2602542032801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 289171336978 = iter 191 2602542032801 := by
  decide +kernel
/-- Cell 17 at j = 3830: u = 224419 + 3830*262144 = 1004235939, B = 578439900946, arrivals 136/117. -/
theorem cell17_arrivals :
    iter 136 578439900946 = 1 ∧ iter 117 5205959108513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578439900946 ↔ P 5205959108513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 578439900946 ≠ iter k 5205959108513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3830: u = 93347 + 3830*524288 = 2008116387, B = 1156675038994, arrivals 121/145. -/
theorem cell18_arrivals :
    iter 121 1156675038994 = 1 ∧ iter 145 10410075350945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156675038994 ↔ P 10410075350945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 2. -/
theorem cell18_meet : iter 144 1156675038994 = iter 144 10410075350945 := by
  decide +kernel
/-- Cell 28 at j = 3830: u = 409824419 + 3830*452984832 = 1735341730979, B = 999556837043986, arrivals 245/432. -/
theorem cell28_arrivals :
    iter 245 999556837043986 = 1 ∧ iter 432 8996011533395873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999556837043986 ↔ P 8996011533395873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 999556837043986 ≠ iter k 8996011533395873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3830: [0, 4, 9, 10, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4412242 ≠ iter k 39710177 ∧
    iter k 70605586 ≠ iter k 635450273 ∧
    iter k 2259414802 ≠ iter k 20334733217 ∧
    iter k 4518145810 ≠ iter k 40663312289 ∧
    iter k 36146278162 ≠ iter k 325316503457 ∧
    iter k 72295411474 ≠ iter k 650658703265 ∧
    iter k 578439900946 ≠ iter k 5205959108513 ∧
    iter k 999556837043986 ≠ iter k 8996011533395873 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3830
