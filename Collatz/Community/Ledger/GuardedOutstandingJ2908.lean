set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2908.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2908, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2908 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2908.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2908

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










/-- Cell 0 at j = 2908: u = 0 + 2908*2 = 5816, B = 3350098, arrivals 79/109. -/
theorem cell0_arrivals :
    iter 79 3350098 = 1 ∧ iter 109 30150881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3350098 ↔ P 30150881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3350098 = iter 108 30150881 := by
  decide +kernel
/-- Cell 1 at j = 2908: u = 1 + 2908*4 = 11633, B = 6700690, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 6700690 = 1 ∧ iter 80 60306209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6700690 ↔ P 60306209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 75554. -/
theorem cell1_meet : iter 35 6700690 = iter 35 60306209 := by
  decide +kernel
/-- Cell 2 at j = 2908: u = 7 + 2908*8 = 23271, B = 13404178, arrivals 127/184. -/
theorem cell2_arrivals :
    iter 127 13404178 = 1 ∧ iter 184 120637601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13404178 ↔ P 120637601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13404178 ≠ iter k 120637601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2908: u = 11 + 2908*16 = 46539, B = 26806546, arrivals 112/82. -/
theorem cell3_arrivals :
    iter 112 26806546 = 1 ∧ iter 82 241258913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26806546 ↔ P 241258913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 26806546 = iter 111 241258913 := by
  decide +kernel
/-- Cell 4 at j = 2908: u = 19 + 2908*32 = 93075, B = 53611282, arrivals 83/186. -/
theorem cell4_arrivals :
    iter 83 53611282 = 1 ∧ iter 186 482501537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53611282 ↔ P 482501537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53611282 ≠ iter k 482501537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2908: u = 3 + 2908*64 = 186115, B = 107202322, arrivals 111/187. -/
theorem cell5_arrivals :
    iter 111 107202322 = 1 ∧ iter 187 964820897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107202322 ↔ P 964820897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 107202322 = iter 186 964820897 := by
  decide +kernel
/-- Cell 6 at j = 2908: u = 99 + 2908*128 = 372323, B = 214458130, arrivals 85/196. -/
theorem cell6_arrivals :
    iter 85 214458130 = 1 ∧ iter 196 1930123169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214458130 ↔ P 1930123169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 214458130 ≠ iter k 1930123169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2908: u = 35 + 2908*256 = 744483, B = 428822290, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 428822290 = 1 ∧ iter 113 3859400609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428822290 ↔ P 3859400609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42930650. -/
theorem cell7_meet : iter 16 428822290 = iter 16 3859400609 := by
  decide +kernel
/-- Cell 8 at j = 2908: u = 419 + 2908*512 = 1489315, B = 857845522, arrivals 117/255. -/
theorem cell8_arrivals :
    iter 117 857845522 = 1 ∧ iter 255 7720609697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857845522 ↔ P 7720609697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 254, value 2. -/
theorem cell8_meet : iter 254 857845522 = iter 254 7720609697 := by
  decide +kernel
/-- Cell 9 at j = 2908: u = 675 + 2908*1024 = 2978467, B = 1715597074, arrivals 229/229. -/
theorem cell9_arrivals :
    iter 229 1715597074 = 1 ∧ iter 229 15440373665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1715597074 ↔ P 15440373665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 27171929. -/
theorem cell9_meet : iter 25 1715597074 = iter 25 15440373665 := by
  decide +kernel
/-- Cell 10 at j = 2908: u = 163 + 2908*2048 = 5955747, B = 3430510354, arrivals 192/257. -/
theorem cell10_arrivals :
    iter 192 3430510354 = 1 ∧ iter 257 30874593185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3430510354 ↔ P 30874593185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3430510354 ≠ iter k 30874593185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2908: u = 1187 + 2908*4096 = 11912355, B = 6861516562, arrivals 128/258. -/
theorem cell11_arrivals :
    iter 128 6861516562 = 1 ∧ iter 258 61753649057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6861516562 ↔ P 61753649057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 257, value 2. -/
theorem cell11_meet : iter 257 6861516562 = iter 257 61753649057 := by
  decide +kernel
/-- Cell 12 at j = 2908: u = 7331 + 2908*8192 = 23829667, B = 13725888274, arrivals 137/129. -/
theorem cell12_arrivals :
    iter 137 13725888274 = 1 ∧ iter 129 123532994465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13725888274 ↔ P 123532994465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 136, value 2. -/
theorem cell12_meet : iter 136 13725888274 = iter 136 123532994465 := by
  decide +kernel
/-- Cell 13 at j = 2908: u = 3235 + 2908*16384 = 47647907, B = 27445194514, arrivals 176/233. -/
theorem cell13_arrivals :
    iter 176 27445194514 = 1 ∧ iter 233 247006750625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27445194514 ↔ P 247006750625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27445194514 ≠ iter k 247006750625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2908: u = 11427 + 2908*32768 = 95300771, B = 54893244178, arrivals 204/177. -/
theorem cell14_arrivals :
    iter 204 54893244178 = 1 ∧ iter 177 494039197601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54893244178 ↔ P 494039197601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54893244178 ≠ iter k 494039197601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2908: u = 27811 + 2908*131072 = 381185187, B = 219562667794, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 219562667794 = 1 ∧ iter 179 1976064010145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219562667794 ↔ P 1976064010145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 137536742. -/
theorem cell16_meet : iter 36 219562667794 = iter 36 1976064010145 := by
  decide +kernel
/-- Cell 17 at j = 2908: u = 224419 + 2908*262144 = 762539171, B = 439222562578, arrivals 96/207. -/
theorem cell17_arrivals :
    iter 96 439222562578 = 1 ∧ iter 207 3953003063201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439222562578 ↔ P 3953003063201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 439222562578 ≠ iter k 3953003063201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2908: u = 93347 + 2908*524288 = 1524722851, B = 878240362258, arrivals 154/181. -/
theorem cell18_arrivals :
    iter 154 878240362258 = 1 ∧ iter 181 7904163260321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878240362258 ↔ P 7904163260321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 878240362258 ≠ iter k 7904163260321 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2908: u = 409824419 + 2908*452984832 = 1317689715875, B = 758989276344082, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 758989276344082 = 1 ∧ iter 232 6830903487096737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758989276344082 ↔ P 6830903487096737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 101, value 214916033. -/
theorem cell28_meet : iter 101 758989276344082 = iter 101 6830903487096737 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2908: [2, 4, 6, 10, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13404178 ≠ iter k 120637601 ∧
    iter k 53611282 ≠ iter k 482501537 ∧
    iter k 214458130 ≠ iter k 1930123169 ∧
    iter k 3430510354 ≠ iter k 30874593185 ∧
    iter k 27445194514 ≠ iter k 247006750625 ∧
    iter k 54893244178 ≠ iter k 494039197601 ∧
    iter k 439222562578 ≠ iter k 3953003063201 ∧
    iter k 878240362258 ≠ iter k 7904163260321 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2908
