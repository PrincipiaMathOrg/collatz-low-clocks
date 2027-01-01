set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 731.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 731, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 731 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 731.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ731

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










/-- Cell 0 at j = 731: u = 0 + 731*2 = 1462, B = 842194, arrivals 142/96. -/
theorem cell0_arrivals :
    iter 142 842194 = 1 ∧ iter 96 7579745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842194 ↔ P 7579745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 842194 = iter 141 7579745 := by
  decide +kernel
/-- Cell 1 at j = 731: u = 1 + 731*4 = 2925, B = 1684882, arrivals 59/73. -/
theorem cell1_arrivals :
    iter 59 1684882 = 1 ∧ iter 73 15163937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1684882 ↔ P 15163937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 72, value 2. -/
theorem cell1_meet : iter 72 1684882 = iter 72 15163937 := by
  decide +kernel
/-- Cell 2 at j = 731: u = 7 + 731*8 = 5855, B = 3372562, arrivals 136/109. -/
theorem cell2_arrivals :
    iter 136 3372562 = 1 ∧ iter 109 30353057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3372562 ↔ P 30353057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3372562 ≠ iter k 30353057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 731: u = 11 + 731*16 = 11707, B = 6743314, arrivals 75/183. -/
theorem cell3_arrivals :
    iter 75 6743314 = 1 ∧ iter 183 60689825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6743314 ↔ P 60689825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 182, value 2. -/
theorem cell3_meet : iter 182 6743314 = iter 182 60689825 := by
  decide +kernel
/-- Cell 4 at j = 731: u = 19 + 731*32 = 23411, B = 13484818, arrivals 76/184. -/
theorem cell4_arrivals :
    iter 76 13484818 = 1 ∧ iter 184 121363361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13484818 ↔ P 121363361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 13484818 = iter 183 121363361 := by
  decide +kernel
/-- Cell 5 at j = 731: u = 3 + 731*64 = 46787, B = 26949394, arrivals 77/101. -/
theorem cell5_arrivals :
    iter 77 26949394 = 1 ∧ iter 101 242544545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26949394 ↔ P 242544545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 100, value 2. -/
theorem cell5_meet : iter 100 26949394 = iter 100 242544545 := by
  decide +kernel
/-- Cell 6 at j = 731: u = 99 + 731*128 = 93667, B = 53952274, arrivals 148/140. -/
theorem cell6_arrivals :
    iter 148 53952274 = 1 ∧ iter 140 485570465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53952274 ↔ P 485570465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 147, value 2. -/
theorem cell6_meet : iter 147 53952274 = iter 147 485570465 := by
  decide +kernel
/-- Cell 7 at j = 731: u = 35 + 731*256 = 187171, B = 107810578, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 107810578 = 1 ∧ iter 179 970295201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107810578 ↔ P 970295201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 122941658. -/
theorem cell7_meet : iter 22 107810578 = iter 22 970295201 := by
  decide +kernel
/-- Cell 8 at j = 731: u = 419 + 731*512 = 374691, B = 215822098, arrivals 80/207. -/
theorem cell8_arrivals :
    iter 80 215822098 = 1 ∧ iter 207 1942398881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215822098 ↔ P 1942398881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 215822098 ≠ iter k 1942398881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 731: u = 675 + 731*1024 = 749219, B = 431550226, arrivals 216/97. -/
theorem cell9_arrivals :
    iter 216 431550226 = 1 ∧ iter 97 3883952033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431550226 ↔ P 3883952033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 431550226 ≠ iter k 3883952033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 731: u = 163 + 731*2048 = 1497251, B = 862416658, arrivals 152/114. -/
theorem cell10_arrivals :
    iter 152 862416658 = 1 ∧ iter 114 7761749921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862416658 ↔ P 7761749921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 862416658 = iter 151 7761749921 := by
  decide +kernel
/-- Cell 11 at j = 731: u = 1187 + 731*4096 = 2995363, B = 1725329170, arrivals 156/183. -/
theorem cell11_arrivals :
    iter 156 1725329170 = 1 ∧ iter 183 15527962529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1725329170 ↔ P 15527962529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1725329170 ≠ iter k 15527962529 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 731: u = 7331 + 731*8192 = 5995683, B = 3453513490, arrivals 154/257. -/
theorem cell12_arrivals :
    iter 154 3453513490 = 1 ∧ iter 257 31081621409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3453513490 ↔ P 31081621409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3453513490 ≠ iter k 31081621409 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 731: u = 3235 + 731*16384 = 11979939, B = 6900444946, arrivals 193/101. -/
theorem cell13_arrivals :
    iter 193 6900444946 = 1 ∧ iter 101 62104004513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6900444946 ↔ P 62104004513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 6900444946 = iter 192 62104004513 := by
  decide +kernel
/-- Cell 14 at j = 731: u = 11427 + 731*32768 = 23964835, B = 13803745042, arrivals 121/259. -/
theorem cell14_arrivals :
    iter 121 13803745042 = 1 ∧ iter 259 124233705377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13803745042 ↔ P 124233705377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 258, value 2. -/
theorem cell14_meet : iter 258 13803745042 = iter 258 124233705377 := by
  decide +kernel
/-- Cell 16 at j = 731: u = 27811 + 731*131072 = 95841443, B = 55204671250, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 55204671250 = 1 ∧ iter 169 496842041249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55204671250 ↔ P 496842041249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 109292663. -/
theorem cell16_meet : iter 28 55204671250 = iter 28 496842041249 := by
  decide +kernel
/-- Cell 17 at j = 731: u = 224419 + 731*262144 = 191851683, B = 110506569490, arrivals 159/159. -/
theorem cell17_arrivals :
    iter 159 110506569490 = 1 ∧ iter 159 994559125409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110506569490 ↔ P 994559125409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 108, value 19802. -/
theorem cell17_meet : iter 108 110506569490 = iter 108 994559125409 := by
  decide +kernel
/-- Cell 18 at j = 731: u = 93347 + 731*524288 = 383347875, B = 220808376082, arrivals 90/301. -/
theorem cell18_arrivals :
    iter 90 220808376082 = 1 ∧ iter 301 1987275384737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220808376082 ↔ P 1987275384737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 220808376082 ≠ iter k 1987275384737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 731: u = 409824419 + 731*452984832 = 331541736611, B = 190968040288018, arrivals 179/230. -/
theorem cell28_arrivals :
    iter 179 190968040288018 = 1 ∧ iter 230 1718712362592161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190968040288018 ↔ P 1718712362592161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 190968040288018 ≠ iter k 1718712362592161 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 731: [2, 8, 9, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3372562 ≠ iter k 30353057 ∧
    iter k 215822098 ≠ iter k 1942398881 ∧
    iter k 431550226 ≠ iter k 3883952033 ∧
    iter k 1725329170 ≠ iter k 15527962529 ∧
    iter k 3453513490 ≠ iter k 31081621409 ∧
    iter k 220808376082 ≠ iter k 1987275384737 ∧
    iter k 190968040288018 ≠ iter k 1718712362592161 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ731
