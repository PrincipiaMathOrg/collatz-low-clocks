set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 141.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 141, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 141 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 141.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ141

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










/-- Cell 0 at j = 141: u = 0 + 141*2 = 282, B = 162514, arrivals 62/114. -/
theorem cell0_arrivals :
    iter 62 162514 = 1 ∧ iter 114 1462625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162514 ↔ P 1462625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 162514 = iter 113 1462625 := by
  decide +kernel
/-- Cell 1 at j = 141: u = 1 + 141*4 = 565, B = 325522, arrivals 82/147. -/
theorem cell1_arrivals :
    iter 82 325522 = 1 ∧ iter 147 2929697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325522 ↔ P 2929697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 325522 ≠ iter k 2929697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 141: u = 7 + 141*8 = 1135, B = 653842, arrivals 56/121. -/
theorem cell2_arrivals :
    iter 56 653842 = 1 ∧ iter 121 5884577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653842 ↔ P 5884577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 653842 ≠ iter k 5884577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 141: u = 11 + 141*16 = 2267, B = 1305874, arrivals 122/103. -/
theorem cell3_arrivals :
    iter 122 1305874 = 1 ∧ iter 103 11752865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1305874 ↔ P 11752865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1305874 ≠ iter k 11752865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 141: u = 19 + 141*32 = 4531, B = 2609938, arrivals 131/226. -/
theorem cell4_arrivals :
    iter 131 2609938 = 1 ∧ iter 226 23489441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2609938 ↔ P 23489441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2609938 ≠ iter k 23489441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 141: u = 3 + 141*64 = 9027, B = 5199634, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 5199634 = 1 ∧ iter 143 46796705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5199634 ↔ P 46796705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 148403. -/
theorem cell5_meet : iter 40 5199634 = iter 40 46796705 := by
  decide +kernel
/-- Cell 6 at j = 141: u = 99 + 141*128 = 18147, B = 10452754, arrivals 106/182. -/
theorem cell6_arrivals :
    iter 106 10452754 = 1 ∧ iter 182 94074785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10452754 ↔ P 94074785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 10452754 = iter 181 94074785 := by
  decide +kernel
/-- Cell 7 at j = 141: u = 35 + 141*256 = 36131, B = 20811538, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 20811538 = 1 ∧ iter 72 187303841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20811538 ↔ P 187303841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 51, value 2612. -/
theorem cell7_meet : iter 51 20811538 = iter 51 187303841 := by
  decide +kernel
/-- Cell 8 at j = 141: u = 419 + 141*512 = 72611, B = 41824018, arrivals 73/73. -/
theorem cell8_arrivals :
    iter 73 41824018 = 1 ∧ iter 73 376416161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41824018 ↔ P 376416161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 22106. -/
theorem cell8_meet : iter 41 41824018 = iter 41 376416161 := by
  decide +kernel
/-- Cell 9 at j = 141: u = 675 + 141*1024 = 145059, B = 83554066, arrivals 128/147. -/
theorem cell9_arrivals :
    iter 128 83554066 = 1 ∧ iter 147 751986593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83554066 ↔ P 751986593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 83554066 ≠ iter k 751986593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 141: u = 163 + 141*2048 = 288931, B = 166424338, arrivals 91/186. -/
theorem cell10_arrivals :
    iter 91 166424338 = 1 ∧ iter 186 1497819041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166424338 ↔ P 1497819041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 166424338 ≠ iter k 1497819041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 141: u = 1187 + 141*4096 = 578723, B = 333344530, arrivals 157/168. -/
theorem cell11_arrivals :
    iter 157 333344530 = 1 ∧ iter 168 3000100769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333344530 ↔ P 3000100769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 333344530 ≠ iter k 3000100769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 141: u = 7331 + 141*8192 = 1162403, B = 669544210, arrivals 131/207. -/
theorem cell12_arrivals :
    iter 131 669544210 = 1 ∧ iter 207 6025897889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669544210 ↔ P 6025897889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 669544210 = iter 206 6025897889 := by
  decide +kernel
/-- Cell 13 at j = 141: u = 3235 + 141*16384 = 2313379, B = 1332506386, arrivals 97/170. -/
theorem cell13_arrivals :
    iter 97 1332506386 = 1 ∧ iter 170 11992557473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1332506386 ↔ P 11992557473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1332506386 ≠ iter k 11992557473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 141: u = 11427 + 141*32768 = 4631715, B = 2667867922, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 2667867922 = 1 ∧ iter 152 24010811297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2667867922 ↔ P 24010811297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 2713439. -/
theorem cell14_meet : iter 67 2667867922 = iter 67 24010811297 := by
  decide +kernel
/-- Cell 16 at j = 141: u = 27811 + 141*131072 = 18508963, B = 10661162770, arrivals 100/162. -/
theorem cell16_arrivals :
    iter 100 10661162770 = 1 ∧ iter 162 95950464929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10661162770 ↔ P 95950464929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 10661162770 = iter 161 95950464929 := by
  decide +kernel
/-- Cell 17 at j = 141: u = 224419 + 141*262144 = 37186723, B = 21419552530, arrivals 117/239. -/
theorem cell17_arrivals :
    iter 117 21419552530 = 1 ∧ iter 239 192775972769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21419552530 ↔ P 192775972769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 21419552530 = iter 238 192775972769 := by
  decide +kernel
/-- Cell 18 at j = 141: u = 93347 + 141*524288 = 74017955, B = 42634342162, arrivals 156/167. -/
theorem cell18_arrivals :
    iter 156 42634342162 = 1 ∧ iter 167 383709079457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42634342162 ↔ P 383709079457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 42634342162 ≠ iter k 383709079457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 141: u = 409824419 + 141*452984832 = 64280685731, B = 37025674981138, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 37025674981138 = 1 ∧ iter 218 333231074830241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37025674981138 ↔ P 333231074830241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 172, value 668. -/
theorem cell28_meet : iter 172 37025674981138 = iter 172 333231074830241 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 141: [1, 2, 3, 4, 9, 10, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 325522 ≠ iter k 2929697 ∧
    iter k 653842 ≠ iter k 5884577 ∧
    iter k 1305874 ≠ iter k 11752865 ∧
    iter k 2609938 ≠ iter k 23489441 ∧
    iter k 83554066 ≠ iter k 751986593 ∧
    iter k 166424338 ≠ iter k 1497819041 ∧
    iter k 333344530 ≠ iter k 3000100769 ∧
    iter k 1332506386 ≠ iter k 11992557473 ∧
    iter k 42634342162 ≠ iter k 383709079457 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ141
