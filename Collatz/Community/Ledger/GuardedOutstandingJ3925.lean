set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3925.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3925, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3925 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3925.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3925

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










/-- Cell 0 at j = 3925: u = 0 + 3925*2 = 7850, B = 4521682, arrivals 92/146. -/
theorem cell0_arrivals :
    iter 92 4521682 = 1 ∧ iter 146 40695137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4521682 ↔ P 40695137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4521682 = iter 145 40695137 := by
  decide +kernel
/-- Cell 1 at j = 3925: u = 1 + 3925*4 = 15701, B = 9043858, arrivals 109/109. -/
theorem cell1_arrivals :
    iter 109 9043858 = 1 ∧ iter 109 81394721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9043858 ↔ P 81394721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 206732. -/
theorem cell1_meet : iter 53 9043858 = iter 53 81394721 := by
  decide +kernel
/-- Cell 2 at j = 3925: u = 7 + 3925*8 = 31407, B = 18090514, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 18090514 = 1 ∧ iter 121 162814625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18090514 ↔ P 162814625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 61, value 182. -/
theorem cell2_meet : iter 61 18090514 = iter 61 162814625 := by
  decide +kernel
/-- Cell 3 at j = 3925: u = 11 + 3925*16 = 62811, B = 36179218, arrivals 149/122. -/
theorem cell3_arrivals :
    iter 149 36179218 = 1 ∧ iter 122 325612961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36179218 ↔ P 325612961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36179218 ≠ iter k 325612961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3925: u = 19 + 3925*32 = 125619, B = 72356626, arrivals 96/207. -/
theorem cell4_arrivals :
    iter 96 72356626 = 1 ∧ iter 207 651209633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72356626 ↔ P 651209633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72356626 ≠ iter k 651209633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3925: u = 3 + 3925*64 = 251203, B = 144693010, arrivals 97/151. -/
theorem cell5_arrivals :
    iter 97 144693010 = 1 ∧ iter 151 1302237089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144693010 ↔ P 1302237089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 144693010 = iter 150 1302237089 := by
  decide +kernel
/-- Cell 6 at j = 3925: u = 99 + 3925*128 = 502499, B = 289439506, arrivals 209/114. -/
theorem cell6_arrivals :
    iter 209 289439506 = 1 ∧ iter 114 2604955553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289439506 ↔ P 2604955553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 289439506 ≠ iter k 2604955553 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3925: u = 35 + 3925*256 = 1004835, B = 578785042, arrivals 115/126. -/
theorem cell7_arrivals :
    iter 115 578785042 = 1 ∧ iter 126 5209065377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578785042 ↔ P 5209065377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 578785042 ≠ iter k 5209065377 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3925: u = 419 + 3925*512 = 2010019, B = 1157771026, arrivals 119/173. -/
theorem cell8_arrivals :
    iter 119 1157771026 = 1 ∧ iter 173 10419939233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157771026 ↔ P 10419939233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 1157771026 = iter 172 10419939233 := by
  decide +kernel
/-- Cell 9 at j = 3925: u = 675 + 3925*1024 = 4019875, B = 2315448082, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2315448082 = 1 ∧ iter 117 20839032737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2315448082 ↔ P 20839032737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 48896633. -/
theorem cell9_meet : iter 23 2315448082 = iter 23 20839032737 := by
  decide +kernel
/-- Cell 10 at j = 3925: u = 163 + 3925*2048 = 8038563, B = 4630212370, arrivals 175/175. -/
theorem cell10_arrivals :
    iter 175 4630212370 = 1 ∧ iter 175 41671911329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4630212370 ↔ P 41671911329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 85, value 117866. -/
theorem cell10_meet : iter 85 4630212370 = iter 85 41671911329 := by
  decide +kernel
/-- Cell 11 at j = 3925: u = 1187 + 3925*4096 = 16077987, B = 9260920594, arrivals 176/119. -/
theorem cell11_arrivals :
    iter 176 9260920594 = 1 ∧ iter 119 83348285345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9260920594 ↔ P 83348285345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9260920594 ≠ iter k 83348285345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3925: u = 7331 + 3925*8192 = 32160931, B = 18524696338, arrivals 104/223. -/
theorem cell12_arrivals :
    iter 104 18524696338 = 1 ∧ iter 223 166722267041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18524696338 ↔ P 166722267041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18524696338 ≠ iter k 166722267041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3925: u = 3235 + 3925*16384 = 64310435, B = 37042810642, arrivals 235/235. -/
theorem cell13_arrivals :
    iter 235 37042810642 = 1 ∧ iter 235 333385295777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37042810642 ↔ P 333385295777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 128889731. -/
theorem cell13_meet : iter 89 37042810642 = iter 89 333385295777 := by
  decide +kernel
/-- Cell 14 at j = 3925: u = 11427 + 3925*32768 = 128625827, B = 74088476434, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 74088476434 = 1 ∧ iter 187 666796287905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74088476434 ↔ P 666796287905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 95, value 4027961. -/
theorem cell14_meet : iter 95 74088476434 = iter 95 666796287905 := by
  decide +kernel
/-- Cell 16 at j = 3925: u = 27811 + 3925*131072 = 514485411, B = 296343596818, arrivals 135/143. -/
theorem cell16_arrivals :
    iter 135 296343596818 = 1 ∧ iter 143 2667092371361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296343596818 ↔ P 2667092371361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 142, value 2. -/
theorem cell16_meet : iter 142 296343596818 = iter 142 2667092371361 := by
  decide +kernel
/-- Cell 17 at j = 3925: u = 224419 + 3925*262144 = 1029139619, B = 592784420626, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 592784420626 = 1 ∧ iter 182 5335059785633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592784420626 ↔ P 5335059785633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 62, value 980192. -/
theorem cell17_meet : iter 62 592784420626 = iter 62 5335059785633 := by
  decide +kernel
/-- Cell 18 at j = 3925: u = 93347 + 3925*524288 = 2057923747, B = 1185364078354, arrivals 221/221. -/
theorem cell18_arrivals :
    iter 221 1185364078354 = 1 ∧ iter 221 10668276705185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185364078354 ↔ P 10668276705185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 131, value 13457. -/
theorem cell18_meet : iter 131 1185364078354 = iter 131 10668276705185 := by
  decide +kernel
/-- Cell 28 at j = 3925: u = 409824419 + 3925*452984832 = 1778375290019, B = 1024344167051026, arrivals 318/218. -/
theorem cell28_arrivals :
    iter 318 1024344167051026 = 1 ∧ iter 218 9219097503459233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024344167051026 ↔ P 9219097503459233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 317, value 2. -/
theorem cell28_meet : iter 317 1024344167051026 = iter 317 9219097503459233 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3925: [3, 4, 6, 7, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36179218 ≠ iter k 325612961 ∧
    iter k 72356626 ≠ iter k 651209633 ∧
    iter k 289439506 ≠ iter k 2604955553 ∧
    iter k 578785042 ≠ iter k 5209065377 ∧
    iter k 9260920594 ≠ iter k 83348285345 ∧
    iter k 18524696338 ≠ iter k 166722267041 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3925
