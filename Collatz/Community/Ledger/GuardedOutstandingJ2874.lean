set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2874.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2874, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2874 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2874.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2874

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










/-- Cell 0 at j = 2874: u = 0 + 2874*2 = 5748, B = 3310930, arrivals 98/201. -/
theorem cell0_arrivals :
    iter 98 3310930 = 1 ∧ iter 201 29798369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3310930 ↔ P 29798369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3310930 ≠ iter k 29798369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2874: u = 1 + 2874*4 = 11497, B = 6622354, arrivals 248/64. -/
theorem cell1_arrivals :
    iter 248 6622354 = 1 ∧ iter 64 59601185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6622354 ↔ P 59601185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 247, value 2. -/
theorem cell1_meet : iter 247 6622354 = iter 247 59601185 := by
  decide +kernel
/-- Cell 2 at j = 2874: u = 7 + 2874*8 = 22999, B = 13247506, arrivals 100/184. -/
theorem cell2_arrivals :
    iter 100 13247506 = 1 ∧ iter 184 119227553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13247506 ↔ P 119227553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 13247506 = iter 183 119227553 := by
  decide +kernel
/-- Cell 3 at j = 2874: u = 11 + 2874*16 = 45995, B = 26493202, arrivals 66/120. -/
theorem cell3_arrivals :
    iter 66 26493202 = 1 ∧ iter 120 238438817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26493202 ↔ P 238438817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 2. -/
theorem cell3_meet : iter 119 26493202 = iter 119 238438817 := by
  decide +kernel
/-- Cell 4 at j = 2874: u = 19 + 2874*32 = 91987, B = 52984594, arrivals 64/205. -/
theorem cell4_arrivals :
    iter 64 52984594 = 1 ∧ iter 205 476861345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52984594 ↔ P 476861345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52984594 ≠ iter k 476861345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2874: u = 3 + 2874*64 = 183939, B = 105948946, arrivals 206/206. -/
theorem cell5_arrivals :
    iter 206 105948946 = 1 ∧ iter 206 953540513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105948946 ↔ P 953540513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 38227808. -/
theorem cell5_meet : iter 30 105948946 = iter 30 953540513 := by
  decide +kernel
/-- Cell 6 at j = 2874: u = 99 + 2874*128 = 367971, B = 211951378, arrivals 104/161. -/
theorem cell6_arrivals :
    iter 104 211951378 = 1 ∧ iter 161 1907562401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211951378 ↔ P 1907562401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 211951378 ≠ iter k 1907562401 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2874: u = 35 + 2874*256 = 735779, B = 423808786, arrivals 170/132. -/
theorem cell7_arrivals :
    iter 170 423808786 = 1 ∧ iter 132 3814279073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423808786 ↔ P 3814279073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 423808786 = iter 169 3814279073 := by
  decide +kernel
/-- Cell 8 at j = 2874: u = 419 + 2874*512 = 1471907, B = 847818514, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 847818514 = 1 ∧ iter 106 7630366625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847818514 ↔ P 7630366625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 44, value 4537034. -/
theorem cell8_meet : iter 44 847818514 = iter 44 7630366625 := by
  decide +kernel
/-- Cell 9 at j = 2874: u = 675 + 2874*1024 = 2943651, B = 1695543058, arrivals 126/248. -/
theorem cell9_arrivals :
    iter 126 1695543058 = 1 ∧ iter 248 15259887521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1695543058 ↔ P 15259887521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 247, value 2. -/
theorem cell9_meet : iter 247 1695543058 = iter 247 15259887521 := by
  decide +kernel
/-- Cell 10 at j = 2874: u = 163 + 2874*2048 = 5886115, B = 3390402322, arrivals 219/108. -/
theorem cell10_arrivals :
    iter 219 3390402322 = 1 ∧ iter 108 30513620897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3390402322 ↔ P 30513620897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3390402322 ≠ iter k 30513620897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2874: u = 1187 + 2874*4096 = 11773091, B = 6781300498, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 6781300498 = 1 ∧ iter 136 61031704481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6781300498 ↔ P 61031704481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 271864937. -/
theorem cell11_meet : iter 30 6781300498 = iter 30 61031704481 := by
  decide +kernel
/-- Cell 12 at j = 2874: u = 7331 + 2874*8192 = 23551139, B = 13565456146, arrivals 121/110. -/
theorem cell12_arrivals :
    iter 121 13565456146 = 1 ∧ iter 110 122089105313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13565456146 ↔ P 122089105313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13565456146 ≠ iter k 122089105313 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2874: u = 3235 + 2874*16384 = 47090851, B = 27124330258, arrivals 260/222. -/
theorem cell13_arrivals :
    iter 260 27124330258 = 1 ∧ iter 222 244118972321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27124330258 ↔ P 244118972321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 259, value 2. -/
theorem cell13_meet : iter 259 27124330258 = iter 259 244118972321 := by
  decide +kernel
/-- Cell 14 at j = 2874: u = 11427 + 2874*32768 = 94186659, B = 54251515666, arrivals 139/318. -/
theorem cell14_arrivals :
    iter 139 54251515666 = 1 ∧ iter 318 488263640993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54251515666 ↔ P 488263640993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54251515666 ≠ iter k 488263640993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2874: u = 27811 + 2874*131072 = 376728739, B = 216995753746, arrivals 263/263. -/
theorem cell16_arrivals :
    iter 263 216995753746 = 1 ∧ iter 263 1952961783713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216995753746 ↔ P 1952961783713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 10345421. -/
theorem cell16_meet : iter 73 216995753746 = iter 73 1952961783713 := by
  decide +kernel
/-- Cell 17 at j = 2874: u = 224419 + 2874*262144 = 753626275, B = 434088734482, arrivals 172/199. -/
theorem cell17_arrivals :
    iter 172 434088734482 = 1 ∧ iter 199 3906798610337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434088734482 ↔ P 3906798610337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 434088734482 ≠ iter k 3906798610337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2874: u = 93347 + 2874*524288 = 1506897059, B = 867972706066, arrivals 230/219. -/
theorem cell18_arrivals :
    iter 230 867972706066 = 1 ∧ iter 219 7811754354593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867972706066 ↔ P 7811754354593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 867972706066 ≠ iter k 7811754354593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2874: u = 409824419 + 2874*452984832 = 1302288231587, B = 750118021394194, arrivals 186/232. -/
theorem cell28_arrivals :
    iter 186 750118021394194 = 1 ∧ iter 232 6751062192547745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750118021394194 ↔ P 6751062192547745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 750118021394194 = iter 231 6751062192547745 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2874: [0, 4, 6, 10, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3310930 ≠ iter k 29798369 ∧
    iter k 52984594 ≠ iter k 476861345 ∧
    iter k 211951378 ≠ iter k 1907562401 ∧
    iter k 3390402322 ≠ iter k 30513620897 ∧
    iter k 13565456146 ≠ iter k 122089105313 ∧
    iter k 54251515666 ≠ iter k 488263640993 ∧
    iter k 434088734482 ≠ iter k 3906798610337 ∧
    iter k 867972706066 ≠ iter k 7811754354593 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2874
