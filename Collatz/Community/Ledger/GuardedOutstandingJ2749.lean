set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2749.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2749, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2749 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2749.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2749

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










/-- Cell 0 at j = 2749: u = 0 + 2749*2 = 5498, B = 3166930, arrivals 71/90. -/
theorem cell0_arrivals :
    iter 71 3166930 = 1 ∧ iter 90 28502369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3166930 ↔ P 28502369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3166930 ≠ iter k 28502369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2749: u = 1 + 2749*4 = 10997, B = 6334354, arrivals 72/202. -/
theorem cell1_arrivals :
    iter 72 6334354 = 1 ∧ iter 202 57009185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6334354 ↔ P 57009185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 201, value 2. -/
theorem cell1_meet : iter 201 6334354 = iter 201 57009185 := by
  decide +kernel
/-- Cell 2 at j = 2749: u = 7 + 2749*8 = 21999, B = 12671506, arrivals 87/176. -/
theorem cell2_arrivals :
    iter 87 12671506 = 1 ∧ iter 176 114043553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12671506 ↔ P 114043553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12671506 ≠ iter k 114043553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2749: u = 11 + 2749*16 = 43995, B = 25341202, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 25341202 = 1 ∧ iter 120 228070817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25341202 ↔ P 228070817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 507971. -/
theorem cell3_meet : iter 31 25341202 = iter 31 228070817 := by
  decide +kernel
/-- Cell 4 at j = 2749: u = 19 + 2749*32 = 87987, B = 50680594, arrivals 105/159. -/
theorem cell4_arrivals :
    iter 105 50680594 = 1 ∧ iter 159 456125345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50680594 ↔ P 456125345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 50680594 = iter 158 456125345 := by
  decide +kernel
/-- Cell 5 at j = 2749: u = 3 + 2749*64 = 175939, B = 101340946, arrivals 190/90. -/
theorem cell5_arrivals :
    iter 190 101340946 = 1 ∧ iter 90 912068513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101340946 ↔ P 912068513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 101340946 = iter 189 912068513 := by
  decide +kernel
/-- Cell 6 at j = 2749: u = 99 + 2749*128 = 351971, B = 202735378, arrivals 218/218. -/
theorem cell6_arrivals :
    iter 218 202735378 = 1 ∧ iter 218 1824618401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202735378 ↔ P 1824618401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 4063871. -/
theorem cell6_meet : iter 31 202735378 = iter 31 1824618401 := by
  decide +kernel
/-- Cell 7 at j = 2749: u = 35 + 2749*256 = 703779, B = 405376786, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 405376786 = 1 ∧ iter 78 3648391073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405376786 ↔ P 3648391073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 51, value 16949. -/
theorem cell7_meet : iter 51 405376786 = iter 51 3648391073 := by
  decide +kernel
/-- Cell 8 at j = 2749: u = 419 + 2749*512 = 1407907, B = 810954514, arrivals 79/109. -/
theorem cell8_arrivals :
    iter 79 810954514 = 1 ∧ iter 109 7298590625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810954514 ↔ P 7298590625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 108, value 2. -/
theorem cell8_meet : iter 108 810954514 = iter 108 7298590625 := by
  decide +kernel
/-- Cell 9 at j = 2749: u = 675 + 2749*1024 = 2815651, B = 1621815058, arrivals 110/110. -/
theorem cell9_arrivals :
    iter 110 1621815058 = 1 ∧ iter 110 14596335521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1621815058 ↔ P 14596335521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 28897418. -/
theorem cell9_meet : iter 28 1621815058 = iter 28 14596335521 := by
  decide +kernel
/-- Cell 10 at j = 2749: u = 163 + 2749*2048 = 5630115, B = 3242946322, arrivals 127/222. -/
theorem cell10_arrivals :
    iter 127 3242946322 = 1 ∧ iter 222 29186516897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3242946322 ↔ P 29186516897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3242946322 ≠ iter k 29186516897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2749: u = 1187 + 2749*4096 = 11261091, B = 6486388498, arrivals 212/128. -/
theorem cell11_arrivals :
    iter 212 6486388498 = 1 ∧ iter 128 58377496481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6486388498 ↔ P 58377496481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 6486388498 = iter 211 58377496481 := by
  decide +kernel
/-- Cell 12 at j = 2749: u = 7331 + 2749*8192 = 22527139, B = 12975632146, arrivals 186/186. -/
theorem cell12_arrivals :
    iter 186 12975632146 = 1 ∧ iter 186 116780689313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12975632146 ↔ P 116780689313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 108, value 776. -/
theorem cell12_meet : iter 108 12975632146 = iter 108 116780689313 := by
  decide +kernel
/-- Cell 13 at j = 2749: u = 3235 + 2749*16384 = 45042851, B = 25944682258, arrivals 103/98. -/
theorem cell13_arrivals :
    iter 103 25944682258 = 1 ∧ iter 98 233502140321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25944682258 ↔ P 233502140321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25944682258 ≠ iter k 233502140321 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2749: u = 11427 + 2749*32768 = 90090659, B = 51892219666, arrivals 188/131. -/
theorem cell14_arrivals :
    iter 188 51892219666 = 1 ∧ iter 131 467029976993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51892219666 ↔ P 467029976993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51892219666 ≠ iter k 467029976993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2749: u = 27811 + 2749*131072 = 360344739, B = 207558569746, arrivals 101/228. -/
theorem cell16_arrivals :
    iter 101 207558569746 = 1 ∧ iter 228 1868027127713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207558569746 ↔ P 1868027127713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 207558569746 ≠ iter k 1868027127713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2749: u = 224419 + 2749*262144 = 720858275, B = 415214366482, arrivals 118/275. -/
theorem cell17_arrivals :
    iter 118 415214366482 = 1 ∧ iter 275 3736929298337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415214366482 ↔ P 3736929298337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 415214366482 ≠ iter k 3736929298337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2749: u = 93347 + 2749*524288 = 1441361059, B = 830223970066, arrivals 135/173. -/
theorem cell18_arrivals :
    iter 135 830223970066 = 1 ∧ iter 173 7472015730593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830223970066 ↔ P 7472015730593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 2. -/
theorem cell18_meet : iter 172 830223970066 = iter 172 7472015730593 := by
  decide +kernel
/-- Cell 28 at j = 2749: u = 409824419 + 2749*452984832 = 1245665127587, B = 717503113490194, arrivals 197/281. -/
theorem cell28_arrivals :
    iter 197 717503113490194 = 1 ∧ iter 281 6457528021411745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717503113490194 ↔ P 6457528021411745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 717503113490194 = iter 280 6457528021411745 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2749: [0, 2, 10, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3166930 ≠ iter k 28502369 ∧
    iter k 12671506 ≠ iter k 114043553 ∧
    iter k 3242946322 ≠ iter k 29186516897 ∧
    iter k 25944682258 ≠ iter k 233502140321 ∧
    iter k 51892219666 ≠ iter k 467029976993 ∧
    iter k 207558569746 ≠ iter k 1868027127713 ∧
    iter k 415214366482 ≠ iter k 3736929298337 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2749
