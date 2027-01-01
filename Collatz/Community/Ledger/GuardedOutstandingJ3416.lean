set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3416.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3416, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3416 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3416.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3416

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










/-- Cell 0 at j = 3416: u = 0 + 3416*2 = 6832, B = 3935314, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 3935314 = 1 ∧ iter 98 35417825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3935314 ↔ P 35417825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 48, value 959546. -/
theorem cell0_meet : iter 48 3935314 = iter 48 35417825 := by
  decide +kernel
/-- Cell 1 at j = 3416: u = 1 + 3416*4 = 13665, B = 7871122, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 7871122 = 1 ∧ iter 77 70840097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7871122 ↔ P 70840097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 29585. -/
theorem cell1_meet : iter 35 7871122 = iter 35 70840097 := by
  decide +kernel
/-- Cell 2 at j = 3416: u = 7 + 3416*8 = 27335, B = 15745042, arrivals 78/181. -/
theorem cell2_arrivals :
    iter 78 15745042 = 1 ∧ iter 181 141705377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15745042 ↔ P 141705377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15745042 ≠ iter k 141705377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3416: u = 11 + 3416*16 = 54667, B = 31488274, arrivals 101/79. -/
theorem cell3_arrivals :
    iter 101 31488274 = 1 ∧ iter 79 283394465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31488274 ↔ P 283394465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 2. -/
theorem cell3_meet : iter 100 31488274 = iter 100 283394465 := by
  decide +kernel
/-- Cell 4 at j = 3416: u = 19 + 3416*32 = 109331, B = 62974738, arrivals 172/172. -/
theorem cell4_arrivals :
    iter 172 62974738 = 1 ∧ iter 172 566772641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62974738 ↔ P 566772641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 3989621. -/
theorem cell4_meet : iter 23 62974738 = iter 23 566772641 := by
  decide +kernel
/-- Cell 5 at j = 3416: u = 3 + 3416*64 = 218627, B = 125929234, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 125929234 = 1 ∧ iter 108 1133363105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125929234 ↔ P 1133363105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 56, value 359822. -/
theorem cell5_meet : iter 56 125929234 = iter 56 1133363105 := by
  decide +kernel
/-- Cell 6 at j = 3416: u = 99 + 3416*128 = 437347, B = 251911954, arrivals 90/204. -/
theorem cell6_arrivals :
    iter 90 251911954 = 1 ∧ iter 204 2267207585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251911954 ↔ P 2267207585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 251911954 = iter 203 2267207585 := by
  decide +kernel
/-- Cell 7 at j = 3416: u = 35 + 3416*256 = 874531, B = 503729938, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 503729938 = 1 ∧ iter 83 4533569441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503729938 ↔ P 4533569441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50429873. -/
theorem cell7_meet : iter 16 503729938 = iter 16 4533569441 := by
  decide +kernel
/-- Cell 8 at j = 3416: u = 419 + 3416*512 = 1749411, B = 1007660818, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 1007660818 = 1 ∧ iter 122 9068947361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007660818 ↔ P 9068947361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 75659897. -/
theorem cell8_meet : iter 18 1007660818 = iter 18 9068947361 := by
  decide +kernel
/-- Cell 9 at j = 3416: u = 675 + 3416*1024 = 3498659, B = 2015227666, arrivals 169/123. -/
theorem cell9_arrivals :
    iter 169 2015227666 = 1 ∧ iter 123 18137048993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2015227666 ↔ P 18137048993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 2015227666 = iter 168 18137048993 := by
  decide +kernel
/-- Cell 10 at j = 3416: u = 163 + 3416*2048 = 6996131, B = 4029771538, arrivals 86/254. -/
theorem cell10_arrivals :
    iter 86 4029771538 = 1 ∧ iter 254 36267943841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4029771538 ↔ P 36267943841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 253, value 2. -/
theorem cell10_meet : iter 253 4029771538 = iter 253 36267943841 := by
  decide +kernel
/-- Cell 11 at j = 3416: u = 1187 + 3416*4096 = 13993123, B = 8060038930, arrivals 109/144. -/
theorem cell11_arrivals :
    iter 109 8060038930 = 1 ∧ iter 144 72540350369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8060038930 ↔ P 72540350369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8060038930 ≠ iter k 72540350369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3416: u = 7331 + 3416*8192 = 27991203, B = 16122933010, arrivals 142/210. -/
theorem cell12_arrivals :
    iter 142 16122933010 = 1 ∧ iter 210 145106397089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16122933010 ↔ P 145106397089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 16122933010 = iter 209 145106397089 := by
  decide +kernel
/-- Cell 13 at j = 3416: u = 3235 + 3416*16384 = 55970979, B = 32239283986, arrivals 284/211. -/
theorem cell13_arrivals :
    iter 284 32239283986 = 1 ∧ iter 211 290153555873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32239283986 ↔ P 290153555873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32239283986 ≠ iter k 290153555873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3416: u = 11427 + 3416*32768 = 111946915, B = 64481423122, arrivals 201/285. -/
theorem cell14_arrivals :
    iter 201 64481423122 = 1 ∧ iter 285 580332808097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64481423122 ↔ P 580332808097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 284, value 2. -/
theorem cell14_meet : iter 284 64481423122 = iter 284 580332808097 := by
  decide +kernel
/-- Cell 16 at j = 3416: u = 27811 + 3416*131072 = 447769763, B = 257915383570, arrivals 222/195. -/
theorem cell16_arrivals :
    iter 222 257915383570 = 1 ∧ iter 195 2321238452129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257915383570 ↔ P 2321238452129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 257915383570 ≠ iter k 2321238452129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3416: u = 224419 + 3416*262144 = 895708323, B = 515927994130, arrivals 131/231. -/
theorem cell17_arrivals :
    iter 131 515927994130 = 1 ∧ iter 231 4643351947169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515927994130 ↔ P 4643351947169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 515927994130 = iter 230 4643351947169 := by
  decide +kernel
/-- Cell 18 at j = 3416: u = 93347 + 3416*524288 = 1791061155, B = 1031651225362, arrivals 94/243. -/
theorem cell18_arrivals :
    iter 94 1031651225362 = 1 ∧ iter 243 9284861028257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031651225362 ↔ P 9284861028257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1031651225362 ≠ iter k 9284861028257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3416: u = 409824419 + 3416*452984832 = 1547806010531, B = 891536262065938, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 891536262065938 = 1 ∧ iter 202 8023826358593441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891536262065938 ↔ P 8023826358593441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 209425958390. -/
theorem cell28_meet : iter 39 891536262065938 = iter 39 8023826358593441 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3416: [2, 11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15745042 ≠ iter k 141705377 ∧
    iter k 8060038930 ≠ iter k 72540350369 ∧
    iter k 32239283986 ≠ iter k 290153555873 ∧
    iter k 257915383570 ≠ iter k 2321238452129 ∧
    iter k 1031651225362 ≠ iter k 9284861028257 :=
  ⟨cell2_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3416
