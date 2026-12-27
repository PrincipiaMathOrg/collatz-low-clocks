set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1819.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1819, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1819 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1819.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1819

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










/-- Cell 0 at j = 1819: u = 0 + 1819*2 = 3638, B = 2095570, arrivals 118/91. -/
theorem cell0_arrivals :
    iter 118 2095570 = 1 ∧ iter 91 18860129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2095570 ↔ P 18860129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2095570 ≠ iter k 18860129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1819: u = 1 + 1819*4 = 7277, B = 4191634, arrivals 92/176. -/
theorem cell1_arrivals :
    iter 92 4191634 = 1 ∧ iter 176 37724705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4191634 ↔ P 37724705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 175, value 2. -/
theorem cell1_meet : iter 175 4191634 = iter 175 37724705 := by
  decide +kernel
/-- Cell 2 at j = 1819: u = 7 + 1819*8 = 14559, B = 8386066, arrivals 93/120. -/
theorem cell2_arrivals :
    iter 93 8386066 = 1 ∧ iter 120 75474593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8386066 ↔ P 75474593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8386066 ≠ iter k 75474593 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1819: u = 11 + 1819*16 = 29115, B = 16770322, arrivals 151/94. -/
theorem cell3_arrivals :
    iter 151 16770322 = 1 ∧ iter 94 150932897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16770322 ↔ P 150932897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16770322 ≠ iter k 150932897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1819: u = 19 + 1819*32 = 58227, B = 33538834, arrivals 152/122. -/
theorem cell4_arrivals :
    iter 152 33538834 = 1 ∧ iter 122 301849505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33538834 ↔ P 301849505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 33538834 = iter 151 301849505 := by
  decide +kernel
/-- Cell 5 at j = 1819: u = 3 + 1819*64 = 116419, B = 67057426, arrivals 115/96. -/
theorem cell5_arrivals :
    iter 115 67057426 = 1 ∧ iter 96 603516833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67057426 ↔ P 603516833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67057426 ≠ iter k 603516833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1819: u = 99 + 1819*128 = 232931, B = 134168338, arrivals 143/116. -/
theorem cell6_arrivals :
    iter 143 134168338 = 1 ∧ iter 116 1207515041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134168338 ↔ P 1207515041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 134168338 ≠ iter k 1207515041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1819: u = 35 + 1819*256 = 465699, B = 268242706, arrivals 350/201. -/
theorem cell7_arrivals :
    iter 350 268242706 = 1 ∧ iter 201 2414184353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268242706 ↔ P 2414184353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 268242706 ≠ iter k 2414184353 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1819: u = 419 + 1819*512 = 931747, B = 536686354, arrivals 183/202. -/
theorem cell8_arrivals :
    iter 183 536686354 = 1 ∧ iter 202 4830177185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536686354 ↔ P 4830177185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 536686354 ≠ iter k 4830177185 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1819: u = 675 + 1819*1024 = 1863331, B = 1073278738, arrivals 100/165. -/
theorem cell9_arrivals :
    iter 100 1073278738 = 1 ∧ iter 165 9659508641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073278738 ↔ P 9659508641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1073278738 ≠ iter k 9659508641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1819: u = 163 + 1819*2048 = 3725475, B = 2145873682, arrivals 101/242. -/
theorem cell10_arrivals :
    iter 101 2145873682 = 1 ∧ iter 242 19312863137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2145873682 ↔ P 19312863137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2145873682 ≠ iter k 19312863137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1819: u = 1187 + 1819*4096 = 7451811, B = 4292243218, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 4292243218 = 1 ∧ iter 159 38630188961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4292243218 ↔ P 38630188961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 6132143. -/
theorem cell11_meet : iter 57 4292243218 = iter 57 38630188961 := by
  decide +kernel
/-- Cell 12 at j = 1819: u = 7331 + 1819*8192 = 14908579, B = 8587341586, arrivals 168/252. -/
theorem cell12_arrivals :
    iter 168 8587341586 = 1 ∧ iter 252 77286074273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8587341586 ↔ P 77286074273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 251, value 2. -/
theorem cell12_meet : iter 251 8587341586 = iter 251 77286074273 := by
  decide +kernel
/-- Cell 13 at j = 1819: u = 3235 + 1819*16384 = 29805731, B = 17168101138, arrivals 123/218. -/
theorem cell13_arrivals :
    iter 123 17168101138 = 1 ∧ iter 218 154512910241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17168101138 ↔ P 154512910241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17168101138 ≠ iter k 154512910241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1819: u = 11427 + 1819*32768 = 59616419, B = 34339057426, arrivals 189/254. -/
theorem cell14_arrivals :
    iter 189 34339057426 = 1 ∧ iter 254 309051516833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34339057426 ↔ P 309051516833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34339057426 ≠ iter k 309051516833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1819: u = 27811 + 1819*131072 = 238447779, B = 137345920786, arrivals 218/218. -/
theorem cell16_arrivals :
    iter 218 137345920786 = 1 ∧ iter 218 1236113287073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137345920786 ↔ P 1236113287073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 271913609. -/
theorem cell16_meet : iter 28 137345920786 = iter 28 1236113287073 := by
  decide +kernel
/-- Cell 17 at j = 1819: u = 224419 + 1819*262144 = 477064355, B = 274789068562, arrivals 173/192. -/
theorem cell17_arrivals :
    iter 173 274789068562 = 1 ∧ iter 192 2473101617057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274789068562 ↔ P 2473101617057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 274789068562 ≠ iter k 2473101617057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1819: u = 93347 + 1819*524288 = 953773219, B = 549373374226, arrivals 212/212. -/
theorem cell18_arrivals :
    iter 212 549373374226 = 1 ∧ iter 212 4944360368033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549373374226 ↔ P 4944360368033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 5742047. -/
theorem cell18_meet : iter 53 549373374226 = iter 53 4944360368033 := by
  decide +kernel
/-- Cell 28 at j = 1819: u = 409824419 + 1819*452984832 = 824389233827, B = 474848198684434, arrivals 320/255. -/
theorem cell28_arrivals :
    iter 320 474848198684434 = 1 ∧ iter 255 4273633788159905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474848198684434 ↔ P 4273633788159905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 474848198684434 ≠ iter k 4273633788159905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 1819: [0, 2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2095570 ≠ iter k 18860129 ∧
    iter k 8386066 ≠ iter k 75474593 ∧
    iter k 16770322 ≠ iter k 150932897 ∧
    iter k 67057426 ≠ iter k 603516833 ∧
    iter k 134168338 ≠ iter k 1207515041 ∧
    iter k 268242706 ≠ iter k 2414184353 ∧
    iter k 536686354 ≠ iter k 4830177185 ∧
    iter k 1073278738 ≠ iter k 9659508641 ∧
    iter k 2145873682 ≠ iter k 19312863137 ∧
    iter k 17168101138 ≠ iter k 154512910241 ∧
    iter k 34339057426 ≠ iter k 309051516833 ∧
    iter k 274789068562 ≠ iter k 2473101617057 ∧
    iter k 474848198684434 ≠ iter k 4273633788159905 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1819
