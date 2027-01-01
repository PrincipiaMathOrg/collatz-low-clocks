set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1855.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1855, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1855 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1855.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1855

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










/-- Cell 0 at j = 1855: u = 0 + 1855*2 = 3710, B = 2137042, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 2137042 = 1 ∧ iter 91 19233377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2137042 ↔ P 19233377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 34310. -/
theorem cell0_meet : iter 44 2137042 = iter 44 19233377 := by
  decide +kernel
/-- Cell 1 at j = 1855: u = 1 + 1855*4 = 7421, B = 4274578, arrivals 157/157. -/
theorem cell1_arrivals :
    iter 157 4274578 = 1 ∧ iter 157 38471201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4274578 ↔ P 38471201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 81335. -/
theorem cell1_meet : iter 39 4274578 = iter 39 38471201 := by
  decide +kernel
/-- Cell 2 at j = 1855: u = 7 + 1855*8 = 14847, B = 8551954, arrivals 158/158. -/
theorem cell2_arrivals :
    iter 158 8551954 = 1 ∧ iter 158 76967585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8551954 ↔ P 76967585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 25, value 406343. -/
theorem cell2_meet : iter 25 8551954 = iter 25 76967585 := by
  decide +kernel
/-- Cell 3 at j = 1855: u = 11 + 1855*16 = 29691, B = 17102098, arrivals 102/197. -/
theorem cell3_arrivals :
    iter 102 17102098 = 1 ∧ iter 197 153918881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17102098 ↔ P 153918881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17102098 ≠ iter k 153918881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1855: u = 19 + 1855*32 = 59379, B = 34202386, arrivals 60/87. -/
theorem cell4_arrivals :
    iter 60 34202386 = 1 ∧ iter 87 307821473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34202386 ↔ P 307821473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34202386 ≠ iter k 307821473 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1855: u = 3 + 1855*64 = 118723, B = 68384530, arrivals 188/104. -/
theorem cell5_arrivals :
    iter 188 68384530 = 1 ∧ iter 104 615460769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68384530 ↔ P 615460769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 187, value 2. -/
theorem cell5_meet : iter 187 68384530 = iter 187 615460769 := by
  decide +kernel
/-- Cell 6 at j = 1855: u = 99 + 1855*128 = 237539, B = 136822546, arrivals 200/89. -/
theorem cell6_arrivals :
    iter 200 136822546 = 1 ∧ iter 89 1231402913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136822546 ↔ P 1231402913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 136822546 ≠ iter k 1231402913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1855: u = 35 + 1855*256 = 474915, B = 273551122, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 273551122 = 1 ∧ iter 174 2461960097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273551122 ↔ P 2461960097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 61618502. -/
theorem cell7_meet : iter 18 273551122 = iter 18 2461960097 := by
  decide +kernel
/-- Cell 8 at j = 1855: u = 419 + 1855*512 = 950179, B = 547303186, arrivals 91/145. -/
theorem cell8_arrivals :
    iter 91 547303186 = 1 ∧ iter 145 4925728673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547303186 ↔ P 4925728673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 144, value 2. -/
theorem cell8_meet : iter 144 547303186 = iter 144 4925728673 := by
  decide +kernel
/-- Cell 9 at j = 1855: u = 675 + 1855*1024 = 1900195, B = 1094512402, arrivals 184/203. -/
theorem cell9_arrivals :
    iter 184 1094512402 = 1 ∧ iter 203 9850611617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094512402 ↔ P 9850611617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1094512402 ≠ iter k 9850611617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1855: u = 163 + 1855*2048 = 3799203, B = 2188341010, arrivals 193/147. -/
theorem cell10_arrivals :
    iter 193 2188341010 = 1 ∧ iter 147 19695069089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2188341010 ↔ P 19695069089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 2188341010 = iter 192 19695069089 := by
  decide +kernel
/-- Cell 11 at j = 1855: u = 1187 + 1855*4096 = 7599267, B = 4377177874, arrivals 194/232. -/
theorem cell11_arrivals :
    iter 194 4377177874 = 1 ∧ iter 232 39394600865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4377177874 ↔ P 39394600865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 231, value 2. -/
theorem cell11_meet : iter 231 4377177874 = iter 231 39394600865 := by
  decide +kernel
/-- Cell 12 at j = 1855: u = 7331 + 1855*8192 = 15203491, B = 8757210898, arrivals 111/206. -/
theorem cell12_arrivals :
    iter 111 8757210898 = 1 ∧ iter 206 78814898081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8757210898 ↔ P 78814898081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8757210898 ≠ iter k 78814898081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1855: u = 3235 + 1855*16384 = 30395555, B = 17507839762, arrivals 112/134. -/
theorem cell13_arrivals :
    iter 112 17507839762 = 1 ∧ iter 134 157570557857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17507839762 ↔ P 157570557857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 133, value 2. -/
theorem cell13_meet : iter 133 17507839762 = iter 133 157570557857 := by
  decide +kernel
/-- Cell 14 at j = 1855: u = 11427 + 1855*32768 = 60796067, B = 35018534674, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 35018534674 = 1 ∧ iter 151 315166812065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35018534674 ↔ P 315166812065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 75, value 3756449. -/
theorem cell14_meet : iter 75 35018534674 = iter 75 315166812065 := by
  decide +kernel
/-- Cell 16 at j = 1855: u = 27811 + 1855*131072 = 243166371, B = 140063829778, arrivals 172/167. -/
theorem cell16_arrivals :
    iter 172 140063829778 = 1 ∧ iter 167 1260574468001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140063829778 ↔ P 1260574468001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 140063829778 ≠ iter k 1260574468001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1855: u = 224419 + 1855*262144 = 486501539, B = 280224886546, arrivals 211/295. -/
theorem cell17_arrivals :
    iter 211 280224886546 = 1 ∧ iter 295 2522023978913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280224886546 ↔ P 2522023978913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 294, value 2. -/
theorem cell17_meet : iter 294 280224886546 = iter 294 2522023978913 := by
  decide +kernel
/-- Cell 18 at j = 1855: u = 93347 + 1855*524288 = 972647587, B = 560245010194, arrivals 117/185. -/
theorem cell18_arrivals :
    iter 117 560245010194 = 1 ∧ iter 185 5042205091745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560245010194 ↔ P 5042205091745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 560245010194 = iter 184 5042205091745 := by
  decide +kernel
/-- Cell 28 at j = 1855: u = 409824419 + 1855*452984832 = 840696687779, B = 484241292160786, arrivals 190/244. -/
theorem cell28_arrivals :
    iter 190 484241292160786 = 1 ∧ iter 244 4358171629447073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484241292160786 ↔ P 4358171629447073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 484241292160786 = iter 243 4358171629447073 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1855: [3, 4, 6, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17102098 ≠ iter k 153918881 ∧
    iter k 34202386 ≠ iter k 307821473 ∧
    iter k 136822546 ≠ iter k 1231402913 ∧
    iter k 1094512402 ≠ iter k 9850611617 ∧
    iter k 8757210898 ≠ iter k 78814898081 ∧
    iter k 140063829778 ≠ iter k 1260574468001 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1855
