set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2808.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2808, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2808 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2808.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2808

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










/-- Cell 0 at j = 2808: u = 0 + 2808*2 = 5616, B = 3234898, arrivals 201/136. -/
theorem cell0_arrivals :
    iter 201 3234898 = 1 ∧ iter 136 29114081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3234898 ↔ P 29114081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3234898 ≠ iter k 29114081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2808: u = 1 + 2808*4 = 11233, B = 6470290, arrivals 156/118. -/
theorem cell1_arrivals :
    iter 156 6470290 = 1 ∧ iter 118 58232609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6470290 ↔ P 58232609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6470290 = iter 155 58232609 := by
  decide +kernel
/-- Cell 2 at j = 2808: u = 7 + 2808*8 = 22471, B = 12943378, arrivals 81/203. -/
theorem cell2_arrivals :
    iter 81 12943378 = 1 ∧ iter 203 116490401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12943378 ↔ P 116490401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 202, value 2. -/
theorem cell2_meet : iter 202 12943378 = iter 202 116490401 := by
  decide +kernel
/-- Cell 3 at j = 2808: u = 11 + 2808*16 = 44939, B = 25884946, arrivals 158/158. -/
theorem cell3_arrivals :
    iter 158 25884946 = 1 ∧ iter 158 232964513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25884946 ↔ P 232964513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 22214. -/
theorem cell3_meet : iter 72 25884946 = iter 72 232964513 := by
  decide +kernel
/-- Cell 4 at j = 2808: u = 19 + 2808*32 = 89875, B = 51768082, arrivals 86/159. -/
theorem cell4_arrivals :
    iter 86 51768082 = 1 ∧ iter 159 465912737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51768082 ↔ P 465912737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51768082 ≠ iter k 465912737 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2808: u = 3 + 2808*64 = 179715, B = 103515922, arrivals 206/160. -/
theorem cell5_arrivals :
    iter 206 103515922 = 1 ∧ iter 160 931643297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103515922 ↔ P 931643297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 205, value 2. -/
theorem cell5_meet : iter 205 103515922 = iter 205 931643297 := by
  decide +kernel
/-- Cell 6 at j = 2808: u = 99 + 2808*128 = 359523, B = 207085330, arrivals 161/207. -/
theorem cell6_arrivals :
    iter 161 207085330 = 1 ∧ iter 207 1863767969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207085330 ↔ P 1863767969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 206, value 2. -/
theorem cell6_meet : iter 206 207085330 = iter 206 1863767969 := by
  decide +kernel
/-- Cell 7 at j = 2808: u = 35 + 2808*256 = 718883, B = 414076690, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 414076690 = 1 ∧ iter 143 3726690209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414076690 ↔ P 3726690209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41454425. -/
theorem cell7_meet : iter 16 414076690 = iter 16 3726690209 := by
  decide +kernel
/-- Cell 8 at j = 2808: u = 419 + 2808*512 = 1438115, B = 828354322, arrivals 163/163. -/
theorem cell8_arrivals :
    iter 163 828354322 = 1 ∧ iter 163 7455188897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828354322 ↔ P 7455188897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 62196725. -/
theorem cell8_meet : iter 18 828354322 = iter 18 7455188897 := by
  decide +kernel
/-- Cell 9 at j = 2808: u = 675 + 2808*1024 = 2876067, B = 1656614674, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1656614674 = 1 ∧ iter 172 14909532065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1656614674 ↔ P 14909532065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 15760433. -/
theorem cell9_meet : iter 40 1656614674 = iter 40 14909532065 := by
  decide +kernel
/-- Cell 10 at j = 2808: u = 163 + 2808*2048 = 5750947, B = 3312545554, arrivals 89/173. -/
theorem cell10_arrivals :
    iter 89 3312545554 = 1 ∧ iter 173 29812909985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3312545554 ↔ P 29812909985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3312545554 = iter 172 29812909985 := by
  decide +kernel
/-- Cell 11 at j = 2808: u = 1187 + 2808*4096 = 11502755, B = 6625586962, arrivals 223/147. -/
theorem cell11_arrivals :
    iter 223 6625586962 = 1 ∧ iter 147 59630282657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6625586962 ↔ P 59630282657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 222, value 2. -/
theorem cell11_meet : iter 222 6625586962 = iter 222 59630282657 := by
  decide +kernel
/-- Cell 12 at j = 2808: u = 7331 + 2808*8192 = 23010467, B = 13254029074, arrivals 213/213. -/
theorem cell12_arrivals :
    iter 213 13254029074 = 1 ∧ iter 213 119286261665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13254029074 ↔ P 119286261665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 100, value 202664. -/
theorem cell12_meet : iter 100 13254029074 = iter 100 119286261665 := by
  decide +kernel
/-- Cell 13 at j = 2808: u = 3235 + 2808*16384 = 46009507, B = 26501476114, arrivals 206/225. -/
theorem cell13_arrivals :
    iter 206 26501476114 = 1 ∧ iter 225 238513285025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26501476114 ↔ P 238513285025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26501476114 ≠ iter k 238513285025 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2808: u = 11427 + 2808*32768 = 92023971, B = 53005807378, arrivals 150/245. -/
theorem cell14_arrivals :
    iter 150 53005807378 = 1 ∧ iter 245 477052266401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53005807378 ↔ P 477052266401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53005807378 ≠ iter k 477052266401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2808: u = 27811 + 2808*131072 = 368077987, B = 212012920594, arrivals 147/247. -/
theorem cell16_arrivals :
    iter 147 212012920594 = 1 ∧ iter 247 1908116285345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212012920594 ↔ P 1908116285345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 246, value 2. -/
theorem cell16_meet : iter 246 212012920594 = iter 246 1908116285345 := by
  decide +kernel
/-- Cell 17 at j = 2808: u = 224419 + 2808*262144 = 736324771, B = 424123068178, arrivals 172/148. -/
theorem cell17_arrivals :
    iter 172 424123068178 = 1 ∧ iter 148 3817107613601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424123068178 ↔ P 3817107613601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 424123068178 = iter 171 3817107613601 := by
  decide +kernel
/-- Cell 18 at j = 2808: u = 93347 + 2808*524288 = 1472294051, B = 848041373458, arrivals 135/219. -/
theorem cell18_arrivals :
    iter 135 848041373458 = 1 ∧ iter 219 7632372361121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848041373458 ↔ P 7632372361121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 848041373458 = iter 218 7632372361121 := by
  decide +kernel
/-- Cell 28 at j = 2808: u = 409824419 + 2808*452984832 = 1272391232675, B = 732897350020882, arrivals 140/270. -/
theorem cell28_arrivals :
    iter 140 732897350020882 = 1 ∧ iter 270 6596076150187937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732897350020882 ↔ P 6596076150187937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 732897350020882 = iter 269 6596076150187937 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2808: [0, 4, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3234898 ≠ iter k 29114081 ∧
    iter k 51768082 ≠ iter k 465912737 ∧
    iter k 26501476114 ≠ iter k 238513285025 ∧
    iter k 53005807378 ≠ iter k 477052266401 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2808
