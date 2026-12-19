set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 639.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 639, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 639 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 639.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ639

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










/-- Cell 0 at j = 639: u = 0 + 639*2 = 1278, B = 736210, arrivals 64/64. -/
theorem cell0_arrivals :
    iter 64 736210 = 1 ∧ iter 64 6625889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736210 ↔ P 6625889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 23321. -/
theorem cell0_meet : iter 24 736210 = iter 24 6625889 := by
  decide +kernel
/-- Cell 1 at j = 639: u = 1 + 639*4 = 2557, B = 1472914, arrivals 81/81. -/
theorem cell1_arrivals :
    iter 81 1472914 = 1 ∧ iter 81 13256225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1472914 ↔ P 13256225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 71, value 11. -/
theorem cell1_meet : iter 71 1472914 = iter 71 13256225 := by
  decide +kernel
/-- Cell 2 at j = 639: u = 7 + 639*8 = 5119, B = 2948626, arrivals 82/185. -/
theorem cell2_arrivals :
    iter 82 2948626 = 1 ∧ iter 185 26537633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2948626 ↔ P 26537633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2948626 ≠ iter k 26537633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 639: u = 11 + 639*16 = 10235, B = 5895442, arrivals 67/140. -/
theorem cell3_arrivals :
    iter 67 5895442 = 1 ∧ iter 140 53058977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5895442 ↔ P 53058977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5895442 ≠ iter k 53058977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 639: u = 19 + 639*32 = 20467, B = 11789074, arrivals 84/141. -/
theorem cell4_arrivals :
    iter 84 11789074 = 1 ∧ iter 141 106101665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11789074 ↔ P 106101665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11789074 ≠ iter k 106101665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 639: u = 3 + 639*64 = 40899, B = 23557906, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 23557906 = 1 ∧ iter 123 212021153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23557906 ↔ P 212021153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 672365. -/
theorem cell5_meet : iter 40 23557906 = iter 40 212021153 := by
  decide +kernel
/-- Cell 6 at j = 639: u = 99 + 639*128 = 81891, B = 47169298, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 47169298 = 1 ∧ iter 86 424523681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47169298 ↔ P 424523681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 59, value 209. -/
theorem cell6_meet : iter 59 47169298 = iter 59 424523681 := by
  decide +kernel
/-- Cell 7 at j = 639: u = 35 + 639*256 = 163619, B = 94244626, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 94244626 = 1 ∧ iter 163 848201633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94244626 ↔ P 848201633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 21228986. -/
theorem cell7_meet : iter 18 94244626 = iter 18 848201633 := by
  decide +kernel
/-- Cell 8 at j = 639: u = 419 + 639*512 = 327587, B = 188690194, arrivals 118/145. -/
theorem cell8_arrivals :
    iter 118 188690194 = 1 ∧ iter 145 1698211745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188690194 ↔ P 1698211745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 188690194 ≠ iter k 1698211745 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 639: u = 675 + 639*1024 = 655011, B = 377286418, arrivals 138/211. -/
theorem cell9_arrivals :
    iter 138 377286418 = 1 ∧ iter 211 3395577761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377286418 ↔ P 3395577761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 377286418 ≠ iter k 3395577761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 639: u = 163 + 639*2048 = 1308835, B = 753889042, arrivals 277/136. -/
theorem cell10_arrivals :
    iter 277 753889042 = 1 ∧ iter 136 6785001377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753889042 ↔ P 6785001377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 753889042 ≠ iter k 6785001377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 639: u = 1187 + 639*4096 = 2618531, B = 1508273938, arrivals 129/167. -/
theorem cell11_arrivals :
    iter 129 1508273938 = 1 ∧ iter 167 13574465441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1508273938 ↔ P 13574465441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 1508273938 = iter 166 13574465441 := by
  decide +kernel
/-- Cell 12 at j = 639: u = 7331 + 639*8192 = 5242019, B = 3019403026, arrivals 92/214. -/
theorem cell12_arrivals :
    iter 92 3019403026 = 1 ∧ iter 214 27174627233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3019403026 ↔ P 27174627233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 3019403026 = iter 213 27174627233 := by
  decide +kernel
/-- Cell 13 at j = 639: u = 3235 + 639*16384 = 10472611, B = 6032224018, arrivals 150/139. -/
theorem cell13_arrivals :
    iter 150 6032224018 = 1 ∧ iter 139 54290016161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6032224018 ↔ P 54290016161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6032224018 ≠ iter k 54290016161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 639: u = 11427 + 639*32768 = 20950179, B = 12067303186, arrivals 208/192. -/
theorem cell14_arrivals :
    iter 208 12067303186 = 1 ∧ iter 192 108605728673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12067303186 ↔ P 108605728673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 12067303186 = iter 207 108605728673 := by
  decide +kernel
/-- Cell 16 at j = 639: u = 27811 + 639*131072 = 83782819, B = 48258903826, arrivals 153/210. -/
theorem cell16_arrivals :
    iter 153 48258903826 = 1 ∧ iter 210 434330134433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48258903826 ↔ P 434330134433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 48258903826 ≠ iter k 434330134433 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 639: u = 224419 + 639*262144 = 167734435, B = 96615034642, arrivals 200/181. -/
theorem cell17_arrivals :
    iter 200 96615034642 = 1 ∧ iter 181 869535311777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96615034642 ↔ P 869535311777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 96615034642 ≠ iter k 869535311777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 639: u = 93347 + 639*524288 = 335113379, B = 193025306386, arrivals 201/128. -/
theorem cell18_arrivals :
    iter 201 193025306386 = 1 ∧ iter 128 1737227757473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193025306386 ↔ P 1737227757473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 193025306386 ≠ iter k 1737227757473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 639: u = 409824419 + 639*452984832 = 289867132067, B = 166963468070674, arrivals 271/263. -/
theorem cell28_arrivals :
    iter 271 166963468070674 = 1 ∧ iter 263 1502671212636065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166963468070674 ↔ P 1502671212636065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 166963468070674 = iter 270 1502671212636065 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 639: [2, 3, 4, 8, 9, 10, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2948626 ≠ iter k 26537633 ∧
    iter k 5895442 ≠ iter k 53058977 ∧
    iter k 11789074 ≠ iter k 106101665 ∧
    iter k 188690194 ≠ iter k 1698211745 ∧
    iter k 377286418 ≠ iter k 3395577761 ∧
    iter k 753889042 ≠ iter k 6785001377 ∧
    iter k 6032224018 ≠ iter k 54290016161 ∧
    iter k 48258903826 ≠ iter k 434330134433 ∧
    iter k 96615034642 ≠ iter k 869535311777 ∧
    iter k 193025306386 ≠ iter k 1737227757473 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ639
