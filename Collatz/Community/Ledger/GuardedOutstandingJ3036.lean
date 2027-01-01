set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3036.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3036, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3036 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3036.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3036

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










/-- Cell 0 at j = 3036: u = 0 + 3036*2 = 6072, B = 3497554, arrivals 87/106. -/
theorem cell0_arrivals :
    iter 87 3497554 = 1 ∧ iter 106 31477985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3497554 ↔ P 31477985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3497554 ≠ iter k 31477985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3036: u = 1 + 3036*4 = 12145, B = 6995602, arrivals 80/172. -/
theorem cell1_arrivals :
    iter 80 6995602 = 1 ∧ iter 172 62960417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6995602 ↔ P 62960417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 6995602 = iter 171 62960417 := by
  decide +kernel
/-- Cell 2 at j = 3036: u = 7 + 3036*8 = 24295, B = 13994002, arrivals 89/119. -/
theorem cell2_arrivals :
    iter 89 13994002 = 1 ∧ iter 119 125946017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13994002 ↔ P 125946017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 13994002 = iter 118 125946017 := by
  decide +kernel
/-- Cell 3 at j = 3036: u = 11 + 3036*16 = 48587, B = 27986194, arrivals 82/239. -/
theorem cell3_arrivals :
    iter 82 27986194 = 1 ∧ iter 239 251875745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27986194 ↔ P 251875745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27986194 ≠ iter k 251875745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3036: u = 19 + 3036*32 = 97171, B = 55970578, arrivals 83/105. -/
theorem cell4_arrivals :
    iter 83 55970578 = 1 ∧ iter 105 503735201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55970578 ↔ P 503735201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 104, value 2. -/
theorem cell4_meet : iter 104 55970578 = iter 104 503735201 := by
  decide +kernel
/-- Cell 5 at j = 3036: u = 3 + 3036*64 = 194307, B = 111920914, arrivals 84/111. -/
theorem cell5_arrivals :
    iter 84 111920914 = 1 ∧ iter 111 1007288225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111920914 ↔ P 1007288225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111920914 ≠ iter k 1007288225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3036: u = 99 + 3036*128 = 388707, B = 223895314, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 223895314 = 1 ∧ iter 107 2015057825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223895314 ↔ P 2015057825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 266258. -/
theorem cell6_meet : iter 43 223895314 = iter 43 2015057825 := by
  decide +kernel
/-- Cell 7 at j = 3036: u = 35 + 3036*256 = 777251, B = 447696658, arrivals 192/192. -/
theorem cell7_arrivals :
    iter 192 447696658 = 1 ∧ iter 192 4029269921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447696658 ↔ P 4029269921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44820218. -/
theorem cell7_meet : iter 16 447696658 = iter 16 4029269921 := by
  decide +kernel
/-- Cell 8 at j = 3036: u = 419 + 3036*512 = 1554851, B = 895594258, arrivals 217/133. -/
theorem cell8_arrivals :
    iter 217 895594258 = 1 ∧ iter 133 8060348321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895594258 ↔ P 8060348321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 216, value 2. -/
theorem cell8_meet : iter 216 895594258 = iter 216 8060348321 := by
  decide +kernel
/-- Cell 9 at j = 3036: u = 675 + 3036*1024 = 3109539, B = 1791094546, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1791094546 = 1 ∧ iter 115 16119850913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1791094546 ↔ P 16119850913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 42551507. -/
theorem cell9_meet : iter 26 1791094546 = iter 26 16119850913 := by
  decide +kernel
/-- Cell 10 at j = 3036: u = 163 + 3036*2048 = 6217891, B = 3581505298, arrivals 89/200. -/
theorem cell10_arrivals :
    iter 89 3581505298 = 1 ∧ iter 200 32233547681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3581505298 ↔ P 32233547681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3581505298 ≠ iter k 32233547681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3036: u = 1187 + 3036*4096 = 12436643, B = 7163506450, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 7163506450 = 1 ∧ iter 117 64471558049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7163506450 ↔ P 64471558049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 17949233. -/
theorem cell11_meet : iter 34 7163506450 = iter 34 64471558049 := by
  decide +kernel
/-- Cell 12 at j = 3036: u = 7331 + 3036*8192 = 24878243, B = 14329868050, arrivals 99/129. -/
theorem cell12_arrivals :
    iter 99 14329868050 = 1 ∧ iter 129 128968812449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14329868050 ↔ P 128968812449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 14329868050 = iter 128 128968812449 := by
  decide +kernel
/-- Cell 13 at j = 3036: u = 3235 + 3036*16384 = 49745059, B = 28653154066, arrivals 138/268. -/
theorem cell13_arrivals :
    iter 138 28653154066 = 1 ∧ iter 268 257878386593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28653154066 ↔ P 257878386593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 267, value 2. -/
theorem cell13_meet : iter 267 28653154066 = iter 267 257878386593 := by
  decide +kernel
/-- Cell 14 at j = 3036: u = 11427 + 3036*32768 = 99495075, B = 57309163282, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 57309163282 = 1 ∧ iter 204 515782469537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57309163282 ↔ P 515782469537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 181739504. -/
theorem cell14_meet : iter 40 57309163282 = iter 40 515782469537 := by
  decide +kernel
/-- Cell 16 at j = 3036: u = 27811 + 3036*131072 = 397962403, B = 229226344210, arrivals 95/95. -/
theorem cell16_arrivals :
    iter 95 229226344210 = 1 ∧ iter 95 2063037097889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229226344210 ↔ P 2063037097889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 5048093. -/
theorem cell16_meet : iter 44 229226344210 = iter 44 2063037097889 := by
  decide +kernel
/-- Cell 17 at j = 3036: u = 224419 + 3036*262144 = 796093603, B = 458549915410, arrivals 180/218. -/
theorem cell17_arrivals :
    iter 180 458549915410 = 1 ∧ iter 218 4126949238689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458549915410 ↔ P 4126949238689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 458549915410 = iter 217 4126949238689 := by
  decide +kernel
/-- Cell 18 at j = 3036: u = 93347 + 3036*524288 = 1591831715, B = 916895067922, arrivals 97/189. -/
theorem cell18_arrivals :
    iter 97 916895067922 = 1 ∧ iter 189 8252055611297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916895067922 ↔ P 8252055611297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 916895067922 = iter 188 8252055611297 := by
  decide +kernel
/-- Cell 28 at j = 3036: u = 409824419 + 3036*452984832 = 1375671774371, B = 792386942037778, arrivals 224/232. -/
theorem cell28_arrivals :
    iter 224 792386942037778 = 1 ∧ iter 232 7131482478340001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792386942037778 ↔ P 7131482478340001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 792386942037778 = iter 231 7131482478340001 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3036: [0, 3, 5, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3497554 ≠ iter k 31477985 ∧
    iter k 27986194 ≠ iter k 251875745 ∧
    iter k 111920914 ≠ iter k 1007288225 ∧
    iter k 3581505298 ≠ iter k 32233547681 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3036
