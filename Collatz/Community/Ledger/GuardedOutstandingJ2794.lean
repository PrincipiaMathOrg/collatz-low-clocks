set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2794.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2794, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2794 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2794.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2794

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










/-- Cell 0 at j = 2794: u = 0 + 2794*2 = 5588, B = 3218770, arrivals 147/147. -/
theorem cell0_arrivals :
    iter 147 3218770 = 1 ∧ iter 147 28968929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3218770 ↔ P 28968929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 620102. -/
theorem cell0_meet : iter 42 3218770 = iter 42 28968929 := by
  decide +kernel
/-- Cell 1 at j = 2794: u = 1 + 2794*4 = 11177, B = 6438034, arrivals 110/118. -/
theorem cell1_arrivals :
    iter 110 6438034 = 1 ∧ iter 118 57942305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6438034 ↔ P 57942305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6438034 = iter 117 57942305 := by
  decide +kernel
/-- Cell 2 at j = 2794: u = 7 + 2794*8 = 22359, B = 12878866, arrivals 111/138. -/
theorem cell2_arrivals :
    iter 111 12878866 = 1 ∧ iter 138 115909793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12878866 ↔ P 115909793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12878866 ≠ iter k 115909793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2794: u = 11 + 2794*16 = 44715, B = 25755922, arrivals 196/196. -/
theorem cell3_arrivals :
    iter 196 25755922 = 1 ∧ iter 196 231803297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25755922 ↔ P 231803297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 58, value 1490258. -/
theorem cell3_meet : iter 58 25755922 = iter 58 231803297 := by
  decide +kernel
/-- Cell 4 at j = 2794: u = 19 + 2794*32 = 89427, B = 51510034, arrivals 83/86. -/
theorem cell4_arrivals :
    iter 83 51510034 = 1 ∧ iter 86 463590305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51510034 ↔ P 463590305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51510034 ≠ iter k 463590305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2794: u = 3 + 2794*64 = 178819, B = 102999826, arrivals 152/103. -/
theorem cell5_arrivals :
    iter 152 102999826 = 1 ∧ iter 103 926998433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102999826 ↔ P 926998433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102999826 ≠ iter k 926998433 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2794: u = 99 + 2794*128 = 357731, B = 206053138, arrivals 88/88. -/
theorem cell6_arrivals :
    iter 88 206053138 = 1 ∧ iter 88 1854478241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206053138 ↔ P 1854478241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 26108048. -/
theorem cell6_meet : iter 22 206053138 = iter 22 1854478241 := by
  decide +kernel
/-- Cell 7 at j = 2794: u = 35 + 2794*256 = 715299, B = 412012306, arrivals 200/124. -/
theorem cell7_arrivals :
    iter 200 412012306 = 1 ∧ iter 124 3708110753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412012306 ↔ P 3708110753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 199, value 2. -/
theorem cell7_meet : iter 199 412012306 = iter 199 3708110753 := by
  decide +kernel
/-- Cell 8 at j = 2794: u = 419 + 2794*512 = 1430947, B = 824225554, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 824225554 = 1 ∧ iter 106 7418029985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824225554 ↔ P 7418029985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 208867673. -/
theorem cell8_meet : iter 21 824225554 = iter 21 7418029985 := by
  decide +kernel
/-- Cell 9 at j = 2794: u = 675 + 2794*1024 = 2861731, B = 1648357138, arrivals 107/172. -/
theorem cell9_arrivals :
    iter 107 1648357138 = 1 ∧ iter 172 14835214241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1648357138 ↔ P 14835214241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1648357138 ≠ iter k 14835214241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2794: u = 163 + 2794*2048 = 5722275, B = 3296030482, arrivals 149/127. -/
theorem cell10_arrivals :
    iter 149 3296030482 = 1 ∧ iter 127 29664274337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3296030482 ↔ P 29664274337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 3296030482 = iter 148 29664274337 := by
  decide +kernel
/-- Cell 11 at j = 2794: u = 1187 + 2794*4096 = 11445411, B = 6592556818, arrivals 128/147. -/
theorem cell11_arrivals :
    iter 128 6592556818 = 1 ∧ iter 147 59333011361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6592556818 ↔ P 59333011361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6592556818 ≠ iter k 59333011361 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2794: u = 7331 + 2794*8192 = 22895779, B = 13187968786, arrivals 159/148. -/
theorem cell12_arrivals :
    iter 159 13187968786 = 1 ∧ iter 148 118691719073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13187968786 ↔ P 118691719073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13187968786 ≠ iter k 118691719073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2794: u = 3235 + 2794*16384 = 45780131, B = 26369355538, arrivals 95/225. -/
theorem cell13_arrivals :
    iter 95 26369355538 = 1 ∧ iter 225 237324199841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26369355538 ↔ P 237324199841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 224, value 2. -/
theorem cell13_meet : iter 224 26369355538 = iter 224 237324199841 := by
  decide +kernel
/-- Cell 14 at j = 2794: u = 11427 + 2794*32768 = 91565219, B = 52741566226, arrivals 153/188. -/
theorem cell14_arrivals :
    iter 153 52741566226 = 1 ∧ iter 188 474674096033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52741566226 ↔ P 474674096033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52741566226 ≠ iter k 474674096033 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2794: u = 27811 + 2794*131072 = 366242979, B = 210955955986, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 210955955986 = 1 ∧ iter 152 1898603603873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210955955986 ↔ P 1898603603873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 38. -/
theorem cell16_meet : iter 137 210955955986 = iter 137 1898603603873 := by
  decide +kernel
/-- Cell 17 at j = 2794: u = 224419 + 2794*262144 = 732654755, B = 422009138962, arrivals 99/153. -/
theorem cell17_arrivals :
    iter 99 422009138962 = 1 ∧ iter 153 3798082250657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422009138962 ↔ P 3798082250657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 422009138962 = iter 152 3798082250657 := by
  decide +kernel
/-- Cell 18 at j = 2794: u = 93347 + 2794*524288 = 1464954019, B = 843813515026, arrivals 211/219. -/
theorem cell18_arrivals :
    iter 211 843813515026 = 1 ∧ iter 219 7594321635233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843813515026 ↔ P 7594321635233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 843813515026 = iter 218 7594321635233 := by
  decide +kernel
/-- Cell 28 at j = 2794: u = 409824419 + 2794*452984832 = 1266049445027, B = 729244480335634, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 729244480335634 = 1 ∧ iter 235 6563200323020705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729244480335634 ↔ P 6563200323020705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 21485477. -/
theorem cell28_meet : iter 90 729244480335634 = iter 90 6563200323020705 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2794: [2, 4, 5, 9, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12878866 ≠ iter k 115909793 ∧
    iter k 51510034 ≠ iter k 463590305 ∧
    iter k 102999826 ≠ iter k 926998433 ∧
    iter k 1648357138 ≠ iter k 14835214241 ∧
    iter k 6592556818 ≠ iter k 59333011361 ∧
    iter k 13187968786 ≠ iter k 118691719073 ∧
    iter k 52741566226 ≠ iter k 474674096033 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2794
