set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4147.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4147, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4147 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4147.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4147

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










/-- Cell 0 at j = 4147: u = 0 + 4147*2 = 8294, B = 4777426, arrivals 173/100. -/
theorem cell0_arrivals :
    iter 173 4777426 = 1 ∧ iter 100 42996833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4777426 ↔ P 42996833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4777426 ≠ iter k 42996833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4147: u = 1 + 4147*4 = 16589, B = 9555346, arrivals 90/98. -/
theorem cell1_arrivals :
    iter 90 9555346 = 1 ∧ iter 98 85998113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9555346 ↔ P 85998113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2. -/
theorem cell1_meet : iter 97 9555346 = iter 97 85998113 := by
  decide +kernel
/-- Cell 2 at j = 4147: u = 7 + 4147*8 = 33183, B = 19113490, arrivals 167/213. -/
theorem cell2_arrivals :
    iter 167 19113490 = 1 ∧ iter 213 172021409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19113490 ↔ P 172021409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 19113490 = iter 212 172021409 := by
  decide +kernel
/-- Cell 3 at j = 4147: u = 11 + 4147*16 = 66363, B = 38225170, arrivals 138/214. -/
theorem cell3_arrivals :
    iter 138 38225170 = 1 ∧ iter 214 344026529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38225170 ↔ P 344026529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 213, value 2. -/
theorem cell3_meet : iter 213 38225170 = iter 213 344026529 := by
  decide +kernel
/-- Cell 4 at j = 4147: u = 19 + 4147*32 = 132723, B = 76448530, arrivals 223/242. -/
theorem cell4_arrivals :
    iter 223 76448530 = 1 ∧ iter 242 688036769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76448530 ↔ P 688036769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76448530 ≠ iter k 688036769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4147: u = 3 + 4147*64 = 265411, B = 152876818, arrivals 78/243. -/
theorem cell5_arrivals :
    iter 78 152876818 = 1 ∧ iter 243 1375891361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152876818 ↔ P 1375891361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152876818 ≠ iter k 1375891361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4147: u = 99 + 4147*128 = 530915, B = 305807122, arrivals 244/103. -/
theorem cell6_arrivals :
    iter 244 305807122 = 1 ∧ iter 103 2752264097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305807122 ↔ P 2752264097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 305807122 ≠ iter k 2752264097 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4147: u = 35 + 4147*256 = 1061667, B = 611520274, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 611520274 = 1 ∧ iter 153 5503682465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611520274 ↔ P 5503682465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 206621138. -/
theorem cell7_meet : iter 19 611520274 = iter 19 5503682465 := by
  decide +kernel
/-- Cell 8 at j = 4147: u = 419 + 4147*512 = 2123683, B = 1223241490, arrivals 181/173. -/
theorem cell8_arrivals :
    iter 181 1223241490 = 1 ∧ iter 173 11009173409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223241490 ↔ P 11009173409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 1223241490 = iter 180 11009173409 := by
  decide +kernel
/-- Cell 9 at j = 4147: u = 675 + 4147*1024 = 4247203, B = 2446389010, arrivals 136/174. -/
theorem cell9_arrivals :
    iter 136 2446389010 = 1 ∧ iter 174 22017501089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2446389010 ↔ P 22017501089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 2446389010 = iter 173 22017501089 := by
  decide +kernel
/-- Cell 10 at j = 4147: u = 163 + 4147*2048 = 8493219, B = 4892094226, arrivals 145/110. -/
theorem cell10_arrivals :
    iter 145 4892094226 = 1 ∧ iter 110 44028848033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4892094226 ↔ P 44028848033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4892094226 ≠ iter k 44028848033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4147: u = 1187 + 4147*4096 = 16987299, B = 9784684306, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 9784684306 = 1 ∧ iter 146 88062158753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9784684306 ↔ P 88062158753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 96, value 88661. -/
theorem cell11_meet : iter 96 9784684306 = iter 96 88062158753 := by
  decide +kernel
/-- Cell 12 at j = 4147: u = 7331 + 4147*8192 = 33979555, B = 19572223762, arrivals 177/250. -/
theorem cell12_arrivals :
    iter 177 19572223762 = 1 ∧ iter 250 176150013857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19572223762 ↔ P 176150013857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19572223762 ≠ iter k 176150013857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4147: u = 3235 + 4147*16384 = 67947683, B = 39137865490, arrivals 148/251. -/
theorem cell13_arrivals :
    iter 148 39137865490 = 1 ∧ iter 251 352240789409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39137865490 ↔ P 352240789409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39137865490 ≠ iter k 352240789409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4147: u = 11427 + 4147*32768 = 135900323, B = 78278586130, arrivals 149/179. -/
theorem cell14_arrivals :
    iter 149 78278586130 = 1 ∧ iter 179 704507275169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78278586130 ↔ P 704507275169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 78278586130 = iter 178 704507275169 := by
  decide +kernel
/-- Cell 16 at j = 4147: u = 27811 + 4147*131072 = 543583395, B = 313104035602, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 313104035602 = 1 ∧ iter 151 2817936320417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313104035602 ↔ P 2817936320417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 13978694. -/
theorem cell16_meet : iter 62 313104035602 = iter 62 2817936320417 := by
  decide +kernel
/-- Cell 17 at j = 4147: u = 224419 + 4147*262144 = 1087335587, B = 626305298194, arrivals 255/201. -/
theorem cell17_arrivals :
    iter 255 626305298194 = 1 ∧ iter 201 5636747683745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626305298194 ↔ P 5636747683745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 254, value 2. -/
theorem cell17_meet : iter 254 626305298194 = iter 254 5636747683745 := by
  decide +kernel
/-- Cell 18 at j = 4147: u = 93347 + 4147*524288 = 2174315683, B = 1252405833490, arrivals 153/172. -/
theorem cell18_arrivals :
    iter 153 1252405833490 = 1 ∧ iter 172 11271652501409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1252405833490 ↔ P 11271652501409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1252405833490 ≠ iter k 11271652501409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4147: u = 409824419 + 4147*452984832 = 1878937922723, B = 1082268243488530, arrivals 204/158. -/
theorem cell28_arrivals :
    iter 204 1082268243488530 = 1 ∧ iter 158 9740414191396769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082268243488530 ↔ P 9740414191396769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 203, value 2. -/
theorem cell28_meet : iter 203 1082268243488530 = iter 203 9740414191396769 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4147: [0, 4, 5, 6, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4777426 ≠ iter k 42996833 ∧
    iter k 76448530 ≠ iter k 688036769 ∧
    iter k 152876818 ≠ iter k 1375891361 ∧
    iter k 305807122 ≠ iter k 2752264097 ∧
    iter k 4892094226 ≠ iter k 44028848033 ∧
    iter k 19572223762 ≠ iter k 176150013857 ∧
    iter k 39137865490 ≠ iter k 352240789409 ∧
    iter k 1252405833490 ≠ iter k 11271652501409 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4147
