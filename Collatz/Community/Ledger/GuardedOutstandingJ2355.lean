set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2355.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2355, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2355 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2355.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2355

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










/-- Cell 0 at j = 2355: u = 0 + 2355*2 = 4710, B = 2713042, arrivals 150/142. -/
theorem cell0_arrivals :
    iter 150 2713042 = 1 ∧ iter 142 24417377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2713042 ↔ P 24417377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 2713042 = iter 149 24417377 := by
  decide +kernel
/-- Cell 1 at j = 2355: u = 1 + 2355*4 = 9421, B = 5426578, arrivals 67/113. -/
theorem cell1_arrivals :
    iter 67 5426578 = 1 ∧ iter 113 48839201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5426578 ↔ P 48839201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 5426578 = iter 112 48839201 := by
  decide +kernel
/-- Cell 2 at j = 2355: u = 7 + 2355*8 = 18847, B = 10855954, arrivals 68/171. -/
theorem cell2_arrivals :
    iter 68 10855954 = 1 ∧ iter 171 97703585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10855954 ↔ P 97703585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10855954 ≠ iter k 97703585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2355: u = 11 + 2355*16 = 37691, B = 21710098, arrivals 115/180. -/
theorem cell3_arrivals :
    iter 115 21710098 = 1 ∧ iter 180 195390881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21710098 ↔ P 195390881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21710098 ≠ iter k 195390881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2355: u = 19 + 2355*32 = 75379, B = 43418386, arrivals 154/146. -/
theorem cell4_arrivals :
    iter 154 43418386 = 1 ∧ iter 146 390765473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43418386 ↔ P 390765473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 43418386 = iter 153 390765473 := by
  decide +kernel
/-- Cell 5 at j = 2355: u = 3 + 2355*64 = 150723, B = 86816530, arrivals 98/185. -/
theorem cell5_arrivals :
    iter 98 86816530 = 1 ∧ iter 185 781348769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86816530 ↔ P 781348769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86816530 ≠ iter k 781348769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2355: u = 99 + 2355*128 = 301539, B = 173686546, arrivals 175/91. -/
theorem cell6_arrivals :
    iter 175 173686546 = 1 ∧ iter 91 1563178913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173686546 ↔ P 1563178913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 173686546 = iter 174 1563178913 := by
  decide +kernel
/-- Cell 7 at j = 2355: u = 35 + 2355*256 = 602915, B = 347279122, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 347279122 = 1 ∧ iter 157 3125512097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347279122 ↔ P 3125512097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 117339050. -/
theorem cell7_meet : iter 19 347279122 = iter 19 3125512097 := by
  decide +kernel
/-- Cell 8 at j = 2355: u = 419 + 2355*512 = 1206179, B = 694759186, arrivals 93/177. -/
theorem cell8_arrivals :
    iter 93 694759186 = 1 ∧ iter 177 6252832673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694759186 ↔ P 6252832673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 694759186 = iter 176 6252832673 := by
  decide +kernel
/-- Cell 9 at j = 2355: u = 675 + 2355*1024 = 2412195, B = 1389424402, arrivals 121/178. -/
theorem cell9_arrivals :
    iter 121 1389424402 = 1 ∧ iter 178 12504819617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1389424402 ↔ P 12504819617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1389424402 ≠ iter k 12504819617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2355: u = 163 + 2355*2048 = 4823203, B = 2778165010, arrivals 103/103. -/
theorem cell10_arrivals :
    iter 103 2778165010 = 1 ∧ iter 103 25003485089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2778165010 ↔ P 25003485089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 65, value 46514. -/
theorem cell10_meet : iter 65 2778165010 = iter 65 25003485089 := by
  decide +kernel
/-- Cell 11 at j = 2355: u = 1187 + 2355*4096 = 9647267, B = 5556825874, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 5556825874 = 1 ∧ iter 153 50011432865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5556825874 ↔ P 50011432865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 178421474. -/
theorem cell11_meet : iter 43 5556825874 = iter 43 50011432865 := by
  decide +kernel
/-- Cell 12 at j = 2355: u = 7331 + 2355*8192 = 19299491, B = 11116506898, arrivals 143/181. -/
theorem cell12_arrivals :
    iter 143 11116506898 = 1 ∧ iter 181 100048562081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11116506898 ↔ P 100048562081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 11116506898 = iter 180 100048562081 := by
  decide +kernel
/-- Cell 13 at j = 2355: u = 3235 + 2355*16384 = 38587555, B = 22226431762, arrivals 163/144. -/
theorem cell13_arrivals :
    iter 163 22226431762 = 1 ∧ iter 144 200037885857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22226431762 ↔ P 200037885857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22226431762 ≠ iter k 200037885857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2355: u = 11427 + 2355*32768 = 77180067, B = 44455718674, arrivals 164/194. -/
theorem cell14_arrivals :
    iter 164 44455718674 = 1 ∧ iter 194 400101468065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44455718674 ↔ P 400101468065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 44455718674 = iter 193 400101468065 := by
  decide +kernel
/-- Cell 16 at j = 2355: u = 27811 + 2355*131072 = 308702371, B = 177812565778, arrivals 380/380. -/
theorem cell16_arrivals :
    iter 380 177812565778 = 1 ∧ iter 380 1600313092001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177812565778 ↔ P 1600313092001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 1782143471. -/
theorem cell16_meet : iter 32 177812565778 = iter 32 1600313092001 := by
  decide +kernel
/-- Cell 17 at j = 2355: u = 224419 + 2355*262144 = 617573539, B = 355722358546, arrivals 186/251. -/
theorem cell17_arrivals :
    iter 186 355722358546 = 1 ∧ iter 251 3201501226913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355722358546 ↔ P 3201501226913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 355722358546 ≠ iter k 3201501226913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2355: u = 93347 + 2355*524288 = 1234791587, B = 711239954194, arrivals 168/149. -/
theorem cell18_arrivals :
    iter 168 711239954194 = 1 ∧ iter 149 6401159587745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711239954194 ↔ P 6401159587745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 711239954194 ≠ iter k 6401159587745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2355: u = 409824419 + 2355*452984832 = 1067189103779, B = 614700923776786, arrivals 257/154. -/
theorem cell28_arrivals :
    iter 257 614700923776786 = 1 ∧ iter 154 5532308313991073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614700923776786 ↔ P 5532308313991073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 614700923776786 ≠ iter k 5532308313991073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2355: [2, 3, 5, 9, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10855954 ≠ iter k 97703585 ∧
    iter k 21710098 ≠ iter k 195390881 ∧
    iter k 86816530 ≠ iter k 781348769 ∧
    iter k 1389424402 ≠ iter k 12504819617 ∧
    iter k 22226431762 ≠ iter k 200037885857 ∧
    iter k 355722358546 ≠ iter k 3201501226913 ∧
    iter k 711239954194 ≠ iter k 6401159587745 ∧
    iter k 614700923776786 ≠ iter k 5532308313991073 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2355
