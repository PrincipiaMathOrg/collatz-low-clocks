set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3283.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3283, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3283 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3283.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3283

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










/-- Cell 0 at j = 3283: u = 0 + 3283*2 = 6566, B = 3782098, arrivals 217/141. -/
theorem cell0_arrivals :
    iter 217 3782098 = 1 ∧ iter 141 34038881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3782098 ↔ P 34038881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 216, value 2. -/
theorem cell0_meet : iter 216 3782098 = iter 216 34038881 := by
  decide +kernel
/-- Cell 1 at j = 3283: u = 1 + 3283*4 = 13133, B = 7564690, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 7564690 = 1 ∧ iter 115 68082209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7564690 ↔ P 68082209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 59906. -/
theorem cell1_meet : iter 26 7564690 = iter 26 68082209 := by
  decide +kernel
/-- Cell 2 at j = 3283: u = 7 + 3283*8 = 26271, B = 15132178, arrivals 162/181. -/
theorem cell2_arrivals :
    iter 162 15132178 = 1 ∧ iter 181 136189601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15132178 ↔ P 136189601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15132178 ≠ iter k 136189601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3283: u = 11 + 3283*16 = 52539, B = 30262546, arrivals 182/182. -/
theorem cell3_arrivals :
    iter 182 30262546 = 1 ∧ iter 182 272362913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30262546 ↔ P 272362913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 863723. -/
theorem cell3_meet : iter 40 30262546 = iter 40 272362913 := by
  decide +kernel
/-- Cell 4 at j = 3283: u = 19 + 3283*32 = 105075, B = 60523282, arrivals 164/164. -/
theorem cell4_arrivals :
    iter 164 60523282 = 1 ∧ iter 164 544709537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60523282 ↔ P 544709537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 20. -/
theorem cell4_meet : iter 158 60523282 = iter 158 544709537 := by
  decide +kernel
/-- Cell 5 at j = 3283: u = 3 + 3283*64 = 210115, B = 121026322, arrivals 222/222. -/
theorem cell5_arrivals :
    iter 222 121026322 = 1 ∧ iter 222 1089236897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121026322 ↔ P 1089236897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2855. -/
theorem cell5_meet : iter 139 121026322 = iter 139 1089236897 := by
  decide +kernel
/-- Cell 6 at j = 3283: u = 99 + 3283*128 = 420323, B = 242106130, arrivals 212/166. -/
theorem cell6_arrivals :
    iter 212 242106130 = 1 ∧ iter 166 2178955169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242106130 ↔ P 2178955169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 242106130 = iter 211 2178955169 := by
  decide +kernel
/-- Cell 7 at j = 3283: u = 35 + 3283*256 = 840483, B = 484118290, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 484118290 = 1 ∧ iter 148 4357064609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484118290 ↔ P 4357064609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 163574417. -/
theorem cell7_meet : iter 19 484118290 = iter 19 4357064609 := by
  decide +kernel
/-- Cell 8 at j = 3283: u = 419 + 3283*512 = 1681315, B = 968437522, arrivals 168/187. -/
theorem cell8_arrivals :
    iter 168 968437522 = 1 ∧ iter 187 8715937697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968437522 ↔ P 8715937697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 968437522 ≠ iter k 8715937697 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3283: u = 675 + 3283*1024 = 3362467, B = 1936781074, arrivals 115/188. -/
theorem cell9_arrivals :
    iter 115 1936781074 = 1 ∧ iter 188 17431029665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1936781074 ↔ P 17431029665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1936781074 ≠ iter k 17431029665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3283: u = 163 + 3283*2048 = 6723747, B = 3872878354, arrivals 165/227. -/
theorem cell10_arrivals :
    iter 165 3872878354 = 1 ∧ iter 227 34855905185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3872878354 ↔ P 34855905185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 226, value 2. -/
theorem cell10_meet : iter 226 3872878354 = iter 226 34855905185 := by
  decide +kernel
/-- Cell 11 at j = 3283: u = 1187 + 3283*4096 = 13448355, B = 7746252562, arrivals 228/236. -/
theorem cell11_arrivals :
    iter 228 7746252562 = 1 ∧ iter 236 69716273057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7746252562 ↔ P 69716273057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 235, value 2. -/
theorem cell11_meet : iter 235 7746252562 = iter 235 69716273057 := by
  decide +kernel
/-- Cell 12 at j = 3283: u = 7331 + 3283*8192 = 26901667, B = 15495360274, arrivals 118/172. -/
theorem cell12_arrivals :
    iter 118 15495360274 = 1 ∧ iter 172 139458242465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15495360274 ↔ P 139458242465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 15495360274 = iter 171 139458242465 := by
  decide +kernel
/-- Cell 13 at j = 3283: u = 3235 + 3283*16384 = 53791907, B = 30984138514, arrivals 146/119. -/
theorem cell13_arrivals :
    iter 146 30984138514 = 1 ∧ iter 119 278857246625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30984138514 ↔ P 278857246625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30984138514 ≠ iter k 278857246625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3283: u = 11427 + 3283*32768 = 107588771, B = 61971132178, arrivals 147/239. -/
theorem cell14_arrivals :
    iter 147 61971132178 = 1 ∧ iter 239 557740189601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61971132178 ↔ P 557740189601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 61971132178 = iter 238 557740189601 := by
  decide +kernel
/-- Cell 16 at j = 3283: u = 27811 + 3283*131072 = 430337187, B = 247874219794, arrivals 233/233. -/
theorem cell16_arrivals :
    iter 233 247874219794 = 1 ∧ iter 233 2230867978145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247874219794 ↔ P 2230867978145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1104152492. -/
theorem cell16_meet : iter 30 247874219794 = iter 30 2230867978145 := by
  decide +kernel
/-- Cell 17 at j = 3283: u = 224419 + 3283*262144 = 860843171, B = 495845666578, arrivals 204/196. -/
theorem cell17_arrivals :
    iter 204 495845666578 = 1 ∧ iter 196 4462610999201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495845666578 ↔ P 4462610999201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 495845666578 = iter 203 4462610999201 := by
  decide +kernel
/-- Cell 18 at j = 3283: u = 93347 + 3283*524288 = 1721330851, B = 991486570258, arrivals 235/205. -/
theorem cell18_arrivals :
    iter 235 991486570258 = 1 ∧ iter 205 8923379132321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991486570258 ↔ P 8923379132321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 234, value 2. -/
theorem cell18_meet : iter 234 991486570258 = iter 234 8923379132321 := by
  decide +kernel
/-- Cell 28 at j = 3283: u = 409824419 + 3283*452984832 = 1487559027875, B = 856834000056082, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 856834000056082 = 1 ∧ iter 248 7711506000504737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856834000056082 ↔ P 7711506000504737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 5106266129. -/
theorem cell28_meet : iter 76 856834000056082 = iter 76 7711506000504737 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3283: [2, 8, 9, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15132178 ≠ iter k 136189601 ∧
    iter k 968437522 ≠ iter k 8715937697 ∧
    iter k 1936781074 ≠ iter k 17431029665 ∧
    iter k 30984138514 ≠ iter k 278857246625 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3283
