set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2294.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2294, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2294 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2294.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2294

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










/-- Cell 0 at j = 2294: u = 0 + 2294*2 = 4588, B = 2642770, arrivals 188/188. -/
theorem cell0_arrivals :
    iter 188 2642770 = 1 ∧ iter 188 23784929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2642770 ↔ P 23784929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 56, value 611651. -/
theorem cell0_meet : iter 56 2642770 = iter 56 23784929 := by
  decide +kernel
/-- Cell 1 at j = 2294: u = 1 + 2294*4 = 9177, B = 5286034, arrivals 113/143. -/
theorem cell1_arrivals :
    iter 113 5286034 = 1 ∧ iter 143 47574305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5286034 ↔ P 47574305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5286034 = iter 142 47574305 := by
  decide +kernel
/-- Cell 2 at j = 2294: u = 7 + 2294*8 = 18359, B = 10574866, arrivals 114/114. -/
theorem cell2_arrivals :
    iter 114 10574866 = 1 ∧ iter 114 95173793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10574866 ↔ P 95173793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 80576. -/
theorem cell2_meet : iter 53 10574866 = iter 53 95173793 := by
  decide +kernel
/-- Cell 3 at j = 2294: u = 11 + 2294*16 = 36715, B = 21147922, arrivals 115/191. -/
theorem cell3_arrivals :
    iter 115 21147922 = 1 ∧ iter 191 190331297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21147922 ↔ P 190331297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 190, value 2. -/
theorem cell3_meet : iter 190 21147922 = iter 190 190331297 := by
  decide +kernel
/-- Cell 4 at j = 2294: u = 19 + 2294*32 = 73427, B = 42294034, arrivals 116/146. -/
theorem cell4_arrivals :
    iter 116 42294034 = 1 ∧ iter 146 380646305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42294034 ↔ P 380646305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 42294034 = iter 145 380646305 := by
  decide +kernel
/-- Cell 5 at j = 2294: u = 3 + 2294*64 = 146819, B = 84567826, arrivals 117/90. -/
theorem cell5_arrivals :
    iter 117 84567826 = 1 ∧ iter 90 761110433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84567826 ↔ P 761110433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84567826 ≠ iter k 761110433 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2294: u = 99 + 2294*128 = 293731, B = 169189138, arrivals 194/121. -/
theorem cell6_arrivals :
    iter 194 169189138 = 1 ∧ iter 121 1522702241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169189138 ↔ P 1522702241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 169189138 ≠ iter k 1522702241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2294: u = 35 + 2294*256 = 587299, B = 338284306, arrivals 138/149. -/
theorem cell7_arrivals :
    iter 138 338284306 = 1 ∧ iter 149 3044558753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338284306 ↔ P 3044558753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 338284306 ≠ iter k 3044558753 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2294: u = 419 + 2294*512 = 1174947, B = 676769554, arrivals 123/139. -/
theorem cell8_arrivals :
    iter 123 676769554 = 1 ∧ iter 139 6090925985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676769554 ↔ P 6090925985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 138, value 2. -/
theorem cell8_meet : iter 138 676769554 = iter 138 6090925985 := by
  decide +kernel
/-- Cell 9 at j = 2294: u = 675 + 2294*1024 = 2349731, B = 1353445138, arrivals 121/140. -/
theorem cell9_arrivals :
    iter 121 1353445138 = 1 ∧ iter 140 12181006241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1353445138 ↔ P 12181006241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1353445138 ≠ iter k 12181006241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2294: u = 163 + 2294*2048 = 4698275, B = 2706206482, arrivals 179/255. -/
theorem cell10_arrivals :
    iter 179 2706206482 = 1 ∧ iter 255 24355858337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2706206482 ↔ P 24355858337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 254, value 2. -/
theorem cell10_meet : iter 254 2706206482 = iter 254 24355858337 := by
  decide +kernel
/-- Cell 11 at j = 2294: u = 1187 + 2294*4096 = 9397411, B = 5412908818, arrivals 199/199. -/
theorem cell11_arrivals :
    iter 199 5412908818 = 1 ∧ iter 199 48716179361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5412908818 ↔ P 48716179361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 15258206. -/
theorem cell11_meet : iter 37 5412908818 = iter 37 48716179361 := by
  decide +kernel
/-- Cell 12 at j = 2294: u = 7331 + 2294*8192 = 18799779, B = 10828672786, arrivals 146/143. -/
theorem cell12_arrivals :
    iter 146 10828672786 = 1 ∧ iter 143 97458055073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10828672786 ↔ P 97458055073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10828672786 ≠ iter k 97458055073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2294: u = 3235 + 2294*16384 = 37588131, B = 21650763538, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 21650763538 = 1 ∧ iter 174 194856871841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21650763538 ↔ P 194856871841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 36659567. -/
theorem cell13_meet : iter 52 21650763538 = iter 52 194856871841 := by
  decide +kernel
/-- Cell 14 at j = 2294: u = 11427 + 2294*32768 = 75181219, B = 43304382226, arrivals 129/194. -/
theorem cell14_arrivals :
    iter 129 43304382226 = 1 ∧ iter 194 389739440033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43304382226 ↔ P 389739440033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43304382226 ≠ iter k 389739440033 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2294: u = 27811 + 2294*131072 = 300706979, B = 173207219986, arrivals 101/288. -/
theorem cell16_arrivals :
    iter 101 173207219986 = 1 ∧ iter 288 1558864979873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173207219986 ↔ P 1558864979873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 173207219986 ≠ iter k 1558864979873 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2294: u = 224419 + 2294*262144 = 601582755, B = 346511666962, arrivals 132/216. -/
theorem cell17_arrivals :
    iter 132 346511666962 = 1 ∧ iter 216 3118605002657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346511666962 ↔ P 3118605002657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 346511666962 = iter 215 3118605002657 := by
  decide +kernel
/-- Cell 18 at j = 2294: u = 93347 + 2294*524288 = 1202810019, B = 692818571026, arrivals 149/290. -/
theorem cell18_arrivals :
    iter 149 692818571026 = 1 ∧ iter 290 6235367139233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692818571026 ↔ P 6235367139233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 692818571026 ≠ iter k 6235367139233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2294: u = 409824419 + 2294*452984832 = 1039557029027, B = 598784848719634, arrivals 203/333. -/
theorem cell28_arrivals :
    iter 203 598784848719634 = 1 ∧ iter 333 5389063638476705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598784848719634 ↔ P 5389063638476705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 332, value 2. -/
theorem cell28_meet : iter 332 598784848719634 = iter 332 5389063638476705 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2294: [5, 6, 7, 9, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 84567826 ≠ iter k 761110433 ∧
    iter k 169189138 ≠ iter k 1522702241 ∧
    iter k 338284306 ≠ iter k 3044558753 ∧
    iter k 1353445138 ≠ iter k 12181006241 ∧
    iter k 10828672786 ≠ iter k 97458055073 ∧
    iter k 43304382226 ≠ iter k 389739440033 ∧
    iter k 173207219986 ≠ iter k 1558864979873 ∧
    iter k 692818571026 ≠ iter k 6235367139233 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2294
