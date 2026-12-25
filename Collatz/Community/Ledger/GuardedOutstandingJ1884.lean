set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1884.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1884, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1884 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1884.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1884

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










/-- Cell 0 at j = 1884: u = 0 + 1884*2 = 3768, B = 2170450, arrivals 137/148. -/
theorem cell0_arrivals :
    iter 137 2170450 = 1 ∧ iter 148 19534049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2170450 ↔ P 19534049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2170450 ≠ iter k 19534049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1884: u = 1 + 1884*4 = 7537, B = 4341394, arrivals 49/138. -/
theorem cell1_arrivals :
    iter 49 4341394 = 1 ∧ iter 138 39072545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4341394 ↔ P 39072545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4341394 ≠ iter k 39072545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1884: u = 7 + 1884*8 = 15079, B = 8685586, arrivals 150/139. -/
theorem cell2_arrivals :
    iter 150 8685586 = 1 ∧ iter 139 78170273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8685586 ↔ P 78170273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8685586 ≠ iter k 78170273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1884: u = 11 + 1884*16 = 30155, B = 17369362, arrivals 83/105. -/
theorem cell3_arrivals :
    iter 83 17369362 = 1 ∧ iter 105 156324257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17369362 ↔ P 156324257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 104, value 2. -/
theorem cell3_meet : iter 104 17369362 = iter 104 156324257 := by
  decide +kernel
/-- Cell 4 at j = 1884: u = 19 + 1884*32 = 60307, B = 34736914, arrivals 122/122. -/
theorem cell4_arrivals :
    iter 122 34736914 = 1 ∧ iter 122 312632225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34736914 ↔ P 312632225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 49, value 470540. -/
theorem cell4_meet : iter 49 34736914 = iter 49 312632225 := by
  decide +kernel
/-- Cell 5 at j = 1884: u = 3 + 1884*64 = 120579, B = 69453586, arrivals 180/115. -/
theorem cell5_arrivals :
    iter 180 69453586 = 1 ∧ iter 115 625082273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69453586 ↔ P 625082273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 69453586 ≠ iter k 625082273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1884: u = 99 + 1884*128 = 241251, B = 138960658, arrivals 162/86. -/
theorem cell6_arrivals :
    iter 162 138960658 = 1 ∧ iter 86 1250645921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138960658 ↔ P 1250645921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 161, value 2. -/
theorem cell6_meet : iter 161 138960658 = iter 161 1250645921 := by
  decide +kernel
/-- Cell 7 at j = 1884: u = 35 + 1884*256 = 482339, B = 277827346, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 277827346 = 1 ∧ iter 90 2500446113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277827346 ↔ P 2500446113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27814106. -/
theorem cell7_meet : iter 16 277827346 = iter 16 2500446113 := by
  decide +kernel
/-- Cell 8 at j = 1884: u = 419 + 1884*512 = 965027, B = 555855634, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 555855634 = 1 ∧ iter 137 5002700705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555855634 ↔ P 5002700705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 62, value 74450. -/
theorem cell8_meet : iter 62 555855634 = iter 62 5002700705 := by
  decide +kernel
/-- Cell 9 at j = 1884: u = 675 + 1884*1024 = 1929891, B = 1111617298, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 1111617298 = 1 ∧ iter 111 10004555681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111617298 ↔ P 10004555681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 17605991. -/
theorem cell9_meet : iter 25 1111617298 = iter 25 10004555681 := by
  decide +kernel
/-- Cell 10 at j = 1884: u = 163 + 1884*2048 = 3858595, B = 2222550802, arrivals 90/112. -/
theorem cell10_arrivals :
    iter 90 2222550802 = 1 ∧ iter 112 20002957217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2222550802 ↔ P 20002957217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 111, value 2. -/
theorem cell10_meet : iter 111 2222550802 = iter 111 20002957217 := by
  decide +kernel
/-- Cell 11 at j = 1884: u = 1187 + 1884*4096 = 7718051, B = 4445597458, arrivals 129/159. -/
theorem cell11_arrivals :
    iter 129 4445597458 = 1 ∧ iter 159 40010377121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4445597458 ↔ P 40010377121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 2. -/
theorem cell11_meet : iter 158 4445597458 = iter 158 40010377121 := by
  decide +kernel
/-- Cell 12 at j = 1884: u = 7331 + 1884*8192 = 15441059, B = 8894050066, arrivals 168/214. -/
theorem cell12_arrivals :
    iter 168 8894050066 = 1 ∧ iter 214 80046450593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8894050066 ↔ P 80046450593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 8894050066 = iter 213 80046450593 := by
  decide +kernel
/-- Cell 13 at j = 1884: u = 3235 + 1884*16384 = 30870691, B = 17781518098, arrivals 96/188. -/
theorem cell13_arrivals :
    iter 96 17781518098 = 1 ∧ iter 188 160033662881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17781518098 ↔ P 160033662881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 187, value 2. -/
theorem cell13_meet : iter 187 17781518098 = iter 187 160033662881 := by
  decide +kernel
/-- Cell 14 at j = 1884: u = 11427 + 1884*32768 = 61746339, B = 35565891346, arrivals 178/189. -/
theorem cell14_arrivals :
    iter 178 35565891346 = 1 ∧ iter 189 320093022113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35565891346 ↔ P 320093022113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35565891346 ≠ iter k 320093022113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1884: u = 27811 + 1884*131072 = 246967459, B = 142253256466, arrivals 191/164. -/
theorem cell16_arrivals :
    iter 191 142253256466 = 1 ∧ iter 164 1280279308193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142253256466 ↔ P 1280279308193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 142253256466 ≠ iter k 1280279308193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1884: u = 224419 + 1884*262144 = 494103715, B = 284603739922, arrivals 165/219. -/
theorem cell17_arrivals :
    iter 165 284603739922 = 1 ∧ iter 219 2561433659297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284603739922 ↔ P 2561433659297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 218, value 2. -/
theorem cell17_meet : iter 218 284603739922 = iter 218 2561433659297 := by
  decide +kernel
/-- Cell 18 at j = 1884: u = 93347 + 1884*524288 = 987851939, B = 569002716946, arrivals 193/166. -/
theorem cell18_arrivals :
    iter 193 569002716946 = 1 ∧ iter 166 5121024452513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569002716946 ↔ P 5121024452513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 569002716946 ≠ iter k 5121024452513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1884: u = 409824419 + 1884*452984832 = 853833247907, B = 491807950794514, arrivals 252/236. -/
theorem cell28_arrivals :
    iter 252 491807950794514 = 1 ∧ iter 236 4426271557150625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491807950794514 ↔ P 4426271557150625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 251, value 2. -/
theorem cell28_meet : iter 251 491807950794514 = iter 251 4426271557150625 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1884: [0, 1, 2, 5, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2170450 ≠ iter k 19534049 ∧
    iter k 4341394 ≠ iter k 39072545 ∧
    iter k 8685586 ≠ iter k 78170273 ∧
    iter k 69453586 ≠ iter k 625082273 ∧
    iter k 35565891346 ≠ iter k 320093022113 ∧
    iter k 142253256466 ≠ iter k 1280279308193 ∧
    iter k 569002716946 ≠ iter k 5121024452513 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1884
