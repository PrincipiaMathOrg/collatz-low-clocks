set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2231.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2231, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2231 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2231.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2231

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










/-- Cell 0 at j = 2231: u = 0 + 2231*2 = 4462, B = 2570194, arrivals 123/115. -/
theorem cell0_arrivals :
    iter 123 2570194 = 1 ∧ iter 115 23131745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2570194 ↔ P 23131745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2570194 = iter 122 23131745 := by
  decide +kernel
/-- Cell 1 at j = 2231: u = 1 + 2231*4 = 8925, B = 5140882, arrivals 86/162. -/
theorem cell1_arrivals :
    iter 86 5140882 = 1 ∧ iter 162 46267937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5140882 ↔ P 46267937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 5140882 = iter 161 46267937 := by
  decide +kernel
/-- Cell 2 at j = 2231: u = 7 + 2231*8 = 17855, B = 10284562, arrivals 182/87. -/
theorem cell2_arrivals :
    iter 182 10284562 = 1 ∧ iter 87 92561057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10284562 ↔ P 92561057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10284562 ≠ iter k 92561057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2231: u = 11 + 2231*16 = 35707, B = 20567314, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 20567314 = 1 ∧ iter 145 185105825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20567314 ↔ P 185105825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 260894. -/
theorem cell3_meet : iter 38 20567314 = iter 38 185105825 := by
  decide +kernel
/-- Cell 4 at j = 2231: u = 19 + 2231*32 = 71411, B = 41132818, arrivals 146/119. -/
theorem cell4_arrivals :
    iter 146 41132818 = 1 ∧ iter 119 370195361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41132818 ↔ P 370195361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41132818 ≠ iter k 370195361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2231: u = 3 + 2231*64 = 142787, B = 82245394, arrivals 239/74. -/
theorem cell5_arrivals :
    iter 239 82245394 = 1 ∧ iter 74 740208545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82245394 ↔ P 740208545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82245394 ≠ iter k 740208545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2231: u = 99 + 2231*128 = 285667, B = 164544274, arrivals 186/121. -/
theorem cell6_arrivals :
    iter 186 164544274 = 1 ∧ iter 121 1480898465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164544274 ↔ P 1480898465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 164544274 ≠ iter k 1480898465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2231: u = 35 + 2231*256 = 571171, B = 328994578, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 328994578 = 1 ∧ iter 149 2960951201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328994578 ↔ P 2960951201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 30, value 13189520. -/
theorem cell7_meet : iter 30 328994578 = iter 30 2960951201 := by
  decide +kernel
/-- Cell 8 at j = 2231: u = 419 + 2231*512 = 1142691, B = 658190098, arrivals 169/234. -/
theorem cell8_arrivals :
    iter 169 658190098 = 1 ∧ iter 234 5923710881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658190098 ↔ P 5923710881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 658190098 ≠ iter k 5923710881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2231: u = 675 + 2231*1024 = 2285219, B = 1316286226, arrivals 216/170. -/
theorem cell9_arrivals :
    iter 216 1316286226 = 1 ∧ iter 170 11846576033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1316286226 ↔ P 11846576033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 215, value 2. -/
theorem cell9_meet : iter 215 1316286226 = iter 215 11846576033 := by
  decide +kernel
/-- Cell 10 at j = 2231: u = 163 + 2231*2048 = 4569251, B = 2631888658, arrivals 171/198. -/
theorem cell10_arrivals :
    iter 171 2631888658 = 1 ∧ iter 198 23686997921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2631888658 ↔ P 23686997921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2631888658 ≠ iter k 23686997921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2231: u = 1187 + 2231*4096 = 9139363, B = 5264273170, arrivals 256/180. -/
theorem cell11_arrivals :
    iter 256 5264273170 = 1 ∧ iter 180 47378458529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5264273170 ↔ P 47378458529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 255, value 2. -/
theorem cell11_meet : iter 255 5264273170 = iter 255 47378458529 := by
  decide +kernel
/-- Cell 12 at j = 2231: u = 7331 + 2231*8192 = 18283683, B = 10531401490, arrivals 192/162. -/
theorem cell12_arrivals :
    iter 192 10531401490 = 1 ∧ iter 162 94782613409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10531401490 ↔ P 94782613409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 10531401490 = iter 191 94782613409 := by
  decide +kernel
/-- Cell 13 at j = 2231: u = 3235 + 2231*16384 = 36555939, B = 21056220946, arrivals 117/182. -/
theorem cell13_arrivals :
    iter 117 21056220946 = 1 ∧ iter 182 189505988513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21056220946 ↔ P 189505988513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21056220946 ≠ iter k 189505988513 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2231: u = 11427 + 2231*32768 = 73116835, B = 42115297042, arrivals 248/175. -/
theorem cell14_arrivals :
    iter 248 42115297042 = 1 ∧ iter 175 379037673377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42115297042 ↔ P 379037673377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42115297042 ≠ iter k 379037673377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2231: u = 27811 + 2231*131072 = 292449443, B = 168450879250, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 168450879250 = 1 ∧ iter 139 1516057913249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168450879250 ↔ P 1516057913249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 949677230. -/
theorem cell16_meet : iter 36 168450879250 = iter 36 1516057913249 := by
  decide +kernel
/-- Cell 17 at j = 2231: u = 224419 + 2231*262144 = 585067683, B = 336998985490, arrivals 186/224. -/
theorem cell17_arrivals :
    iter 186 336998985490 = 1 ∧ iter 224 3032990869409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336998985490 ↔ P 3032990869409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 336998985490 = iter 223 3032990869409 := by
  decide +kernel
/-- Cell 18 at j = 2231: u = 93347 + 2231*524288 = 1169779875, B = 673793208082, arrivals 263/187. -/
theorem cell18_arrivals :
    iter 263 673793208082 = 1 ∧ iter 187 6064138872737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673793208082 ↔ P 6064138872737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 262, value 2. -/
theorem cell18_meet : iter 262 673793208082 = iter 262 6064138872737 := by
  decide +kernel
/-- Cell 28 at j = 2231: u = 409824419 + 2231*452984832 = 1011018984611, B = 582346935136018, arrivals 230/192. -/
theorem cell28_arrivals :
    iter 230 582346935136018 = 1 ∧ iter 192 5241122416224161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582346935136018 ↔ P 5241122416224161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 2. -/
theorem cell28_meet : iter 229 582346935136018 = iter 229 5241122416224161 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2231: [2, 4, 5, 6, 8, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10284562 ≠ iter k 92561057 ∧
    iter k 41132818 ≠ iter k 370195361 ∧
    iter k 82245394 ≠ iter k 740208545 ∧
    iter k 164544274 ≠ iter k 1480898465 ∧
    iter k 658190098 ≠ iter k 5923710881 ∧
    iter k 2631888658 ≠ iter k 23686997921 ∧
    iter k 21056220946 ≠ iter k 189505988513 ∧
    iter k 42115297042 ≠ iter k 379037673377 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2231
