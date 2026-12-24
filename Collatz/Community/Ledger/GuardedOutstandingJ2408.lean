set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2408.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2408, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2408 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2408.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2408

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










/-- Cell 0 at j = 2408: u = 0 + 2408*2 = 4816, B = 2774098, arrivals 123/158. -/
theorem cell0_arrivals :
    iter 123 2774098 = 1 ∧ iter 158 24966881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2774098 ↔ P 24966881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2774098 ≠ iter k 24966881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2408: u = 1 + 2408*4 = 9633, B = 5548690, arrivals 108/108. -/
theorem cell1_arrivals :
    iter 108 5548690 = 1 ∧ iter 108 49938209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5548690 ↔ P 49938209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 17597. -/
theorem cell1_meet : iter 40 5548690 = iter 40 49938209 := by
  decide +kernel
/-- Cell 2 at j = 2408: u = 7 + 2408*8 = 19271, B = 11100178, arrivals 95/98. -/
theorem cell2_arrivals :
    iter 95 11100178 = 1 ∧ iter 98 99901601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11100178 ↔ P 99901601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11100178 ≠ iter k 99901601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2408: u = 11 + 2408*16 = 38539, B = 22198546, arrivals 110/96. -/
theorem cell3_arrivals :
    iter 110 22198546 = 1 ∧ iter 96 199786913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22198546 ↔ P 199786913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 22198546 = iter 109 199786913 := by
  decide +kernel
/-- Cell 4 at j = 2408: u = 19 + 2408*32 = 77075, B = 44395282, arrivals 127/238. -/
theorem cell4_arrivals :
    iter 127 44395282 = 1 ∧ iter 238 399557537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44395282 ↔ P 399557537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44395282 ≠ iter k 399557537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2408: u = 3 + 2408*64 = 154115, B = 88770322, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 88770322 = 1 ∧ iter 98 798932897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88770322 ↔ P 798932897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 6756230. -/
theorem cell5_meet : iter 37 88770322 = iter 37 798932897 := by
  decide +kernel
/-- Cell 6 at j = 2408: u = 99 + 2408*128 = 308323, B = 177594130, arrivals 240/164. -/
theorem cell6_arrivals :
    iter 240 177594130 = 1 ∧ iter 164 1598347169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177594130 ↔ P 1598347169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 239, value 2. -/
theorem cell6_meet : iter 239 177594130 = iter 239 1598347169 := by
  decide +kernel
/-- Cell 7 at j = 2408: u = 35 + 2408*256 = 616483, B = 355094290, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 355094290 = 1 ∧ iter 81 3195848609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355094290 ↔ P 3195848609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35549525. -/
theorem cell7_meet : iter 16 355094290 = iter 16 3195848609 := by
  decide +kernel
/-- Cell 8 at j = 2408: u = 419 + 2408*512 = 1233315, B = 710389522, arrivals 204/204. -/
theorem cell8_arrivals :
    iter 204 710389522 = 1 ∧ iter 204 6393505697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710389522 ↔ P 6393505697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 53339375. -/
theorem cell8_meet : iter 18 710389522 = iter 18 6393505697 := by
  decide +kernel
/-- Cell 9 at j = 2408: u = 675 + 2408*1024 = 2466467, B = 1420685074, arrivals 205/102. -/
theorem cell9_arrivals :
    iter 205 1420685074 = 1 ∧ iter 102 12786165665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1420685074 ↔ P 12786165665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1420685074 ≠ iter k 12786165665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2408: u = 163 + 2408*2048 = 4931747, B = 2840686354, arrivals 103/168. -/
theorem cell10_arrivals :
    iter 103 2840686354 = 1 ∧ iter 168 25566177185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2840686354 ↔ P 25566177185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2840686354 ≠ iter k 25566177185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2408: u = 1187 + 2408*4096 = 9864355, B = 5681868562, arrivals 207/134. -/
theorem cell11_arrivals :
    iter 207 5681868562 = 1 ∧ iter 134 51136817057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5681868562 ↔ P 51136817057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5681868562 ≠ iter k 51136817057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2408: u = 7331 + 2408*8192 = 19733667, B = 11366592274, arrivals 143/162. -/
theorem cell12_arrivals :
    iter 143 11366592274 = 1 ∧ iter 162 102299330465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11366592274 ↔ P 102299330465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11366592274 ≠ iter k 102299330465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2408: u = 3235 + 2408*16384 = 39455907, B = 22726602514, arrivals 209/209. -/
theorem cell13_arrivals :
    iter 209 22726602514 = 1 ∧ iter 209 204539422625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22726602514 ↔ P 204539422625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 47. -/
theorem cell13_meet : iter 143 22726602514 = iter 143 204539422625 := by
  decide +kernel
/-- Cell 14 at j = 2408: u = 11427 + 2408*32768 = 78916771, B = 45456060178, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 45456060178 = 1 ∧ iter 153 409104541601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45456060178 ↔ P 409104541601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 151862573. -/
theorem cell14_meet : iter 32 45456060178 = iter 32 409104541601 := by
  decide +kernel
/-- Cell 16 at j = 2408: u = 27811 + 2408*131072 = 315649187, B = 181813931794, arrivals 212/193. -/
theorem cell16_arrivals :
    iter 212 181813931794 = 1 ∧ iter 193 1636325386145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181813931794 ↔ P 1636325386145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 181813931794 ≠ iter k 1636325386145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2408: u = 224419 + 2408*262144 = 631467171, B = 363725090578, arrivals 175/178. -/
theorem cell17_arrivals :
    iter 175 363725090578 = 1 ∧ iter 178 3273525815201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363725090578 ↔ P 3273525815201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 363725090578 ≠ iter k 3273525815201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2408: u = 93347 + 2408*524288 = 1262578851, B = 727245418258, arrivals 111/111. -/
theorem cell18_arrivals :
    iter 111 727245418258 = 1 ∧ iter 111 6545208764321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727245418258 ↔ P 6545208764321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 35, value 101234540. -/
theorem cell18_meet : iter 35 727245418258 = iter 35 6545208764321 := by
  decide +kernel
/-- Cell 28 at j = 2408: u = 409824419 + 2408*452984832 = 1091197299875, B = 628529644728082, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 628529644728082 = 1 ∧ iter 230 5656766802552737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628529644728082 ↔ P 5656766802552737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 442933491854. -/
theorem cell28_meet : iter 39 628529644728082 = iter 39 5656766802552737 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2408: [0, 2, 4, 9, 10, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2774098 ≠ iter k 24966881 ∧
    iter k 11100178 ≠ iter k 99901601 ∧
    iter k 44395282 ≠ iter k 399557537 ∧
    iter k 1420685074 ≠ iter k 12786165665 ∧
    iter k 2840686354 ≠ iter k 25566177185 ∧
    iter k 5681868562 ≠ iter k 51136817057 ∧
    iter k 11366592274 ≠ iter k 102299330465 ∧
    iter k 181813931794 ≠ iter k 1636325386145 ∧
    iter k 363725090578 ≠ iter k 3273525815201 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2408
