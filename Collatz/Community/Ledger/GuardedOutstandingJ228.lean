set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 228.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 228, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 228 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 228.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ228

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










/-- Cell 0 at j = 228: u = 0 + 228*2 = 456, B = 262738, arrivals 145/172. -/
theorem cell0_arrivals :
    iter 145 262738 = 1 ∧ iter 172 2364641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262738 ↔ P 2364641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 262738 ≠ iter k 2364641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 228: u = 1 + 228*4 = 913, B = 525970, arrivals 108/116. -/
theorem cell1_arrivals :
    iter 108 525970 = 1 ∧ iter 116 4733729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525970 ↔ P 4733729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 525970 = iter 115 4733729 := by
  decide +kernel
/-- Cell 2 at j = 228: u = 7 + 228*8 = 1831, B = 1054738, arrivals 101/212. -/
theorem cell2_arrivals :
    iter 101 1054738 = 1 ∧ iter 212 9492641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054738 ↔ P 9492641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1054738 ≠ iter k 9492641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 228: u = 11 + 228*16 = 3659, B = 2107666, arrivals 91/270. -/
theorem cell3_arrivals :
    iter 91 2107666 = 1 ∧ iter 270 18968993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2107666 ↔ P 18968993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2107666 ≠ iter k 18968993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 228: u = 19 + 228*32 = 7315, B = 4213522, arrivals 111/111. -/
theorem cell4_arrivals :
    iter 111 4213522 = 1 ∧ iter 111 37921697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4213522 ↔ P 37921697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 158186. -/
theorem cell4_meet : iter 19 4213522 = iter 19 37921697 := by
  decide +kernel
/-- Cell 5 at j = 228: u = 3 + 228*64 = 14595, B = 8406802, arrivals 120/104. -/
theorem cell5_arrivals :
    iter 120 8406802 = 1 ∧ iter 104 75661217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8406802 ↔ P 75661217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 119, value 2. -/
theorem cell5_meet : iter 119 8406802 = iter 119 75661217 := by
  decide +kernel
/-- Cell 6 at j = 228: u = 99 + 228*128 = 29283, B = 16867090, arrivals 121/78. -/
theorem cell6_arrivals :
    iter 121 16867090 = 1 ∧ iter 78 151803809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16867090 ↔ P 151803809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 16867090 ≠ iter k 151803809 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 228: u = 35 + 228*256 = 58403, B = 33640210, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 33640210 = 1 ∧ iter 114 302761889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33640210 ↔ P 302761889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3367820. -/
theorem cell7_meet : iter 16 33640210 = iter 16 302761889 := by
  decide +kernel
/-- Cell 8 at j = 228: u = 419 + 228*512 = 117155, B = 67481362, arrivals 80/80. -/
theorem cell8_arrivals :
    iter 80 67481362 = 1 ∧ iter 80 607332257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67481362 ↔ P 607332257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 801587. -/
theorem cell8_meet : iter 27 67481362 = iter 27 607332257 := by
  decide +kernel
/-- Cell 9 at j = 228: u = 675 + 228*1024 = 234147, B = 134868754, arrivals 97/92. -/
theorem cell9_arrivals :
    iter 97 134868754 = 1 ∧ iter 92 1213818785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134868754 ↔ P 1213818785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 134868754 ≠ iter k 1213818785 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 228: u = 163 + 228*2048 = 467107, B = 269053714, arrivals 71/125. -/
theorem cell10_arrivals :
    iter 71 269053714 = 1 ∧ iter 125 2421483425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269053714 ↔ P 2421483425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 2. -/
theorem cell10_meet : iter 124 269053714 = iter 124 2421483425 := by
  decide +kernel
/-- Cell 11 at j = 228: u = 1187 + 228*4096 = 935075, B = 538603282, arrivals 145/164. -/
theorem cell11_arrivals :
    iter 145 538603282 = 1 ∧ iter 164 4847429537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538603282 ↔ P 4847429537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 538603282 ≠ iter k 4847429537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 228: u = 7331 + 228*8192 = 1875107, B = 1080061714, arrivals 192/184. -/
theorem cell12_arrivals :
    iter 192 1080061714 = 1 ∧ iter 184 9720555425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080061714 ↔ P 9720555425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 1080061714 = iter 191 9720555425 := by
  decide +kernel
/-- Cell 13 at j = 228: u = 3235 + 228*16384 = 3738787, B = 2153541394, arrivals 96/112. -/
theorem cell13_arrivals :
    iter 96 2153541394 = 1 ∧ iter 112 19381872545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2153541394 ↔ P 19381872545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 111, value 2. -/
theorem cell13_meet : iter 111 2153541394 = iter 111 19381872545 := by
  decide +kernel
/-- Cell 14 at j = 228: u = 11427 + 228*32768 = 7482531, B = 4309937938, arrivals 129/178. -/
theorem cell14_arrivals :
    iter 129 4309937938 = 1 ∧ iter 178 38789441441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4309937938 ↔ P 38789441441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4309937938 ≠ iter k 38789441441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 228: u = 27811 + 228*131072 = 29912227, B = 17229442834, arrivals 123/131. -/
theorem cell16_arrivals :
    iter 123 17229442834 = 1 ∧ iter 131 155064985505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17229442834 ↔ P 155064985505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 130, value 2. -/
theorem cell16_meet : iter 130 17229442834 = iter 130 155064985505 := by
  decide +kernel
/-- Cell 17 at j = 228: u = 224419 + 228*262144 = 59993251, B = 34556112658, arrivals 116/216. -/
theorem cell17_arrivals :
    iter 116 34556112658 = 1 ∧ iter 216 311005013921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34556112658 ↔ P 311005013921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 34556112658 = iter 215 311005013921 := by
  decide +kernel
/-- Cell 18 at j = 228: u = 93347 + 228*524288 = 119631011, B = 68907462418, arrivals 106/201. -/
theorem cell18_arrivals :
    iter 106 68907462418 = 1 ∧ iter 201 620167161761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68907462418 ↔ P 620167161761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 68907462418 ≠ iter k 620167161761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 228: u = 409824419 + 228*452984832 = 103690366115, B = 59725650882322, arrivals 160/222. -/
theorem cell28_arrivals :
    iter 160 59725650882322 = 1 ∧ iter 222 537530857940897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59725650882322 ↔ P 537530857940897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 221, value 2. -/
theorem cell28_meet : iter 221 59725650882322 = iter 221 537530857940897 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 228: [0, 2, 3, 6, 9, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 262738 ≠ iter k 2364641 ∧
    iter k 1054738 ≠ iter k 9492641 ∧
    iter k 2107666 ≠ iter k 18968993 ∧
    iter k 16867090 ≠ iter k 151803809 ∧
    iter k 134868754 ≠ iter k 1213818785 ∧
    iter k 538603282 ≠ iter k 4847429537 ∧
    iter k 4309937938 ≠ iter k 38789441441 ∧
    iter k 68907462418 ≠ iter k 620167161761 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ228
