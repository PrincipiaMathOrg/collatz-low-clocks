set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2893.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2893, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2893 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2893.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2893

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










/-- Cell 0 at j = 2893: u = 0 + 2893*2 = 5786, B = 3332818, arrivals 109/209. -/
theorem cell0_arrivals :
    iter 109 3332818 = 1 ∧ iter 209 29995361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3332818 ↔ P 29995361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 208, value 2. -/
theorem cell0_meet : iter 208 3332818 = iter 208 29995361 := by
  decide +kernel
/-- Cell 1 at j = 2893: u = 1 + 2893*4 = 11573, B = 6666130, arrivals 94/126. -/
theorem cell1_arrivals :
    iter 94 6666130 = 1 ∧ iter 126 59995169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6666130 ↔ P 59995169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 6666130 = iter 125 59995169 := by
  decide +kernel
/-- Cell 2 at j = 2893: u = 7 + 2893*8 = 23151, B = 13335058, arrivals 119/119. -/
theorem cell2_arrivals :
    iter 119 13335058 = 1 ∧ iter 119 120015521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13335058 ↔ P 120015521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 35201. -/
theorem cell2_meet : iter 26 13335058 = iter 26 120015521 := by
  decide +kernel
/-- Cell 3 at j = 2893: u = 11 + 2893*16 = 46299, B = 26668306, arrivals 112/185. -/
theorem cell3_arrivals :
    iter 112 26668306 = 1 ∧ iter 185 240014753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26668306 ↔ P 240014753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26668306 ≠ iter k 240014753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2893: u = 19 + 2893*32 = 92595, B = 53334802, arrivals 113/113. -/
theorem cell4_arrivals :
    iter 113 53334802 = 1 ∧ iter 113 480013217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53334802 ↔ P 480013217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 400916. -/
theorem cell4_meet : iter 34 53334802 = iter 34 480013217 := by
  decide +kernel
/-- Cell 5 at j = 2893: u = 3 + 2893*64 = 185155, B = 106649362, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 106649362 = 1 ∧ iter 130 959844257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106649362 ↔ P 959844257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 2705663. -/
theorem cell5_meet : iter 37 106649362 = iter 37 959844257 := by
  decide +kernel
/-- Cell 6 at j = 2893: u = 99 + 2893*128 = 370403, B = 213352210, arrivals 226/150. -/
theorem cell6_arrivals :
    iter 226 213352210 = 1 ∧ iter 150 1920169889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213352210 ↔ P 1920169889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 225, value 2. -/
theorem cell6_meet : iter 225 213352210 = iter 225 1920169889 := by
  decide +kernel
/-- Cell 7 at j = 2893: u = 35 + 2893*256 = 740643, B = 426610450, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 426610450 = 1 ∧ iter 189 3839494049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426610450 ↔ P 3839494049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 111, value 776. -/
theorem cell7_meet : iter 111 426610450 = iter 111 3839494049 := by
  decide +kernel
/-- Cell 8 at j = 2893: u = 419 + 2893*512 = 1481635, B = 853421842, arrivals 152/190. -/
theorem cell8_arrivals :
    iter 152 853421842 = 1 ∧ iter 190 7680796577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853421842 ↔ P 7680796577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 853421842 = iter 189 7680796577 := by
  decide +kernel
/-- Cell 9 at j = 2893: u = 675 + 2893*1024 = 2963107, B = 1706749714, arrivals 134/191. -/
theorem cell9_arrivals :
    iter 134 1706749714 = 1 ∧ iter 191 15360747425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1706749714 ↔ P 15360747425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1706749714 ≠ iter k 15360747425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2893: u = 163 + 2893*2048 = 5925027, B = 3412815634, arrivals 192/173. -/
theorem cell10_arrivals :
    iter 192 3412815634 = 1 ∧ iter 173 30715340705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3412815634 ↔ P 30715340705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3412815634 ≠ iter k 30715340705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2893: u = 1187 + 2893*4096 = 11850915, B = 6826127122, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 6826127122 = 1 ∧ iter 136 61435144097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6826127122 ↔ P 61435144097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 28862795. -/
theorem cell11_meet : iter 38 6826127122 = iter 38 61435144097 := by
  decide +kernel
/-- Cell 12 at j = 2893: u = 7331 + 2893*8192 = 23706787, B = 13655109394, arrivals 105/202. -/
theorem cell12_arrivals :
    iter 105 13655109394 = 1 ∧ iter 202 122895984545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13655109394 ↔ P 122895984545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13655109394 ≠ iter k 122895984545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2893: u = 3235 + 2893*16384 = 47402147, B = 27303636754, arrivals 195/187. -/
theorem cell13_arrivals :
    iter 195 27303636754 = 1 ∧ iter 187 245732730785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27303636754 ↔ P 245732730785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 27303636754 = iter 194 245732730785 := by
  decide +kernel
/-- Cell 14 at j = 2893: u = 11427 + 2893*32768 = 94809251, B = 54610128658, arrivals 191/123. -/
theorem cell14_arrivals :
    iter 191 54610128658 = 1 ∧ iter 123 491491157921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54610128658 ↔ P 491491157921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 54610128658 = iter 190 491491157921 := by
  decide +kernel
/-- Cell 16 at j = 2893: u = 27811 + 2893*131072 = 379219107, B = 218430205714, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 218430205714 = 1 ∧ iter 125 1965871851425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218430205714 ↔ P 1965871851425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 10823258. -/
theorem cell16_meet : iter 46 218430205714 = iter 46 1965871851425 := by
  decide +kernel
/-- Cell 17 at j = 2893: u = 224419 + 2893*262144 = 758607011, B = 436957638418, arrivals 199/164. -/
theorem cell17_arrivals :
    iter 199 436957638418 = 1 ∧ iter 164 3932618745761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436957638418 ↔ P 3932618745761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 436957638418 ≠ iter k 3932618745761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2893: u = 93347 + 2893*524288 = 1516858531, B = 873710513938, arrivals 97/227. -/
theorem cell18_arrivals :
    iter 97 873710513938 = 1 ∧ iter 227 7863394625441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873710513938 ↔ P 7863394625441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 873710513938 = iter 226 7863394625441 := by
  decide +kernel
/-- Cell 28 at j = 2893: u = 409824419 + 2893*452984832 = 1310894943395, B = 755075487395602, arrivals 167/224. -/
theorem cell28_arrivals :
    iter 167 755075487395602 = 1 ∧ iter 224 6795679386560417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755075487395602 ↔ P 6795679386560417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 755075487395602 ≠ iter k 6795679386560417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2893: [3, 9, 10, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26668306 ≠ iter k 240014753 ∧
    iter k 1706749714 ≠ iter k 15360747425 ∧
    iter k 3412815634 ≠ iter k 30715340705 ∧
    iter k 13655109394 ≠ iter k 122895984545 ∧
    iter k 436957638418 ≠ iter k 3932618745761 ∧
    iter k 755075487395602 ≠ iter k 6795679386560417 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2893
