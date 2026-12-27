set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3212.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3212, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3212 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3212.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3212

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










/-- Cell 0 at j = 3212: u = 0 + 3212*2 = 6424, B = 3700306, arrivals 76/125. -/
theorem cell0_arrivals :
    iter 76 3700306 = 1 ∧ iter 125 33302753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3700306 ↔ P 33302753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3700306 ≠ iter k 33302753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3212: u = 1 + 3212*4 = 12849, B = 7401106, arrivals 96/96. -/
theorem cell1_arrivals :
    iter 96 7401106 = 1 ∧ iter 96 66609953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7401106 ↔ P 66609953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 41726. -/
theorem cell1_meet : iter 36 7401106 = iter 36 66609953 := by
  decide +kernel
/-- Cell 2 at j = 3212: u = 7 + 3212*8 = 25703, B = 14805010, arrivals 135/135. -/
theorem cell2_arrivals :
    iter 135 14805010 = 1 ∧ iter 135 133245089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14805010 ↔ P 133245089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 52, value 929. -/
theorem cell2_meet : iter 52 14805010 = iter 52 133245089 := by
  decide +kernel
/-- Cell 3 at j = 3212: u = 11 + 3212*16 = 51403, B = 29608210, arrivals 128/128. -/
theorem cell3_arrivals :
    iter 128 29608210 = 1 ∧ iter 128 266473889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29608210 ↔ P 266473889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 2707202. -/
theorem cell3_meet : iter 51 29608210 = iter 51 266473889 := by
  decide +kernel
/-- Cell 4 at j = 3212: u = 19 + 3212*32 = 102803, B = 59214610, arrivals 80/145. -/
theorem cell4_arrivals :
    iter 80 59214610 = 1 ∧ iter 145 532931489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59214610 ↔ P 532931489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59214610 ≠ iter k 532931489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3212: u = 3 + 3212*64 = 205571, B = 118408978, arrivals 157/138. -/
theorem cell5_arrivals :
    iter 157 118408978 = 1 ∧ iter 138 1065680801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118408978 ↔ P 1065680801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118408978 ≠ iter k 1065680801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3212: u = 99 + 3212*128 = 411235, B = 236871442, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 236871442 = 1 ∧ iter 101 2131842977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236871442 ↔ P 2131842977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 13339064. -/
theorem cell6_meet : iter 20 236871442 = iter 20 2131842977 := by
  decide +kernel
/-- Cell 7 at j = 3212: u = 35 + 3212*256 = 822307, B = 473648914, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 473648914 = 1 ∧ iter 140 4262840225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473648914 ↔ P 4262840225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47418374. -/
theorem cell7_meet : iter 16 473648914 = iter 16 4262840225 := by
  decide +kernel
/-- Cell 8 at j = 3212: u = 419 + 3212*512 = 1644963, B = 947498770, arrivals 117/65. -/
theorem cell8_arrivals :
    iter 117 947498770 = 1 ∧ iter 65 8527488929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947498770 ↔ P 8527488929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 116, value 2. -/
theorem cell8_meet : iter 116 947498770 = iter 116 8527488929 := by
  decide +kernel
/-- Cell 9 at j = 3212: u = 675 + 3212*1024 = 3289763, B = 1894903570, arrivals 150/169. -/
theorem cell9_arrivals :
    iter 150 1894903570 = 1 ∧ iter 169 17054132129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1894903570 ↔ P 17054132129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1894903570 ≠ iter k 17054132129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3212: u = 163 + 3212*2048 = 6578339, B = 3789123346, arrivals 119/189. -/
theorem cell10_arrivals :
    iter 119 3789123346 = 1 ∧ iter 189 34102110113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3789123346 ↔ P 34102110113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3789123346 = iter 188 34102110113 := by
  decide +kernel
/-- Cell 11 at j = 3212: u = 1187 + 3212*4096 = 13157539, B = 7578742546, arrivals 152/120. -/
theorem cell11_arrivals :
    iter 152 7578742546 = 1 ∧ iter 120 68208682913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7578742546 ↔ P 68208682913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 7578742546 = iter 151 68208682913 := by
  decide +kernel
/-- Cell 12 at j = 3212: u = 7331 + 3212*8192 = 26320035, B = 15160340242, arrivals 145/153. -/
theorem cell12_arrivals :
    iter 145 15160340242 = 1 ∧ iter 153 136443062177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15160340242 ↔ P 136443062177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 15160340242 = iter 152 136443062177 := by
  decide +kernel
/-- Cell 13 at j = 3212: u = 3235 + 3212*16384 = 52628643, B = 30314098450, arrivals 176/295. -/
theorem cell13_arrivals :
    iter 176 30314098450 = 1 ∧ iter 295 272826886049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30314098450 ↔ P 272826886049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30314098450 ≠ iter k 272826886049 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3212: u = 11427 + 3212*32768 = 105262243, B = 60631052050, arrivals 174/155. -/
theorem cell14_arrivals :
    iter 174 60631052050 = 1 ∧ iter 155 545679468449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60631052050 ↔ P 545679468449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60631052050 ≠ iter k 545679468449 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3212: u = 27811 + 3212*131072 = 421031075, B = 242513899282, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 242513899282 = 1 ∧ iter 176 2182625093537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242513899282 ↔ P 2182625093537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 67, value 82218746. -/
theorem cell16_meet : iter 67 242513899282 = iter 67 2182625093537 := by
  decide +kernel
/-- Cell 17 at j = 3212: u = 224419 + 3212*262144 = 842230947, B = 485125025554, arrivals 150/215. -/
theorem cell17_arrivals :
    iter 150 485125025554 = 1 ∧ iter 215 4366125229985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485125025554 ↔ P 4366125229985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 485125025554 ≠ iter k 4366125229985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3212: u = 93347 + 3212*524288 = 1684106403, B = 970045288210, arrivals 216/216. -/
theorem cell18_arrivals :
    iter 216 970045288210 = 1 ∧ iter 216 8730407593889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970045288210 ↔ P 8730407593889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 42, value 256351601. -/
theorem cell18_meet : iter 42 970045288210 = iter 42 8730407593889 := by
  decide +kernel
/-- Cell 28 at j = 3212: u = 409824419 + 3212*452984832 = 1455397104803, B = 838308732366610, arrivals 221/259. -/
theorem cell28_arrivals :
    iter 221 838308732366610 = 1 ∧ iter 259 7544778591299489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838308732366610 ↔ P 7544778591299489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 838308732366610 = iter 258 7544778591299489 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3212: [0, 4, 5, 9, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3700306 ≠ iter k 33302753 ∧
    iter k 59214610 ≠ iter k 532931489 ∧
    iter k 118408978 ≠ iter k 1065680801 ∧
    iter k 1894903570 ≠ iter k 17054132129 ∧
    iter k 30314098450 ≠ iter k 272826886049 ∧
    iter k 60631052050 ≠ iter k 545679468449 ∧
    iter k 485125025554 ≠ iter k 4366125229985 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3212
