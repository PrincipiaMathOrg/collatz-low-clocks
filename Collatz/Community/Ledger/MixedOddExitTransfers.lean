import Collatz.Community.Ledger.Row224TwoAnchorDescent

/-!
Two first purchases and seven reductions to two odd progressions.
All use one elementary two-price rank. No previous payment at another
rank is assumed. The helpers remain obligations. The seven paths use
at most four purchases each, with the first two progressions below
giving additional single-purchase alternatives.

The seven short paths are from the independent referee of the matrix
rank construction. The row-314 affine helper also occurs in n-b092a90656.
-/

namespace CollatzConjecture.MixedOddExitTransfers
open Function
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form value upper endpoint Gate connects)
open private endpoints_labels endpoint_value label from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

def price (b : ℕ) : ℕ :=
  if b % 144 = 109 ∨ b % 512 = 118 ∨ b % 512 = 146 then b else 1024*b

def Exit (c : ℕ) : Prop := 2^13 * 9 ∣ c+35 ∨ 2^26 * 9 ∣ c+1907

theorem exit_row {c : ℕ} (h : Exit c) : 0 < c ∧ c%144=109 ∧ c%9=1 ∧ price c=c := by
  unfold Exit at h
  have row : c%144 = 109 := by omega
  rw [price, ite_eq_left (Or.inl row)]
  omega

private theorem affine_trace {a m i b d : ℕ} (k : ℕ)
    (h : 2^i ∣ m ∧ endpoint ⟨a,m⟩ i = ⟨b,d⟩) :
    shortcutStep^[i] (a+m*k) = b+d*k := by
  change shortcutStep^[i] (value ⟨a,m⟩ k) = value ⟨b,d⟩ k
  rw [endpoint_value _ _ _ h.1, h.2]

private theorem across {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j : ℕ} (e : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  rw [label inv i x, label inv j y, e]

theorem contacts224 (k : ℕ) :
    let b := 100 + 3888*k
    let c := 118 + 4608*k
    shortcutStep^[3] b = shortcutStep^[8] c ∧
      shortcutStep^[4] (9*b-1) = shortcutStep^[9] (9*c-1) ∧
      b%9=1 ∧ c%9=1 ∧ price c < price b := by
  dsimp only
  rw [show 9*(100+3888*k)-1=899+34992*k by omega,
      show 9*(118+4608*k)-1=1061+41472*k by omega]
  refine ⟨?_, ?_, ?_⟩
  · exact (affine_trace (a:=100) (m:=3888) (i:=3) (b:=38) (d:=1458) k (by decide +kernel)).trans
      (affine_trace (i:=8) (a:=118) (m:=4608) (b:=38) (d:=1458) k (by decide +kernel)).symm
  · exact (affine_trace (a:=899) (m:=34992) (i:=4) (b:=506) (d:=19683) k (by decide +kernel)).trans
      (affine_trace (i:=9) (a:=1061) (m:=41472) (b:=506) (d:=19683) k (by decide +kernel)).symm
  · unfold price
    split_ifs <;> omega

theorem contacts314 (k : ℕ) :
    let b := 36658 + 82944*k
    let c := 65170 + 147456*k
    shortcutStep^[4] b = shortcutStep^[8] c ∧
      shortcutStep^[10] (9*b-1) = shortcutStep^[14] (9*c-1) ∧
      b%9=1 ∧ c%9=1 ∧ price c < price b := by
  dsimp only
  rw [show 9*(36658+82944*k)-1=329921+746496*k by omega,
      show 9*(65170+147456*k)-1=586529+1327104*k by omega]
  refine ⟨?_, ?_, ?_⟩
  · exact (affine_trace (a:=36658) (m:=82944) (i:=4) (b:=20621) (d:=46656) k (by decide +kernel)).trans
      (affine_trace (i:=8) (a:=65170) (m:=147456) (b:=20621) (d:=46656) k (by decide +kernel)).symm
  · exact (affine_trace (a:=329921) (m:=746496) (i:=10) (b:=78293) (d:=177147) k (by decide +kernel)).trans
      (affine_trace (i:=14) (a:=586529) (m:=1327104) (b:=78293) (d:=177147) k (by decide +kernel)).symm
  · unfold price
    split_ifs <;> omega

theorem first_purchases {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (Q P (100+3888*k) ↔ Q P (118+4608*k)) ∧
    (Q P (36658+82944*k) ↔ Q P (65170+147456*k)) := by
  obtain ⟨a,b,_⟩ := contacts224 k
  obtain ⟨c,d,_⟩ := contacts314 k
  exact ⟨iff_congr (across inv a) (across inv b), iff_congr (across inv c) (across inv d)⟩

/-! A path through the odd exits. A form encodes constant + slope * k. -/

private def Good (s : Form) (g : Gate) : Prop :=
  0 < g.form.constant ∧ 2^g.clocks ∣ g.form.slope ∧
  ((2^13*9 ∣ g.form.constant+35 ∧ 2^13*9 ∣ g.form.slope) ∨
   (2^26*9 ∣ g.form.constant+1907 ∧ 2^26*9 ∣ g.form.slope)) ∧
  g.form.constant < 1024*s.constant ∧ g.form.slope ≤ 1024*s.slope

private instance (s : Form) (g : Gate) : Decidable (Good s g) := by
  unfold Good
  infer_instance

private def Check (s : Form) (j : ℕ) (gs : List Gate) : Prop :=
  0 < s.constant ∧ 2^j ∣ s.slope ∧ gs.length ≤ 4 ∧
  gs.all (fun g => decide (Good s g)) = true ∧
  connects (endpoint s j) gs (endpoint (upper s) j) = true

private instance (s : Form) (j : ℕ) (gs : List Gate) : Decidable (Check s j gs) := by
  unfold Check
  infer_instance

-- Avoid generating the shared value.eq_1 declaration in a second ledger file.
private theorem value_as_sum (f : Form) (k : ℕ) :
    value f k = f.constant + f.slope*k := rfl

private theorem cross {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s : Form} {g : Gate} (h : Good s g) (k : ℕ)
    (pay : ∀ c, Exit c → c < 1024*value s k → Q P c) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨pos,prec,tgt,small,step⟩ := h
  have out : Exit (value g.form k) := by
    rw [value_as_sum]
    unfold Exit
    rcases tgt with ⟨a,b⟩ | ⟨a,b⟩
    · left
      rw [Nat.add_right_comm]
      exact dvd_add a (dvd_mul_of_dvd_left b _)
    · right
      rw [Nat.add_right_comm]
      exact dvd_add a (dvd_mul_of_dvd_left b _)
  have lt : value g.form k < 1024*value s k := by
    rw [value_as_sum, value_as_sum]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right _ step)
  obtain ⟨lo,hi⟩ := endpoints_labels inv (f:=g.form) (j:=g.clocks) (k:=k) pos prec
  have link := lo.symm.trans ((pay _ out lt).trans hi)
  cases d : g.backwards
  · simpa [Gate.entry,Gate.exit,d] using link
  · simpa [Gate.entry,Gate.exit,d] using link.symm

private theorem path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s x y : Form} {gs : List Gate}
    (good : gs.all (fun g => decide (Good s g)) = true)
    (chain : connects x gs y = true) (k : ℕ)
    (pay : ∀ c, Exit c → c < 1024*value s k → Q P c) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have e : x = y := of_decide_eq_true chain
    rw [e]
  | cons g gs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨matchG,next⟩ := Bool.and_eq_true_iff.mp chain
    have e : x = g.entry := of_decide_eq_true matchG
    rw [e]
    exact (cross inv (s:=s) (g:=g) (of_decide_eq_true first) k pay).trans (ih rest next)

private theorem via_path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s : Form} {j : ℕ} {gs : List Gate} (chk : Check s j gs) (k : ℕ)
    {b : ℕ} (addr : value s k = b)
    (pay : ∀ c, Exit c → c < 1024*b → Q P c) : Q P b := by
  subst b
  obtain ⟨pos,prec,_,good,chain⟩ := chk
  obtain ⟨lo,hi⟩ := endpoints_labels inv (f:=s) (j:=j) (k:=k) pos prec
  exact lo.trans ((path inv good chain k pay).trans hi.symm)

private def gate (u d r v : ℕ) (back : Bool) : Gate :=
  ⟨⟨2^r*3^v*u - d, 2^r*3^v*9⟩,r,back⟩

private theorem row26 : Check ⟨294886,294912⟩ 15
    [gate 9 35 14 1 false, gate 9 35 13 2 true, gate 9 35 16 0 false] := by
  decide +kernel

private theorem row17 : Check ⟨1207959535,1207959552⟩ 27
    [gate 9 1907 26 5 false, gate 9 35 15 8 false, gate 9 35 13 10 true, gate 9 35 28 0 false] := by
  decide +kernel

private theorem row5 : Check ⟨1572859,4718592⟩ 19
    [gate 3 35 13 6 false, gate 3 35 15 4 true, gate 3 1907 26 1 true] := by
  decide +kernel

private theorem row134 : Check ⟨9663676282,9663676416⟩ 30
    [gate 9 1907 26 5 false, gate 9 35 15 8 false, gate 9 35 14 9 true] := by
  decide +kernel

private theorem row12 : Check ⟨67108852,603979776⟩ 26
    [gate 1 35 28 2 true, gate 1 35 13 12 false, gate 1 35 22 3 true, gate 1 1907 27 4 true] := by
  decide +kernel

private theorem row206 : Check ⟨309237645106,309237645312⟩ 35
    [gate 9 35 19 14 true, gate 9 35 13 18 false, gate 9 35 30 1 true, gate 9 1907 38 0 true] := by
  decide +kernel

private theorem row1 : Check ⟨524287,4718592⟩ 19
    [gate 1 35 25 2 true, gate 1 35 13 10 false, gate 1 35 21 2 true] := by
  decide +kernel

/-- Positive callers b = -a + 2^k t with b ≡ 1 mod 9, at
(a,k) = (26,15), (17,27), (5,19), (134,30), (12,26), (206,35), (1,19).
Each disjunct writes the two congruences as a single progression. -/
def Deep (b : ℕ) : Prop :=
  b % 294912 = 294886 ∨
  b % 1207959552 = 1207959535 ∨
  b % 4718592 = 1572859 ∨
  b % 9663676416 = 9663676282 ∨
  b % 603979776 = 67108852 ∨
  b % 309237645312 = 309237645106 ∨
  b % 4718592 = 524287

/-- For these sources, agreement at the two odd exit progressions,
restricted to the strictly cheaper callers, suffices. -/
theorem seven_to_two {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (h : Deep b) (pay : ∀ c, Exit c → price c < price b → Q P c) : Q P b := by
  have big : price b = 1024*b := by
    unfold price
    apply ite_eq_right
    rcases h with h|h|h|h|h|h|h <;> omega
  have buy : ∀ c, Exit c → c < 1024*b → Q P c := by
    intro c out small
    apply pay c out
    rw [(exit_row out).2.2.2,big]
    exact small
  rcases h with h|h|h|h|h|h|h
  · exact via_path (b:=b) inv row26 (b/294912) (by simp only [value_as_sum]; omega) buy
  · exact via_path (b:=b) inv row17 (b/1207959552) (by simp only [value_as_sum]; omega) buy
  · exact via_path (b:=b) inv row5 (b/4718592) (by simp only [value_as_sum]; omega) buy
  · exact via_path (b:=b) inv row134 (b/9663676416) (by simp only [value_as_sum]; omega) buy
  · exact via_path (b:=b) inv row12 (b/603979776) (by simp only [value_as_sum]; omega) buy
  · exact via_path (b:=b) inv row206 (b/309237645312) (by simp only [value_as_sum]; omega) buy
  · exact via_path (b:=b) inv row1 (b/4718592) (by simp only [value_as_sum]; omega) buy

#print axioms first_purchases
#print axioms seven_to_two

end CollatzConjecture.MixedOddExitTransfers
