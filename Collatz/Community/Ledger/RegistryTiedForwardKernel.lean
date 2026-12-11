import Collatz.Community.Ledger.RegistryRowPrice
import Collatz.Community.Ledger.TowerJumpIsCollatz

/-! A finite affine certificate that one literal forward arm cannot pay along
an entire live request row. -/
namespace CollatzConjecture.RegistryTiedForwardKernel

open Function TriplingOneFamilySparseRequests FullHorizonOccupancy
open TowerJumpIsCollatz (ss_even ss_odd)

abbrev Affine := ℕ × ℕ

def value (A : Affine) (t : ℕ) : ℕ := A.1 + A.2*t

def scale (k : ℕ) (A : Affine) : Affine := (k*A.1,k*A.2)

def lePair (A B : Affine) : Prop := A.1 ≤ B.1 ∧ A.2 ≤ B.2

def ltPair (A B : Affine) : Prop := A.1 < B.1 ∧ A.2 ≤ B.2

instance (A B : Affine) : Decidable (lePair A B) := inferInstanceAs (Decidable (_ ∧ _))
instance (A B : Affine) : Decidable (ltPair A B) := inferInstanceAs (Decidable (_ ∧ _))

private theorem value_scale (k : ℕ) (A : Affine) (t : ℕ) :
    value (scale k A) t = k*value A t := by unfold value scale; ring

private theorem le_value {A B : Affine} (h : lePair A B) (t : ℕ) : value A t ≤ value B t :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_right t h.2)

private theorem lt_value {A B : Affine} (h : ltPair A B) (t : ℕ) : value A t < value B t :=
  Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right t h.2)

def advance (j : ℕ) (A : Affine) : Affine :=
  (shortcutStep^[j] A.1, shortcutSlope j A.1*(A.2/2^j))

private theorem advance_value {j : ℕ} {A : Affine} (h : 2^j ∣ A.2) (t : ℕ) :
    value (advance j A) t=shortcutStep^[j] (value A t) := by
  have stride : 2^j*(A.2/2^j)=A.2 := Nat.mul_div_cancel' h
  have split : A.1 + A.2*t = A.1 + 2^j*((A.2/2^j)*t) := by
    rw [← Nat.mul_assoc,stride]
  change shortcutStep^[j] A.1+(shortcutSlope j A.1*(A.2/2^j))*t=
    shortcutStep^[j] (A.1+A.2*t)
  rw [split,shortcutIterate_add_pow,Nat.mul_assoc]

def aligned (A B X : Affine) (a v : ℕ) : Bool :=
  decide (advance a A=advance v X) &&
  (List.range v).all (fun i => decide (ltPair B (scale 196609 (advance i X)))) &&
  (List.range 19).any (fun e => decide (
    lePair (scale (2^(a-(v+e))) B) (scale (2^(v+e-a)) A) ∧
    ltPair (scale (2^e) B) (scale 196609 A)))

private theorem reorder_exponents {a b x y : ℕ}
    (h : 2^(a-b)*y ≤ 2^(b-a)*x) : 2^a*y ≤ 2^b*x := by
  by_cases ord : a ≤ b
  · rw [Nat.sub_eq_zero_of_le ord,pow_zero,one_mul] at h
    calc
      2^a*y ≤ 2^a*(2^(b-a)*x) := Nat.mul_le_mul_left _ h
      _ = 2^b*x := by rw [← Nat.mul_assoc,← pow_add,show a+(b-a)=b by omega]
  · rw [show b-a=0 by omega,pow_zero,one_mul] at h
    calc
      2^a*y = 2^b*(2^(a-b)*y) := by rw [← Nat.mul_assoc,← pow_add,show b+(a-b)=a by omega]
      _ ≤ 2^b*x := Nat.mul_le_mul_left _ h

private theorem log_alignment {a b x y : ℕ} (yp : 0 < y) (h : 2^a*y ≤ 2^b*x) :
    y.log2+a ≤ x.log2+b := by
  have low : 2^y.log2 ≤ y := (Nat.le_log2 yp.ne').mp le_rfl
  have high : x < 2^(x.log2+1) := Nat.lt_log2_self
  have powBound : 2^(y.log2+a) < 2^(x.log2+b+1) := calc
    _ = 2^a*2^y.log2 := by rw [show y.log2+a=a+y.log2 by omega,pow_add]
    _ ≤ 2^a*y := Nat.mul_le_mul_left _ low
    _ ≤ 2^b*x := h
    _ < 2^b*2^(x.log2+1) := Nat.mul_lt_mul_of_pos_left high (by positivity)
    _ = _ := by rw [← pow_add,show b+(x.log2+1)=x.log2+b+1 by omega]
  have ix := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powBound
  omega

private theorem at_most_halves (j x : ℕ) : x ≤ 2^j*shortcutStep^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step (y : ℕ) : y ≤ 2*shortcutStep y := by
      by_cases even : y%2=0
      · rw [ss_even _ even]; omega
      · rw [ss_odd _ (by omega)]; omega
    calc
      x ≤ 2^j*shortcutStep^[j] x := ih
      _ ≤ 2^j*(2*shortcutStep (shortcutStep^[j] x)) := Nat.mul_le_mul_left _ (step _)
      _ = 2^(j+1)*shortcutStep^[j+1] x := by
        rw [pow_succ,Nat.mul_assoc,iterate_succ_apply']

private theorem live_reserve {n i e : ℕ} (alive : Live n) (clock : i ≤ n.log2+1+e) :
    n ≤ 2^e*shortcutStep^[i] n := by
  let d := min i (n.log2+1)
  have h := alive.2 d (min_le_right _ _)
  have hi : i-d ≤ e := by dsimp [d]; omega
  have htail := at_most_halves (i-d) (shortcutStep^[d] n)
  rw [← iterate_add_apply,show i-d+d=i by dsimp [d]; omega] at htail
  exact h.trans (htail.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)))

/-- Soundness of the affine alignment test, with the inclusive parent and
source horizons and the original fee. -/
theorem aligned_sound {A B X : Affine} {a v t : ℕ}
    (sourceBits : 2^a ∣ A.2) (armBits : 2^v ∣ X.2)
    (parentPos : 0 < value B t) (alive : Live (value A t)) (safe : aligned A B X a v=true) :
    ∀ j ≤ (value B t).log2+1, value B t < 196609*shortcutStep^[j] (value X t) := by
  have flags := safe
  simp only [aligned,Bool.and_eq_true_iff,decide_eq_true_eq] at flags
  obtain ⟨⟨join,early⟩,late⟩ := flags
  intro j clk
  by_cases within : j < v
  · have d : 2^j ∣ X.2 := (pow_dvd_pow 2 (by omega : j ≤ v)).trans armBits
    have cert := List.all_eq_true.mp early j (List.mem_range.mpr within)
    have price := lt_value (of_decide_eq_true cert) t
    rw [value_scale,advance_value d] at price
    exact price
  · obtain ⟨e,_,ready⟩ := List.any_eq_true.mp late
    obtain ⟨allow,budget⟩ := of_decide_eq_true ready
    have cost := lt_value budget t
    rw [value_scale,value_scale] at cost
    have cmp := le_value allow t
    rw [value_scale,value_scale] at cmp
    have log := log_alignment parentPos (reorder_exponents cmp)
    have matchValue := congrArg (fun p => value p t) join
    rw [advance_value sourceBits,advance_value armBits] at matchValue
    have commute : shortcutStep^[j] (value X t) = shortcutStep^[a+(j-v)] (value A t) := by
      calc
        _ = shortcutStep^[j-v] (shortcutStep^[v] (value X t)) := by
          rw [← iterate_add_apply,show j-v+v=j by omega]
        _ = shortcutStep^[j-v] (shortcutStep^[a] (value A t)) := by rw [matchValue]
        _ = _ := by rw [← iterate_add_apply,Nat.add_comm]
    have bound := live_reserve alive (show a+(j-v) ≤ (value A t).log2+1+e by omega)
    rw [← commute] at bound
    by_contra! pay
    have impossible : 196609*value A t ≤ 2^e*value B t := calc
      _ ≤ 196609*(2^e*shortcutStep^[j] (value X t)) := Nat.mul_le_mul_left _ bound
      _ = 2^e*(196609*shortcutStep^[j] (value X t)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ pay
    exact (not_le_of_gt cost) impossible

def sourcePair (r : RequestRay) : Affine := (r.sourceBase,r.sourceStride)

def parentPair (r : RequestRay) : Affine := (r.parentBase,r.parentStride)

def upperPair (r : RequestRay) : Affine := (9*r.parentBase-1,9*r.parentStride)

def depth (stride : ℕ) : ℕ := (stride.gcd (2^64)).log2

def check (r : RequestRay) : Bool :=
  let a := depth r.sourceStride
  let v := depth r.parentStride
  decide (0 < r.parentBase ∧ 2^a ∣ r.sourceStride ∧ 2^v ∣ r.parentStride) &&
  (aligned (sourcePair r) (parentPair r) (parentPair r) a v ||
    aligned (sourcePair r) (parentPair r) (upperPair r) a v)

def NoForward (B X : ℕ) : Prop :=
  ∀ j ≤ B.log2+1, B < 196609*shortcutStep^[j] X

/-- A single successful row annotation is enough, independently of how many
other requests share the same physical parent. -/
theorem sound {r : RequestRay} {t : ℕ} (safe : check r=true) (live : Live (source r t)) :
    NoForward (parent r t) (parent r t) ∨ NoForward (parent r t) (9*parent r t-1) := by
  let a := depth r.sourceStride
  let v := depth r.parentStride
  have bools := Bool.and_eq_true_iff.mp safe
  obtain ⟨bpos,ds,dp⟩ : 0 < r.parentBase ∧ 2^a ∣ r.sourceStride ∧ 2^v ∣ r.parentStride :=
    of_decide_eq_true bools.1
  have bphys : 0 < value (parentPair r) t := by change 0 < r.parentBase+r.parentStride*t; omega
  rcases Bool.or_eq_true_iff.mp bools.2 with low | up
  · exact Or.inl (aligned_sound (A:=sourcePair r) (X:=parentPair r) ds dp bphys live low)
  · have dUp : 2^v ∣ (upperPair r).2 := dp.mul_left 9
    have miss := aligned_sound (A:=sourcePair r) (B:=parentPair r) (X:=upperPair r) ds dUp bphys live up
    have eq : value (upperPair r) t=9*parent r t-1 := by
      unfold value upperPair parent
      dsimp only
      simp only [Nat.mul_add,← Nat.mul_assoc]
      omega
    rw [eq] at miss
    exact Or.inr miss

#print axioms aligned_sound
#print axioms sound
end CollatzConjecture.RegistryTiedForwardKernel
