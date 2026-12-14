import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314CrossRaySignedPurchases

open Row314Ray29Transfer (B)
open Row314CriticalOriginal (old L)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

inductive Chart where
  | crossed161 | straight165 | crossed165 | straight176

structure Row where
  depth : ℕ
  base : ℕ
  stride : ℕ
  shift : ℕ
  scale : ℕ
  clock : ℕ
  crossed : Bool

def row : Chart → Row
  | .crossed161 => ⟨161, 217176274, 143327232, 46508, 2^163*3^7, 179, true⟩
  | .straight165 => ⟨165, 169400530, 143327232, 78524, 2^163*3^10, 179, false⟩
  | .crossed165 => ⟨165, 386091154, 254803968, 10895, 2^176, 196, true⟩
  | .straight176 => ⟨176, 169400530, 143327232, 16343, 2^186*3, 202, false⟩

-- The original positive cofactor is z+1.
def index (r : Row) (z : ℕ) := (2^r.depth-7) + 2^r.depth*z
def donor (r : Row) (z : ℕ) :=
  r.base + r.stride*((r.scale-r.shift) + r.scale*z)

private def src (r : Row) : Form :=
  ⟨B (2^r.depth-7), 2972033482752*2^r.depth⟩
private def dst (r : Row) : Form :=
  ⟨r.base+r.stride*(r.scale-r.shift), r.stride*r.scale⟩
private def arm (p : Bool) (f : Form) := if p then upper f else f
def port (p : Bool) (x : ℕ) := if p then 9*x-1 else x

private theorem arm_value (f : Form) (pos : 0 < f.constant) (z : ℕ) (p : Bool) :
    value (arm p f) z = port p (value f z) := by
  cases p
  · rfl
  · exact upper_value f z pos

private theorem forms (r : Row) (z : ℕ) :
    value (src r) z = B (index r z) ∧ value (dst r) z = donor r z := by
  constructor <;> simp only [src, dst, value, index, donor, B] <;> ring

private def checks (r : Row) : Bool :=
  let s := src r
  let t := dst r
  let lo := arm r.crossed t
  let hi := arm (!r.crossed) t
  let h := r.depth+24
  decide (0 < s.constant ∧ 0 < t.constant ∧ t.constant < s.constant ∧ t.slope ≤ s.slope ∧
    2^h ∣ s.slope ∧ 2^r.clock ∣ lo.slope ∧ 2^r.clock ∣ hi.slope ∧
    endpoint s h = endpoint lo r.clock ∧ endpoint (upper s) h = endpoint hi r.clock ∧
    2 < (endpoint s h).constant ∧ 2 < (endpoint (upper s) h).constant)

private theorem checked (c : Chart) : checks (row c) = true := by
  cases c <;> decide +kernel

/-- Both ordinary meetings occur at the displayed physical clocks and above the root cycle. -/
theorem meetings (c : Chart) (z : ℕ) :
    let r := row c
    let x := B (index r z)
    let y := donor r z
    let h := r.depth+24
    shortcutStep^[h] x = shortcutStep^[r.clock] (port r.crossed y) ∧
    shortcutStep^[h] (9*x-1) = shortcutStep^[r.clock] (port (!r.crossed) y) ∧
    2 < shortcutStep^[h] x ∧ 2 < shortcutStep^[h] (9*x-1) := by
  let r := row c
  obtain ⟨ps,pt,_,_,dv,da,db,ea,eb,w0,w1⟩ := of_decide_eq_true (checked c)
  obtain ⟨s,t⟩ := forms r z
  have sup := upper_value (src r) z ps
  rw [s] at sup
  have low := arm_value (dst r) pt z r.crossed
  have high := arm_value (dst r) pt z (!r.crossed)
  rw [t] at low high
  dsimp only
  let h := (row c).depth+24
  let j := (row c).clock
  have sl := endpoint_value (src r) h z dv
  have sh := endpoint_value (upper (src r)) h z (dvd_mul_of_dvd_right dv 9)
  have dl := endpoint_value (arm r.crossed (dst r)) j z da
  have dh := endpoint_value (arm (!r.crossed) (dst r)) j z db
  rw [s] at sl
  rw [sup] at sh
  rw [low] at dl
  rw [high] at dh
  exact ⟨sl.trans ((congrArg (fun f => value f z) ea).trans dl.symm),
         sh.trans ((congrArg (fun f => value f z) eb).trans dh.symm),
         sl.symm ▸ Nat.lt_of_lt_of_le w0 (Nat.le_add_right _ _),
         sh.symm ▸ Nat.lt_of_lt_of_le w1 (Nat.le_add_right _ _)⟩

private theorem image (c : Chart) (z : ℕ) : Row314RepriceLower.DirectImages (donor (row c) z) := by
  cases c
  · exact .ray1 _
  · exact .ray0 _
  · exact .ray3 _
  · exact .ray0 _

private theorem residue (c : Chart) (z : ℕ) : donor (row c) z % 576 = 82 := by
  cases c <;> simp only [row,donor] <;> omega

/-- The donor may have a discount. Its actual original rank is strictly smaller. -/
theorem cheaper (c : Chart) (z : ℕ) :
    old (donor (row c) z) < old (B (index (row c) z)) := by
  obtain ⟨_,_,base,slope,_⟩ := of_decide_eq_true (checked c)
  obtain ⟨s,t⟩ := forms (row c) z
  have lt : donor (row c) z < B (index (row c) z) := by
    rw [←t,←s]
    exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right z slope)
  rw [Row314UnitContacts.price29]
  exact (Row314CriticalOriginal.cap_shield (residue c z)
    (Row314CarrySixShield.direct (image c z))).trans_lt
    (Nat.mul_lt_mul_of_pos_left lt Row314CriticalOriginal.lp)

theorem purchase (c : Chart) (z : ℕ) {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P)
    (below : Row314CommonRank.Below old P (B (index (row c) z))) :
    ThreeLowPairRank.Q P (B (index (row c) z)) := by
  let r := row c
  obtain ⟨lo,hi,_,_⟩ := meetings c z
  have mod := residue c z
  have q := below (donor r z) (by dsimp [r]; omega) (by dsimp [r]; omega) (cheaper c z)
  have labels {x y : ℕ} (meet : shortcutStep^[r.depth+24] x = shortcutStep^[r.clock] y) :
      P x ↔ P y := by
    rw [OneFamilyChainEndToEnd.label_iterate inv (r.depth+24) x,
        OneFamilyChainEndToEnd.label_iterate inv r.clock y,meet]
  have l := labels lo
  have h := labels hi
  by_cases flip : r.crossed = true
  · have flip' : (row c).crossed = true := flip
    simp only [port,flip',Bool.not_true,ite_true,Bool.false_eq_true,ite_false] at l h
    exact l.trans (q.symm.trans h.symm)
  · have flip' : (row c).crossed = false := Bool.eq_false_iff.mpr flip
    simp only [port,flip',Bool.not_false,ite_true,Bool.false_eq_true,ite_false] at l h
    exact l.trans (q.trans h.symm)

private theorem chart_index (c : Chart) {t : ℕ} (addr : 2^(row c).depth ∣ t+7) :
    ∃ z, t = index (row c) z := by
  have big : 7 ≤ 2^(row c).depth := by cases c <;> decide +kernel
  obtain ⟨u,eq⟩ := addr
  cases u with
  | zero => simp at eq
  | succ z =>
    refine ⟨z,?_⟩
    rw [Nat.mul_succ] at eq
    unfold index
    omega

/-- An original ray-29 buyer on the cylinder buys its comparison at its actual price. -/
theorem purchase_on (c : Chart) {t : ℕ} (addr : 2^(row c).depth ∣ t+7)
    {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P)
    (below : Row314CommonRank.Below old P (B t)) : ThreeLowPairRank.Q P (B t) := by
  obtain ⟨z,rfl⟩ := chart_index c addr
  exact purchase c z inv below

def By (H n : ℕ) : Prop := ∃ j ≤ H, shortcutStep^[j] n = 1

private theorem root_cycle (k : ℕ) : ∀ x : ℕ, (x = 1 ∨ x = 2) →
    shortcutStep^[k] x = 1 ∨ shortcutStep^[k] x = 2 := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro x h
    rw [Function.iterate_succ_apply]
    apply ih
    rcases h with rfl|rfl <;> decide +kernel

private theorem sooner {x y h j H : ℕ} (lag : h < j) (wide : 2 < shortcutStep^[h] x)
    (join : shortcutStep^[h] x = shortcutStep^[j] y) (hit : By H y) :
    ∃ k < H, shortcutStep^[k] x = 1 := by
  obtain ⟨l,bound,root⟩ := hit
  have after : j ≤ l := by
    by_contra! bad
    have eq : j = (j-l)+l := by omega
    have small := root_cycle (j-l) 1 (Or.inl rfl)
    rw [join,eq,Function.iterate_add_apply,root] at wide
    omega
  refine ⟨l-j+h,by omega,?_⟩
  rw [Function.iterate_add_apply,join,←Function.iterate_add_apply,
      show l-j+j = l by omega,root]

/-- The two positive-offset charts transfer every finite deadline at strict original price. -/
theorem prior_deadline (c : Chart) {t : ℕ} (addr : 2^(row c).depth ∣ t+7)
    (lag : (row c).depth+24 < (row c).clock) :
    ∃ y, old y < old (B t) ∧ ∀ H, By H y → By H (9*y-1) →
      (∃ k < H, shortcutStep^[k] (B t) = 1) ∧ (∃ k < H, shortcutStep^[k] (9*B t-1) = 1) := by
  obtain ⟨z,rfl⟩ := chart_index c addr
  refine ⟨donor (row c) z,cheaper c z,?_⟩
  intro H lower upper
  obtain ⟨lo,hi,wl,wh⟩ := meetings c z
  cases flip : (row c).crossed <;> simp only [port,flip,Bool.not_true,Bool.not_false,
      ite_true,Bool.false_eq_true,ite_false] at lo hi
  · exact ⟨sooner lag wl lo lower,sooner lag wh hi upper⟩
  · exact ⟨sooner lag wl lo upper,sooner lag wh hi lower⟩

end CollatzConjecture.Row314CrossRaySignedPurchases
