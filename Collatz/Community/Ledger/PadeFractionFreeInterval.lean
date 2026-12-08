import Collatz.Community.Ledger.PadePrimeFreeCore

/-!
Unreduced rational interval arithmetic for the existing exact Padé checker.
This changes finite evaluation only. The original expression semantics,
forward identities, numeric theta proof and multi-affine corner theorem retain
all original source277 and Principia authors' mathematical/proof credit.
Every finite arithmetic operation is integer arithmetic; no native evaluator
or extra axiom is used. Denominator positivity is proved, never assumed by the
public rational-input checker.
-/
namespace CollatzConjecture.FractionFreeInterval
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

structure Fraction where
  num : ℤ
  den : ℕ
  deriving DecidableEq, Repr

namespace Fraction

def Valid (a : Fraction) : Prop := 0 < a.den
instance (a : Fraction) : Decidable (Valid a) := inferInstanceAs (Decidable (0 < a.den))
noncomputable def val (a : Fraction) : ℝ := (a.num:ℝ)/(a.den:ℝ)
def ofRat (q : ℚ) : Fraction := ⟨q.num,q.den⟩
def zero : Fraction := ⟨0,1⟩
def one : Fraction := ⟨1,1⟩
def add (a b : Fraction) : Fraction :=
  ⟨a.num*(b.den:ℤ)+b.num*(a.den:ℤ),a.den*b.den⟩
def neg (a : Fraction) : Fraction := ⟨-a.num,a.den⟩
def sub (a b : Fraction) : Fraction := add a (neg b)
def mul (a b : Fraction) : Fraction := ⟨a.num*b.num,a.den*b.den⟩
def recip (a : Fraction) : Fraction := ⟨a.den,a.num.natAbs⟩
def Le (a b : Fraction) : Prop := a.num*(b.den:ℤ) ≤ b.num*(a.den:ℤ)
instance (a b : Fraction) : Decidable (Le a b) := inferInstanceAs (Decidable (_ ≤ _))
def chooseMin (a b : Fraction) : Fraction := if Le a b then a else b
def chooseMax (a b : Fraction) : Fraction := if Le a b then b else a

theorem ofRat_valid (q : ℚ) : Valid (ofRat q) := q.den_pos
theorem ofRat_val (q : ℚ) : val (ofRat q) = (q:ℝ) := by
  simp only [val,ofRat,Rat.cast_def]
theorem zero_valid : Valid zero := by decide +kernel
theorem one_valid : Valid one := by decide +kernel
theorem zero_val : val zero = 0 := by simp [val,zero]
theorem one_val : val one = 1 := by simp [val,one]

theorem add_valid {a b : Fraction} (ha : Valid a) (hb : Valid b) : Valid (add a b) :=
  Nat.mul_pos ha hb
theorem neg_valid {a : Fraction} (ha : Valid a) : Valid (neg a) := ha
theorem sub_valid {a b : Fraction} (ha : Valid a) (hb : Valid b) : Valid (sub a b) :=
  add_valid ha (neg_valid hb)
theorem mul_valid {a b : Fraction} (ha : Valid a) (hb : Valid b) : Valid (mul a b) :=
  Nat.mul_pos ha hb

theorem den_pos {a : Fraction} (ha : Valid a) : (0:ℝ) < a.den := by exact_mod_cast ha
theorem den_ne_zero {a : Fraction} (ha : Valid a) : (a.den:ℝ) ≠ 0 := (den_pos ha).ne'

theorem add_val {a b : Fraction} (ha : Valid a) (hb : Valid b) :
    val (add a b) = val a+val b := by
  have hda := den_ne_zero ha
  have hdb := den_ne_zero hb
  simp only [val,add,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp

theorem neg_val (a : Fraction) : val (neg a) = -val a := by simp only [val,neg,Int.cast_neg,neg_div]
theorem sub_val {a b : Fraction} (ha : Valid a) (hb : Valid b) :
    val (sub a b) = val a-val b := by
  rw [sub,add_val ha (neg_valid hb),neg_val,sub_eq_add_neg]
theorem mul_val {a b : Fraction} (_ha : Valid a) (_hb : Valid b) :
    val (mul a b) = val a*val b := by
  simp only [val,mul,Int.cast_mul,Nat.cast_mul]
  exact (div_mul_div_comm (a.num:ℝ) (a.den:ℝ) (b.num:ℝ) (b.den:ℝ)).symm

theorem le_iff {a b : Fraction} (ha : Valid a) (hb : Valid b) :
    Le a b ↔ val a ≤ val b := by
  rw [val,val,div_le_div_iff₀ (den_pos ha) (den_pos hb)]
  exact_mod_cast (Iff.rfl : Le a b ↔ a.num*(b.den:ℤ) ≤ b.num*(a.den:ℤ))

theorem nonneg_iff {a : Fraction} (ha : Valid a) : 0 ≤ a.num ↔ 0 ≤ val a := by
  rw [val,le_div_iff₀ (den_pos ha)]
  simp only [zero_mul]
  constructor <;> intro h <;> exact_mod_cast h
theorem pos_iff {a : Fraction} (ha : Valid a) : 0 < a.num ↔ 0 < val a := by
  rw [val,lt_div_iff₀ (den_pos ha)]
  simp only [zero_mul,Int.cast_pos]

theorem min_valid {a b : Fraction} (ha : Valid a) (hb : Valid b) : Valid (chooseMin a b) := by
  unfold chooseMin
  split <;> assumption
theorem max_valid {a b : Fraction} (ha : Valid a) (hb : Valid b) : Valid (chooseMax a b) := by
  unfold chooseMax
  split <;> assumption
theorem min_val {a b : Fraction} (ha : Valid a) (hb : Valid b) :
    val (chooseMin a b) = min (val a) (val b) := by
  unfold chooseMin
  split
  · exact (min_eq_left ((le_iff ha hb).mp ‹Le a b›)).symm
  · have hb' : val b ≤ val a := (not_le.mp (fun h=>‹¬Le a b› ((le_iff ha hb).mpr h))).le
    exact (min_eq_right hb').symm
theorem max_val {a b : Fraction} (ha : Valid a) (hb : Valid b) :
    val (chooseMax a b) = max (val a) (val b) := by
  unfold chooseMax
  split
  · exact (max_eq_right ((le_iff ha hb).mp ‹Le a b›)).symm
  · have hb' : val b ≤ val a := (not_le.mp (fun h=>‹¬Le a b› ((le_iff ha hb).mpr h))).le
    exact (max_eq_left hb').symm

theorem recip_valid {a : Fraction} (hp : 0 < a.num) : Valid (recip a) :=
  Int.natAbs_pos.mpr hp.ne'
theorem recip_val {a : Fraction} (_ha : Valid a) (hp : 0 < a.num) :
    val (recip a) = 1/val a := by
  have habs : (a.num.natAbs:ℝ) = (a.num:ℝ) := by
    have he : (a.num.natAbs:ℤ) = a.num := Int.natAbs_of_nonneg hp.le
    have hr := congrArg (fun z : ℤ => (z:ℝ)) he
    simpa only [Int.cast_natCast] using hr
  simp only [val,recip,Int.cast_natCast,habs,one_div,inv_div]

end Fraction

structure Range where
  lo : Fraction
  hi : Fraction
  deriving DecidableEq, Repr

noncomputable def Holds (r : Range) (x : ℝ) : Prop :=
  r.lo.Valid ∧ r.hi.Valid ∧ r.lo.val ≤ x ∧ x ≤ r.hi.val

def point (q : ℚ) : Range := ⟨Fraction.ofRat q,Fraction.ofRat q⟩
def ofRange (r : PadeInterval.Range) : Range := ⟨Fraction.ofRat r.lo,Fraction.ofRat r.hi⟩
def add (a b : Range) : Range := ⟨a.lo.add b.lo,a.hi.add b.hi⟩
def neg (a : Range) : Range := ⟨a.hi.neg,a.lo.neg⟩
def sub (a b : Range) : Range := add a (neg b)
def mul (a b : Range) : Range :=
  ⟨Fraction.chooseMin (Fraction.chooseMin (a.lo.mul b.lo) (a.lo.mul b.hi))
      (Fraction.chooseMin (a.hi.mul b.lo) (a.hi.mul b.hi)),
   Fraction.chooseMax (Fraction.chooseMax (a.lo.mul b.lo) (a.lo.mul b.hi))
      (Fraction.chooseMax (a.hi.mul b.lo) (a.hi.mul b.hi))⟩
def recip (a : Range) : Range := ⟨a.hi.recip,a.lo.recip⟩

theorem point_sound (q : ℚ) : Holds (point q) (q:ℝ) := by
  exact ⟨Fraction.ofRat_valid q,Fraction.ofRat_valid q,
    (Fraction.ofRat_val q).le,(Fraction.ofRat_val q).ge⟩
theorem ofRange_sound {r : PadeInterval.Range} {x : ℝ} (h : PadeInterval.Holds r x) :
    Holds (ofRange r) x := by
  exact ⟨Fraction.ofRat_valid r.lo,Fraction.ofRat_valid r.hi,
    (Fraction.ofRat_val r.lo).le.trans h.1,h.2.trans (Fraction.ofRat_val r.hi).ge⟩

theorem add_sound {a b : Range} {x y : ℝ} (hx : Holds a x) (hy : Holds b y) :
    Holds (add a b) (x+y) := by
  refine ⟨Fraction.add_valid hx.1 hy.1,Fraction.add_valid hx.2.1 hy.2.1,?_,?_⟩
  · simpa only [add,Fraction.add_val hx.1 hy.1] using add_le_add hx.2.2.1 hy.2.2.1
  · simpa only [add,Fraction.add_val hx.2.1 hy.2.1] using add_le_add hx.2.2.2 hy.2.2.2

theorem neg_sound {a : Range} {x : ℝ} (hx : Holds a x) : Holds (neg a) (-x) := by
  refine ⟨hx.2.1,hx.1,?_,?_⟩
  · simpa only [neg,Fraction.neg_val] using neg_le_neg hx.2.2.2
  · simpa only [neg,Fraction.neg_val] using neg_le_neg hx.2.2.1

theorem sub_sound {a b : Range} {x y : ℝ} (hx : Holds a x) (hy : Holds b y) :
    Holds (sub a b) (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_sound hx (neg_sound hy)

private theorem scale_bounds {l u x : ℝ} (hx : l ≤ x ∧ x ≤ u) (y : ℝ) :
    min (l*y) (u*y) ≤ x*y ∧ x*y ≤ max (l*y) (u*y) := by
  by_cases hy : 0 ≤ y
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans (le_max_right _ _)⟩
  · have hy' : y ≤ 0 := (lt_of_not_ge hy).le
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hy'),
      (mul_le_mul_of_nonpos_right hx.1 hy').trans (le_max_left _ _)⟩

theorem mul_sound {a b : Range} {x y : ℝ} (hx : Holds a x) (hy : Holds b y) :
    Holds (mul a b) (x*y) := by
  have h00 := Fraction.mul_valid hx.1 hy.1
  have h01 := Fraction.mul_valid hx.1 hy.2.1
  have h10 := Fraction.mul_valid hx.2.1 hy.1
  have h11 := Fraction.mul_valid hx.2.1 hy.2.1
  have hxy := scale_bounds ⟨hx.2.2.1,hx.2.2.2⟩ y
  have hl := scale_bounds ⟨hy.2.2.1,hy.2.2.2⟩ a.lo.val
  have hu := scale_bounds ⟨hy.2.2.1,hy.2.2.2⟩ a.hi.val
  simp only [mul_comm y,mul_comm b.lo.val,mul_comm b.hi.val] at hl hu
  refine ⟨Fraction.min_valid (Fraction.min_valid h00 h01) (Fraction.min_valid h10 h11),
    Fraction.max_valid (Fraction.max_valid h00 h01) (Fraction.max_valid h10 h11),?_,?_⟩
  · simp only [mul]
    rw [Fraction.min_val (Fraction.min_valid h00 h01) (Fraction.min_valid h10 h11),
      Fraction.min_val h00 h01,Fraction.min_val h10 h11,
      Fraction.mul_val hx.1 hy.1,Fraction.mul_val hx.1 hy.2.1,
      Fraction.mul_val hx.2.1 hy.1,Fraction.mul_val hx.2.1 hy.2.1]
    apply le_trans _ hxy.1
    exact le_min ((min_le_left _ _).trans hl.1) ((min_le_right _ _).trans hu.1)
  · simp only [mul]
    rw [Fraction.max_val (Fraction.max_valid h00 h01) (Fraction.max_valid h10 h11),
      Fraction.max_val h00 h01,Fraction.max_val h10 h11,
      Fraction.mul_val hx.1 hy.1,Fraction.mul_val hx.1 hy.2.1,
      Fraction.mul_val hx.2.1 hy.1,Fraction.mul_val hx.2.1 hy.2.1]
    apply le_trans hxy.2
    exact max_le (hl.2.trans (le_max_left _ _)) (hu.2.trans (le_max_right _ _))



theorem recip_sound {a : Range} {x : ℝ} (hx : Holds a x) (hp : 0 < a.lo.num) :
    Holds (recip a) (1/x) := by
  have hlo : 0 < a.lo.val := (Fraction.pos_iff hx.1).mp hp
  have hxp : 0 < x := hlo.trans_le hx.2.2.1
  have hhi : 0 < a.hi.num := (Fraction.pos_iff hx.2.1).mpr (hxp.trans_le hx.2.2.2)
  refine ⟨Fraction.recip_valid hhi,Fraction.recip_valid hp,?_,?_⟩
  · simpa only [recip,Fraction.recip_val hx.2.1 hhi] using
      one_div_le_one_div_of_le hxp hx.2.2.2
  · simpa only [recip,Fraction.recip_val hx.1 hp] using
      one_div_le_one_div_of_le hlo hx.2.2.1

open PadeInterval (Expr)

def evaluate (theta : Range) (x : Fin 6 → Range) : Expr → Option Range
  | .lit q => some (point q)
  | .theta => some theta
  | .var i => some (x i)
  | .add a b => do return add (←evaluate theta x a) (←evaluate theta x b)
  | .sub a b => do return sub (←evaluate theta x a) (←evaluate theta x b)
  | .mul a b => do return mul (←evaluate theta x a) (←evaluate theta x b)
  | .inv a => do
      let v ←evaluate theta x a
      if 0 < v.lo.num then some (recip v) else none

theorem evaluate_sound {theta : Range} {x : Fin 6 → Range} {th : ℝ} {v : Fin 6 → ℝ}
    (ht : Holds theta th) (hv : ∀ i,Holds (x i) (v i)) (e : Expr) :
    ∀ r,evaluate theta x e = some r → Holds r (PadeInterval.realValue th v e) := by
  induction e with
  | lit q => intro r h; cases h; exact point_sound q
  | theta => intro r h; cases h; exact ht
  | var i => intro r h; cases h; exact hv i
  | add a b ha hb =>
    intro r h
    cases ea : evaluate theta x a with
    | none => simp [evaluate,ea] at h
    | some ra =>
      cases eb : evaluate theta x b with
      | none => simp [evaluate,ea,eb] at h
      | some rb =>
        simp only [evaluate,ea,eb] at h
        change some (add ra rb) = some r at h
        cases h
        exact add_sound (ha ra ea) (hb rb eb)
  | sub a b ha hb =>
    intro r h
    cases ea : evaluate theta x a with
    | none => simp [evaluate,ea] at h
    | some ra =>
      cases eb : evaluate theta x b with
      | none => simp [evaluate,ea,eb] at h
      | some rb =>
        simp only [evaluate,ea,eb] at h
        change some (sub ra rb) = some r at h
        cases h
        exact sub_sound (ha ra ea) (hb rb eb)
  | mul a b ha hb =>
    intro r h
    cases ea : evaluate theta x a with
    | none => simp [evaluate,ea] at h
    | some ra =>
      cases eb : evaluate theta x b with
      | none => simp [evaluate,ea,eb] at h
      | some rb =>
        simp only [evaluate,ea,eb] at h
        change some (mul ra rb) = some r at h
        cases h
        exact mul_sound (ha ra ea) (hb rb eb)
  | inv a ha =>
    intro r h
    cases ea : evaluate theta x a with
    | none => simp [evaluate,ea] at h
    | some ra =>
      by_cases hp : 0 < ra.lo.num
      · simp only [evaluate,ea] at h
        change (if 0 < ra.lo.num then some (recip ra) else none) = some r at h
        rw [ite_eq_left hp] at h
        cases h
        exact recip_sound (ha ra ea) hp
      · simp [evaluate,ea,hp] at h

/-- Exact upper check; the computation never normalizes a rational fraction. -/
def checkUpper (th : PadeInterval.Range) (x : Fin 6 → PadeInterval.Range)
    (e : Expr) (bound : ℚ) : Bool :=
  match evaluate (ofRange th) (fun i=>ofRange (x i)) e with
  | none => false
  | some r => decide (Fraction.Le r.hi (Fraction.ofRat bound))

theorem checkUpper_sound {th : PadeInterval.Range} {x : Fin 6 → PadeInterval.Range}
    {theta : ℝ} {v : Fin 6 → ℝ} {e : Expr} {bound : ℚ}
    (ht : PadeInterval.Holds th theta) (hv : ∀ i,PadeInterval.Holds (x i) (v i))
    (h : checkUpper th x e bound = true) :
    PadeInterval.realValue theta v e ≤ (bound:ℝ) := by
  cases he : evaluate (ofRange th) (fun i=>ofRange (x i)) e with
  | none => simp [checkUpper,he] at h
  | some r =>
    simp only [checkUpper,he,decide_eq_true_eq] at h
    have hr := evaluate_sound (ofRange_sound ht) (fun i=>ofRange_sound (hv i)) e r he
    have hb := (Fraction.le_iff hr.2.1 (Fraction.ofRat_valid bound)).mp h
    exact hr.2.2.2.trans (hb.trans (Fraction.ofRat_val bound).le)



/-! Fast forward coordinates reuse the original proof structure unchanged.
Only the finite arithmetic representation and the positivity test change. -/
def forwardRange (th : Range) (x : Fin 6 → Range) : Fin 10 → Range :=
  let u := sub (sub (point 1) (x 0)) (x 4)
  let peak := add (point 1) (mul (sub th (point 1)) u)
  let g := mul (x 2) peak
  let diff := mul (add (sub (point 1) (x 2)) (x 5)) peak
  let v := mul (mul diff (x 3)) (recip (sub (point 2) th))
  let s := add diff (mul th v)
  let next := sub (mul (sub (point 1) (x 1)) g) (x 4)
  ![x 4,u,g,next,v,s,add u v,add next s,x 0,mul (x 1) g]

theorem forwardRange_sound {th : Range} {theta : ℝ} {x : Fin 6 → Range} {z : Fin 6 → ℝ}
    (ht : Holds th theta) (hx : ∀ i,Holds (x i) (z i))
    (hp : 0 < (sub (point 2) th).lo.num) (k : Fin 10) :
    Holds (forwardRange th x k) (PadeForwardCorners.forward theta z k) := by
  have h1 : Holds (point 1) (1:ℝ) := by simpa using point_sound 1
  have h2 : Holds (point 2) (2:ℝ) := by simpa using point_sound 2
  have hu := sub_sound (sub_sound h1 (hx 0)) (hx 4)
  have hpeak := add_sound h1 (mul_sound (sub_sound ht h1) hu)
  have hg := mul_sound (hx 2) hpeak
  have hd := mul_sound (add_sound (sub_sound h1 (hx 2)) (hx 5)) hpeak
  have hv := mul_sound (mul_sound hd (hx 3)) (recip_sound (sub_sound h2 ht) hp)
  have hs := add_sound hd (mul_sound ht hv)
  have hn := sub_sound (mul_sound (sub_sound h1 (hx 1)) hg) (hx 4)
  have hM := add_sound hu hv
  have hL := add_sound hn hs
  have hbg := mul_sound (hx 1) hg
  fin_cases k
  · exact hx 4
  · exact hu
  · exact hg
  · exact hn
  · simpa [forwardRange,PadeForwardCorners.forward,div_eq_mul_inv] using hv
  · simpa [forwardRange,PadeForwardCorners.forward,div_eq_mul_inv] using hs
  · simpa [forwardRange,PadeForwardCorners.forward,div_eq_mul_inv] using hM
  · simpa [forwardRange,PadeForwardCorners.forward,div_eq_mul_inv] using hL
  · exact hx 0
  · exact hbg

def degreeRange (f : Fin 10 → Range) (place : Bool) : Range :=
  if place then mul (f 7) (point (1/3)) else mul (f 6) (point (1/2))
def modulusRange (th : Range) (f : Fin 10 → Range) (place : Bool) : Range :=
  if place then mul th (f 6) else f 7
def activeRange (f : Fin 10 → Range) (place : Bool) : Range := if place then f 9 else f 8

def guardsRange (th : Range) (x : Fin 6 → Range) (place : Bool) (nstar : ℚ) : Fin 6 → Range :=
  let f := forwardRange th x
  ![f 1,f 3,f 4,degreeRange f place,activeRange f place,
    sub (degreeRange f place) (mul (point (nstar+1)) (f 0))]

def marginsRange (th : Range) (x : Fin 6 → Range) (place : Bool) (D P Q : ℚ) : Fin 4 → Range :=
  let f := forwardRange th x
  let n := degreeRange f place
  let m := modulusRange th f place
  let h := activeRange f place
  let t := f 0
  let s := f 5
  ![sub (sub m h) (mul (point P) n),sub (sub m s) (mul (point Q) n),
    sub (sub (mul (point D) (sub n t)) h) (mul (point P) n),
    sub (sub (mul (point D) (sub n t)) s) (mul (point Q) n)]

private theorem basis_sound {th : Range} {theta : ℝ} {x : Fin 6 → Range} {z : Fin 6 → ℝ}
    (ht : Holds th theta) (hx : ∀ i,Holds (x i) (z i))
    (hp : 0 < (sub (point 2) th).lo.num) (place : Bool) :
    Holds (degreeRange (forwardRange th x) place) (PadeForwardCorners.degree theta place z) ∧
    Holds (modulusRange th (forwardRange th x) place) (PadeForwardCorners.modulus theta place z) ∧
    Holds (activeRange (forwardRange th x) place) (PadeForwardCorners.active theta place z) := by
  have hf := forwardRange_sound ht hx hp
  have hh : Holds (point (1/2)) (1/2:ℝ) := by simpa using point_sound (1/2)
  have ht3 : Holds (point (1/3)) (1/3:ℝ) := by simpa using point_sound (1/3)
  cases place
  · refine ⟨?_,hf 7,hf 8⟩
    simpa only [degreeRange,PadeForwardCorners.degree,Bool.false_eq_true,ite_false,div_eq_mul_inv,one_div,one_mul] using mul_sound (hf 6) hh
  · refine ⟨?_,mul_sound ht (hf 6),hf 9⟩
    simpa only [degreeRange,PadeForwardCorners.degree,ite_true,div_eq_mul_inv,one_div,one_mul] using mul_sound (hf 7) ht3

theorem guardsRange_sound {th : Range} {theta : ℝ} {x : Fin 6 → Range} {z : Fin 6 → ℝ}
    (ht : Holds th theta) (hx : ∀ i,Holds (x i) (z i))
    (hp : 0 < (sub (point 2) th).lo.num) (place : Bool) (nstar : ℚ) (k : Fin 6) :
    Holds (guardsRange th x place nstar k) (PadeForwardCorners.guards theta place nstar z k) := by
  have hf := forwardRange_sound ht hx hp
  obtain ⟨hn,hm,ha⟩ := basis_sound ht hx hp place
  have hc : Holds (point (nstar+1)) ((nstar:ℝ)+1) := by simpa using point_sound (nstar+1)
  fin_cases k
  · exact hf 1
  · exact hf 3
  · exact hf 4
  · exact hn
  · exact ha
  · exact sub_sound hn (mul_sound hc (hf 0))

theorem marginsRange_sound {th : Range} {theta : ℝ} {x : Fin 6 → Range} {z : Fin 6 → ℝ}
    (ht : Holds th theta) (hx : ∀ i,Holds (x i) (z i))
    (hp : 0 < (sub (point 2) th).lo.num) (place : Bool) (D P Q : ℚ) (k : Fin 4) :
    Holds (marginsRange th x place D P Q k) (PadeForwardCorners.margins theta place D P Q z k) := by
  have hf := forwardRange_sound ht hx hp
  obtain ⟨hn,hm,ha⟩ := basis_sound ht hx hp place
  have hPn := mul_sound (point_sound P) hn
  have hQn := mul_sound (point_sound Q) hn
  have hD := mul_sound (point_sound D) (sub_sound hn (hf 0))
  fin_cases k
  · exact sub_sound (sub_sound hm ha) hPn
  · exact sub_sound (sub_sound hm (hf 5)) hQn
  · exact sub_sound (sub_sound hD ha) hPn
  · exact sub_sound (sub_sound hD (hf 5)) hQn


def thetaRange : Range := ofRange PadeCornerEvaluation.thetaRange

theorem thetaRange_sound : Holds thetaRange (Real.log 3/Real.log 2) :=
  ofRange_sound PadeCornerEvaluation.thetaRange_sound

/-- Exact raw-fraction corner test. Integer numerator signs certify bounds. -/
def checkPoint (x : Fin 6 → ℚ) (place : Bool) (nstar D P Q : ℚ) : Bool :=
  let ranges := fun i=>point (x i)
  (List.finRange 6).all (fun k=>decide (0 ≤ (guardsRange thetaRange ranges place nstar k).lo.num)) &&
    (List.finRange 4).all (fun k=>decide (0 < (marginsRange thetaRange ranges place D P Q k).lo.num))

theorem checkPoint_sound {x : Fin 6 → ℚ} {place : Bool} {nstar D P Q : ℚ}
    (h : checkPoint x place nstar D P Q = true) :
    PadeForwardCorners.ValidWitness (Real.log 3/Real.log 2) place nstar D P Q (fun i=>(x i:ℝ)) := by
  simp only [checkPoint,Bool.and_eq_true] at h
  have hg : ∀ k : Fin 6,0 ≤ (guardsRange thetaRange (fun i=>point (x i)) place nstar k).lo.num := by
    intro k
    exact of_decide_eq_true (List.all_eq_true.mp h.1 k (by simp))
  have hm : ∀ k : Fin 4,0 < (marginsRange thetaRange (fun i=>point (x i)) place D P Q k).lo.num := by
    intro k
    exact of_decide_eq_true (List.all_eq_true.mp h.2 k (by simp))
  have hp : 0 < (sub (point 2) thetaRange).lo.num := by decide +kernel
  constructor
  · intro k
    have hr := guardsRange_sound thetaRange_sound (fun i=>point_sound (x i)) hp place nstar k
    exact ((Fraction.nonneg_iff hr.1).mp (hg k)).trans hr.2.2.1
  · intro k
    have hr := marginsRange_sound thetaRange_sound (fun i=>point_sound (x i)) hp place D P Q k
    exact ((Fraction.pos_iff hr.1).mp (hm k)).trans_le hr.2.2.1

/-- Public box checker has exactly the original rational input contract. -/
def checkBoxWitness (lo hi : Fin 6 → ℚ) (place : Bool) (nstar D P Q : ℚ) : Bool :=
  (PadeForwardRanges.bitVectors 6).all (fun bits=>
    checkPoint (PadeCornerEvaluation.vertexRat lo hi bits) place nstar D P Q)

theorem checkBoxWitness_sound {lo hi : Fin 6 → ℚ} {x : Fin 6 → ℝ}
    {place : Bool} {nstar D P Q : ℚ}
    (hx : PadeForwardCorners.InBox (fun i=>(lo i:ℝ)) (fun i=>(hi i:ℝ)) x)
    (h : checkBoxWitness lo hi place nstar D P Q = true) :
    PadeForwardCorners.ValidWitness (Real.log 3/Real.log 2) place nstar D P Q x := by
  have hh : ∀ bits : Fin 6 → Bool,
      checkPoint (PadeCornerEvaluation.vertexRat lo hi bits) place nstar D P Q = true := by
    intro bits
    exact List.all_eq_true.mp h bits (PadeForwardRanges.mem_bitVectors 6 bits)
  apply PadeForwardCorners.witness_of_vertices _ place nstar D P Q hx
  intro bits
  have hb := checkPoint_sound (hh bits)
  convert hb using 1
  funext i
  cases hb : bits i <;> simp [PadeCornerEvaluation.vertexRat,PadeForwardCorners.vertex,hb]

#print axioms evaluate_sound
#print axioms checkUpper_sound
#print axioms checkPoint_sound
#print axioms checkBoxWitness_sound
end CollatzConjecture.FractionFreeInterval
