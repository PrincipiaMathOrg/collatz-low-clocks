import Collatz.Community.Ledger.PadeCofactorForms
import Collatz.Community.Ledger.PadeMasterWitness
import Collatz.Community.Ledger.PadeNumericRates

/-!
# Exact prime-free ALL-lambda certificate: sound evaluator and all498 memo leaves

Original forward geometry, cofactor and closed-box coverage by their existing
Principia authors are imported from PadeCofactorForms; numeric enclosures and
rate certificates are imported unchanged from PadeNumericRates. Source277 and
its certificate producer retain credit for the rows/boxes. This module supplies
the exact rational interval soundness and proof-backed finite memo checks.
Only Lean kernel reduction is used for finite checks; no external evaluator,
prime-saving estimate, actual Growth hypothesis, or oracle is assumed.
-/
set_option Elab.async true

/-! Component: PadeInterval (own proof; upstream credit retained above). -/

/-! Sound exact-rational interval arithmetic for the original ALL-kind
forward certificate. Existing Mathlib order theory is used throughout.
Every divisor is checked strictly positive; no native evaluation is trusted.
-/
namespace CollatzConjecture.PadeInterval
set_option maxHeartbeats 2000000
structure Range where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def Holds (r : Range) (x : ℝ) : Prop := (r.lo:ℝ) ≤ x ∧ x ≤ (r.hi:ℝ)
def point (q : ℚ) : Range := ⟨q,q⟩
def add (a b : Range) : Range := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Range) : Range := ⟨-a.hi,-a.lo⟩
def sub (a b : Range) : Range := add a (neg b)
def mul (a b : Range) : Range :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def recip (a : Range) : Range := ⟨1/a.hi,1/a.lo⟩

theorem point_sound (q : ℚ) : Holds (point q) (q:ℝ) := ⟨le_rfl,le_rfl⟩
theorem add_sound {a b : Range} {x y : ℝ} (hx : Holds a x) (hy : Holds b y) :
    Holds (add a b) (x+y) := by
  simpa only [Holds,add,Rat.cast_add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
theorem neg_sound {a : Range} {x : ℝ} (hx : Holds a x) : Holds (neg a) (-x) := by
  simpa only [Holds,neg,Rat.cast_neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)
theorem sub_sound {a b : Range} {x y : ℝ} (hx : Holds a x) (hy : Holds b y) :
    Holds (sub a b) (x-y) := by
  simpa only [sub_eq_add_neg,sub] using add_sound hx (neg_sound hy)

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
  have hxy := scale_bounds hx y
  have hl := scale_bounds hy (a.lo:ℝ)
  have hu := scale_bounds hy (a.hi:ℝ)
  simp only [mul_comm y, mul_comm (b.lo:ℝ),mul_comm (b.hi:ℝ)] at hl hu
  unfold Holds mul
  push_cast
  constructor
  · apply le_trans _ hxy.1
    exact le_min ((min_le_left _ _).trans hl.1) ((min_le_right _ _).trans hu.1)
  · apply le_trans hxy.2
    exact max_le (hl.2.trans (le_max_left _ _)) (hu.2.trans (le_max_right _ _))

theorem recip_sound {a : Range} {x : ℝ} (hx : Holds a x) (hp : 0 < a.lo) :
    Holds (recip a) (1/x) := by
  have hlo : (0:ℝ) < a.lo := by exact_mod_cast hp
  have hxp : 0 < x := hlo.trans_le hx.1
  unfold Holds recip
  push_cast
  exact ⟨one_div_le_one_div_of_le hxp hx.2,one_div_le_one_div_of_le hlo hx.1⟩

inductive Expr where
  | lit : ℚ → Expr
  | theta : Expr
  | var : Fin 6 → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | inv : Expr → Expr
  deriving Repr

noncomputable def realValue (theta : ℝ) (x : Fin 6 → ℝ) : Expr → ℝ
  | .lit q => q
  | .theta => theta
  | .var i => x i
  | .add a b => realValue theta x a+realValue theta x b
  | .sub a b => realValue theta x a-realValue theta x b
  | .mul a b => realValue theta x a*realValue theta x b
  | .inv a => 1/realValue theta x a

def evaluate (theta : Range) (x : Fin 6 → Range) : Expr → Option Range
  | .lit q => some (point q)
  | .theta => some theta
  | .var i => some (x i)
  | .add a b => do return add (←evaluate theta x a) (←evaluate theta x b)
  | .sub a b => do return sub (←evaluate theta x a) (←evaluate theta x b)
  | .mul a b => do return mul (←evaluate theta x a) (←evaluate theta x b)
  | .inv a => do
      let v ←evaluate theta x a
      if 0 < v.lo then some (recip v) else none

theorem evaluate_sound {theta : Range} {x : Fin 6 → Range} {th : ℝ} {v : Fin 6 → ℝ}
    (ht : Holds theta th) (hv : ∀ i, Holds (x i) (v i)) (e : Expr) :
    ∀ r, evaluate theta x e = some r → Holds r (realValue th v e) := by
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
      by_cases hp : 0 < ra.lo
      · simp only [evaluate,ea] at h
        change (if 0 < ra.lo then some (recip ra) else none) = some r at h
        rw [ite_eq_left hp] at h
        cases h
        exact recip_sound (ha ra ea) hp
      · simp [evaluate,ea,hp] at h

#print axioms evaluate_sound
end CollatzConjecture.PadeInterval


/-! Component: PadeCornerEvaluation (own proof; upstream credit retained above). -/

/-! Sound exact-rational leaf evaluation for the ORIGINAL ALL-kind lambda
coordinates. The existing corner-propagation and numeric bounds are imported
unchanged. Finite-descent nu coordinates are a separate domain and not used.
-/
namespace CollatzConjecture.PadeCornerEvaluation
open PadeInterval
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => Expr.sub
local infixl:70 " *ₑ " => Expr.mul

def forwardExpr : Fin 10 → Expr :=
  let a := Expr.var 0
  let b := Expr.var 1
  let rho := Expr.var 2
  let lam := Expr.var 3
  let t := Expr.var 4
  let eta := Expr.var 5
  let u := Expr.lit 1 -ₑ a -ₑ t
  let peak := Expr.lit 1 +ₑ (Expr.theta -ₑ Expr.lit 1) *ₑ u
  let g := rho *ₑ peak
  let diff := (Expr.lit 1 -ₑ rho +ₑ eta) *ₑ peak
  let v := diff *ₑ lam *ₑ Expr.inv (Expr.lit 2 -ₑ Expr.theta)
  let s := diff +ₑ Expr.theta *ₑ v
  let next := (Expr.lit 1 -ₑ b) *ₑ g -ₑ t
  ![t,u,g,next,v,s,u+ₑ v,next+ₑ s,a,b*ₑ g]

def degreeExpr (place : Bool) : Expr :=
  if place then forwardExpr 7 *ₑ Expr.inv (.lit 3)
  else forwardExpr 6 *ₑ Expr.inv (.lit 2)
def modulusExpr (place : Bool) : Expr :=
  if place then Expr.theta *ₑ forwardExpr 6 else forwardExpr 7
def activeExpr (place : Bool) : Expr := if place then forwardExpr 9 else forwardExpr 8

def guardsExpr (place : Bool) (nstar : ℚ) : Fin 6 → Expr :=
  ![forwardExpr 1,forwardExpr 3,forwardExpr 4,degreeExpr place,activeExpr place,
    degreeExpr place -ₑ Expr.lit (nstar+1) *ₑ forwardExpr 0]
def marginsExpr (place : Bool) (D P Q : ℚ) : Fin 4 → Expr :=
  let n := degreeExpr place
  let m := modulusExpr place
  let h := activeExpr place
  let t := forwardExpr 0
  let s := forwardExpr 5
  ![m-ₑ h-ₑ Expr.lit P*ₑ n,m-ₑ s-ₑ Expr.lit Q*ₑ n,
    Expr.lit D*ₑ (n-ₑ t)-ₑ h-ₑ Expr.lit P*ₑ n,
    Expr.lit D*ₑ (n-ₑ t)-ₑ s-ₑ Expr.lit Q*ₑ n]

theorem forward_correct (theta : ℝ) (x : Fin 6 → ℝ) (k : Fin 10) :
    realValue theta x (forwardExpr k) = PadeForwardCorners.forward theta x k := by
  fin_cases k <;> simp [forwardExpr,realValue,PadeForwardCorners.forward,div_eq_mul_inv]

theorem degree_correct (theta : ℝ) (x : Fin 6 → ℝ) (place : Bool) :
    realValue theta x (degreeExpr place) = PadeForwardCorners.degree theta place x := by
  cases place <;> simp [degreeExpr,realValue,forward_correct,PadeForwardCorners.degree,div_eq_mul_inv]

theorem modulus_correct (theta : ℝ) (x : Fin 6 → ℝ) (place : Bool) :
    realValue theta x (modulusExpr place) = PadeForwardCorners.modulus theta place x := by
  cases place <;> simp [modulusExpr,realValue,forward_correct,PadeForwardCorners.modulus]

theorem active_correct (theta : ℝ) (x : Fin 6 → ℝ) (place : Bool) :
    realValue theta x (activeExpr place) = PadeForwardCorners.active theta place x := by
  cases place <;> simp [activeExpr,forward_correct,PadeForwardCorners.active]

theorem guards_correct (theta : ℝ) (x : Fin 6 → ℝ) (place : Bool) (nstar : ℚ) (k : Fin 6) :
    realValue theta x (guardsExpr place nstar k) =
      PadeForwardCorners.guards theta place nstar x k := by
  fin_cases k <;> simp [guardsExpr,realValue,forward_correct,degree_correct,active_correct,
    PadeForwardCorners.guards]

theorem margins_correct (theta : ℝ) (x : Fin 6 → ℝ) (place : Bool) (D P Q : ℚ) (k : Fin 4) :
    realValue theta x (marginsExpr place D P Q k) =
      PadeForwardCorners.margins theta place D P Q x k := by
  fin_cases k <;> simp [marginsExpr,realValue,forward_correct,degree_correct,modulus_correct,
    active_correct,PadeForwardCorners.margins]

def checkNonneg (th : Range) (x : Fin 6 → Range) (e : Expr) : Bool :=
  match evaluate th x e with | none => false | some r => decide (0 ≤ r.lo)
def checkPositive (th : Range) (x : Fin 6 → Range) (e : Expr) : Bool :=
  match evaluate th x e with | none => false | some r => decide (0 < r.lo)
def checkUpper (th : Range) (x : Fin 6 → Range) (e : Expr) (b : ℚ) : Bool :=
  match evaluate th x e with | none => false | some r => decide (r.hi ≤ b)

theorem nonneg_sound {th : Range} {x : Fin 6 → Range} {theta : ℝ} {v : Fin 6 → ℝ}
    (ht : Holds th theta) (hv : ∀ i,Holds (x i) (v i)) {e : Expr}
    (h : checkNonneg th x e = true) : 0 ≤ realValue theta v e := by
  cases he : evaluate th x e with
  | none => simp [checkNonneg,he] at h
  | some r =>
    have hr : 0 ≤ r.lo := by simpa only [checkNonneg,he,decide_eq_true_eq] using h
    have hrR : (0:ℝ) ≤ r.lo := by exact_mod_cast hr
    exact hrR.trans (evaluate_sound ht hv e r he).1

theorem positive_sound {th : Range} {x : Fin 6 → Range} {theta : ℝ} {v : Fin 6 → ℝ}
    (ht : Holds th theta) (hv : ∀ i,Holds (x i) (v i)) {e : Expr}
    (h : checkPositive th x e = true) : 0 < realValue theta v e := by
  cases he : evaluate th x e with
  | none => simp [checkPositive,he] at h
  | some r =>
    have hr : 0 < r.lo := by simpa only [checkPositive,he,decide_eq_true_eq] using h
    have hrR : (0:ℝ) < r.lo := by exact_mod_cast hr
    exact hrR.trans_le (evaluate_sound ht hv e r he).1

theorem upper_sound {th : Range} {x : Fin 6 → Range} {theta : ℝ} {v : Fin 6 → ℝ}
    (ht : Holds th theta) (hv : ∀ i,Holds (x i) (v i)) {e : Expr} {b : ℚ}
    (h : checkUpper th x e b = true) : realValue theta v e ≤ (b:ℝ) := by
  cases he : evaluate th x e with
  | none => simp [checkUpper,he] at h
  | some r =>
    have hr : r.hi ≤ b := by simpa only [checkUpper,he,decide_eq_true_eq] using h
    have hrR : (r.hi:ℝ) ≤ b := by exact_mod_cast hr
    exact (evaluate_sound ht hv e r he).2.trans hrR

def checkPoint (th : Range) (x : Fin 6 → ℚ) (place : Bool) (nstar D P Q : ℚ) : Bool :=
  decide (∀ k : Fin 6,checkNonneg th (fun i=>point (x i)) (guardsExpr place nstar k) = true) &&
    decide (∀ k : Fin 4,checkPositive th (fun i=>point (x i)) (marginsExpr place D P Q k) = true)

theorem point_witness_sound {th : Range} {theta : ℝ} (ht : Holds th theta)
    {x : Fin 6 → ℚ} {place : Bool} {nstar D P Q : ℚ}
    (h : checkPoint th x place nstar D P Q = true) :
    PadeForwardCorners.ValidWitness theta place nstar D P Q (fun i=>(x i:ℝ)) := by
  simp only [checkPoint,Bool.and_eq_true,decide_eq_true_eq] at h
  constructor
  · intro k
    simpa only [guards_correct] using nonneg_sound ht (fun i=>point_sound (x i)) (h.1 k)
  · intro k
    simpa only [margins_correct] using positive_sound ht (fun i=>point_sound (x i)) (h.2 k)

def vertexRat (lo hi : Fin 6 → ℚ) (bits : Fin 6 → Bool) : Fin 6 → ℚ :=
  fun i=>if bits i then hi i else lo i

def checkBoxWitness (th : Range) (lo hi : Fin 6 → ℚ) (place : Bool) (nstar D P Q : ℚ) : Bool :=
  decide (∀ bits : Fin 6 → Bool,checkPoint th (vertexRat lo hi bits) place nstar D P Q = true)

theorem box_witness_sound {th : Range} {theta : ℝ} (ht : Holds th theta)
    {lo hi : Fin 6 → ℚ} {x : Fin 6 → ℝ} {place : Bool} {nstar D P Q : ℚ}
    (hx : PadeForwardCorners.InBox (fun i=>(lo i:ℝ)) (fun i=>(hi i:ℝ)) x)
    (h : checkBoxWitness th lo hi place nstar D P Q = true) :
    PadeForwardCorners.ValidWitness theta place nstar D P Q x := by
  have hh : ∀ bits : Fin 6 → Bool,checkPoint th (vertexRat lo hi bits) place nstar D P Q = true :=
    of_decide_eq_true h
  apply PadeForwardCorners.witness_of_vertices theta place nstar D P Q hx
  intro bits
  have hb := point_witness_sound ht (hh bits)
  convert hb using 1
  funext i
  cases hb : bits i <;> simp [vertexRat,PadeForwardCorners.vertex,hb]

def thetaRange : Range := ⟨PadeDyadicLog.thetaLo,PadeDyadicLog.thetaHi⟩
theorem thetaRange_sound : Holds thetaRange (Real.log 3/Real.log 2) := PadeDyadicLog.theta_bounds

theorem retained_sound {lo hi : Fin 6 → ℚ} {x : Fin 6 → ℝ} {bound : ℚ}
    (hx : PadeForwardCorners.InBox (fun i=>(lo i:ℝ)) (fun i=>(hi i:ℝ)) x)
    (h : checkUpper thetaRange (fun i=>⟨lo i,hi i⟩) (forwardExpr 2) bound = true) :
    PadeForwardCorners.forward (Real.log 3/Real.log 2) x 2 ≤ (bound:ℝ) := by
  have hv : ∀ i,Holds (⟨lo i,hi i⟩:Range) (x i) := hx
  have hh := upper_sound (th:=thetaRange) (x:=fun i=>⟨lo i,hi i⟩)
    (theta:=Real.log 3/Real.log 2) (v:=x) (e:=forwardExpr 2) (b:=bound)
    thetaRange_sound hv h
  rw [forward_correct] at hh
  exact hh

#print axioms box_witness_sound
#print axioms retained_sound
end CollatzConjecture.PadeCornerEvaluation


/-! Component: PadeForwardRanges (own proof; upstream credit retained above). -/
namespace CollatzConjecture.PadeForwardRanges
open PadeInterval PadeCornerEvaluation
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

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
    (hp : 0 < (sub (point 2) th).lo) (k : Fin 10) :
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
    (hp : 0 < (sub (point 2) th).lo) (place : Bool) :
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
    (hp : 0 < (sub (point 2) th).lo) (place : Bool) (nstar : ℚ) (k : Fin 6) :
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
    (hp : 0 < (sub (point 2) th).lo) (place : Bool) (D P Q : ℚ) (k : Fin 4) :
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

def checkPoint (x : Fin 6 → ℚ) (place : Bool) (nstar D P Q : ℚ) : Bool :=
  let ranges := fun i=>point (x i)
  (List.finRange 6).all (fun k=>decide (0 ≤ (guardsRange thetaRange ranges place nstar k).lo)) &&
    (List.finRange 4).all (fun k=>decide (0 < (marginsRange thetaRange ranges place D P Q k).lo))

theorem checkPoint_sound {x : Fin 6 → ℚ} {place : Bool} {nstar D P Q : ℚ}
    (h : checkPoint x place nstar D P Q = true) :
    PadeForwardCorners.ValidWitness (Real.log 3/Real.log 2) place nstar D P Q (fun i=>(x i:ℝ)) := by
  simp only [checkPoint,Bool.and_eq_true] at h
  have hg : ∀ k : Fin 6,0 ≤ (guardsRange thetaRange (fun i=>point (x i)) place nstar k).lo := by
    intro k
    exact of_decide_eq_true (List.all_eq_true.mp h.1 k (by simp))
  have hm : ∀ k : Fin 4,0 < (marginsRange thetaRange (fun i=>point (x i)) place D P Q k).lo := by
    intro k
    exact of_decide_eq_true (List.all_eq_true.mp h.2 k (by simp))
  have hp : 0 < (sub (point 2) thetaRange).lo := by decide +kernel
  constructor
  · intro k
    have hrR : (0:ℝ) ≤ (guardsRange thetaRange (fun i=>point (x i)) place nstar k).lo := by exact_mod_cast hg k
    exact hrR.trans (guardsRange_sound thetaRange_sound (fun i=>point_sound (x i)) hp place nstar k).1
  · intro k
    have hrR : (0:ℝ) < (marginsRange thetaRange (fun i=>point (x i)) place D P Q k).lo := by exact_mod_cast hm k
    exact hrR.trans_le (marginsRange_sound thetaRange_sound (fun i=>point_sound (x i)) hp place D P Q k).1

def bitVectors : (n : ℕ) → List (Fin n → Bool)
  | 0 => [fun i=>Fin.elim0 i]
  | n+1 => (bitVectors n).flatMap (fun b=>[Fin.cons false b,Fin.cons true b])

theorem mem_bitVectors (n : ℕ) (b : Fin n → Bool) : b ∈ bitVectors n := by
  induction n with
  | zero =>
      have hb : b = (fun i : Fin 0=>Fin.elim0 i) := by funext i; exact Fin.elim0 i
      simp only [bitVectors,List.mem_singleton,hb]
  | succ n ih =>
      have hm := ih (Fin.tail b)
      have he : Fin.cons (b 0) (Fin.tail b) = b := by ext i; exact Fin.cases rfl (fun j=>rfl) i
      rw [←he]
      apply List.mem_flatMap.mpr
      refine ⟨Fin.tail b,hm,?_⟩
      cases h0 : b 0 <;> simp only [h0,List.mem_cons,List.mem_singleton] <;> tauto

def checkBoxWitness (lo hi : Fin 6 → ℚ) (place : Bool) (nstar D P Q : ℚ) : Bool :=
  (bitVectors 6).all (fun bits=>checkPoint (vertexRat lo hi bits) place nstar D P Q)

theorem checkBoxWitness_sound {lo hi : Fin 6 → ℚ} {x : Fin 6 → ℝ}
    {place : Bool} {nstar D P Q : ℚ}
    (hx : PadeForwardCorners.InBox (fun i=>(lo i:ℝ)) (fun i=>(hi i:ℝ)) x)
    (h : checkBoxWitness lo hi place nstar D P Q = true) :
    PadeForwardCorners.ValidWitness (Real.log 3/Real.log 2) place nstar D P Q x := by
  have hh : ∀ bits : Fin 6 → Bool,checkPoint (vertexRat lo hi bits) place nstar D P Q = true := by
    intro bits
    exact List.all_eq_true.mp h bits (mem_bitVectors 6 bits)
  apply PadeForwardCorners.witness_of_vertices _ place nstar D P Q hx
  intro bits
  have hb := checkPoint_sound (hh bits)
  convert hb using 1
  funext i
  cases hb : bits i <;> simp [vertexRat,PadeForwardCorners.vertex,hb]

#print axioms checkBoxWitness_sound
end CollatzConjecture.PadeForwardRanges


/-! Component: PrimeFreeLeafDefs (own proof; upstream credit retained above). -/
namespace CollatzConjecture.PrimeFreeLeafData
open PadeInterval PadeCornerEvaluation
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def partition : Array ℕ := #[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,48,52,58,66,76,88,100]
def rootBox (root : ℕ) : Fin 6 → Range :=
  let i := root/29
  let j := root%29
  ![⟨(partition[i]!:ℚ)/100,(partition[i+1]!:ℚ)/100⟩,
    ⟨(partition[j]!:ℚ)/100,(partition[j+1]!:ℚ)/100⟩,
    ⟨7/10,1⟩,⟨0,1⟩,⟨0,1/20000⟩,⟨0,1/(2:ℚ)^40⟩]

def cut (box : Fin 6 → Range) (step : ℕ) : Fin 6 → Range :=
  fun i=> if i.val = step/2 then
    let old := box i
    let mid := (old.lo+old.hi)/2
    if step%2=0 then ⟨old.lo,mid⟩ else ⟨mid,old.hi⟩
  else box i

def atPath (root : ℕ) (steps : List ℕ) : Fin 6 → Range := steps.foldl cut (rootBox root)

structure Row where
  d : ℕ
  p : ℕ
  q : ℕ
def table : Bool → List Row
  | false => [⟨3153399348461,3036241710667,3017255403296⟩]
  | true => [⟨3332013144740,3206189725420,2884673668484⟩,⟨3192598368809,3020547499006,2920174498749⟩,⟨3332013144740,3041102841561,3109598629566⟩,⟨3053183592878,2999386671315,2727724508274⟩,⟨2913768816948,2807375860378,2759229992380⟩,⟨3053183592878,2826275657367,2953941013557⟩]

def rowAt (place : Bool) (i : ℕ) : Row := (table place).getD i ⟨0,0,0⟩

def witnessCheck (root : ℕ) (path : List ℕ) (place : Bool) (index : ℕ) : Bool :=
  let b := atPath root path
  let row := rowAt place index
  PadeForwardRanges.checkBoxWitness (fun i=>(b i).lo) (fun i=>(b i).hi) place 250
    ((row.d:ℚ)/(2:ℚ)^40) ((row.p:ℚ)/(2:ℚ)^40) ((row.q:ℚ)/(2:ℚ)^40)

def retainedCheck (root : ℕ) (path : List ℕ) (bound : ℕ) : Bool :=
  checkUpper thetaRange (atPath root path) (forwardExpr 2) ((bound:ℚ)/(2:ℚ)^40)

structure WitnessRef where
  root : ℕ
  path : List ℕ
  place : Bool
  index : ℕ

def checkRef (r : WitnessRef) : Bool := witnessCheck r.root r.path r.place r.index

end CollatzConjecture.PrimeFreeLeafData
