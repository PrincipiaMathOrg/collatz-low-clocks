import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Choose

/- QuarticBinaryPolynomial -/
namespace CollatzConjecture.QuarticBinaryPolynomial

def bits (n : Nat) : List Bool := (List.range (n.log2+1)).map (fun i => n.testBit i)

def plus : List Bool → List Bool → List Bool
  | [],p => p
  | p,[] => p
  | a::p,b::q => (a ^^ b)::plus p q

def times : List Bool → List Bool → List Bool
  | [], _ => []
  | a::p, q => plus (if a then q else []) (false::times p q)

def zeros : List Bool → Bool
  | [] => true
  | a::p => !a && zeros p

def same (p q : List Bool) := zeros (plus p q)

variable {R : Type*} [CommRing R] [CharP R 2]

def val (x : R) : List Bool → R
  | [] => 0
  | a::p => (if a then 1 else 0) + x * val x p

theorem double0 (x : R) : x+x=0 := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rw [← two_mul, h₂, zero_mul]

theorem vplus (x : R) (p q : List Bool) : val x (plus p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q =>
      cases a <;> cases b <;> simp [plus,val,ih,mul_add]
      all_goals try ac_rfl
      rw [show (1:R)+x*val x p+(1+x*val x q) = (1+1)+(x*val x p+x*val x q) by ring,
        double0,zero_add]

theorem vtimes (x : R) (p q : List Bool) : val x (times p q) = val x p * val x q := by
  induction p with
  | nil => simp [times,val]
  | cons a p ih => cases a <;> simp [times,vplus,val,ih] <;> ring

omit [CharP R 2] in
theorem vzero (x : R) (p : List Bool) (h : zeros p=true) : val x p=0 := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp_all [val,zeros]

theorem vsame (x : R) {p q : List Bool} (h : same p q = true) : val x p = val x q := by
  have he : val x p + val x q = 0 := (vplus x p q).symm.trans (vzero x _ h)
  calc val x p = val x p + (val x q + val x q) := by rw [double0,add_zero]
       _ = val x q := by rw [← add_assoc,he,zero_add]


omit [CharP R 2] in
theorem val_bound [Nontrivial R] (a : List Bool) :
    (val (Polynomial.X : Polynomial R) a).natDegree ≤ a.length-1 := by
  induction a with
  | nil => simp [val]
  | cons b p ih =>
    cases p with
    | nil => cases b <;> simp [val]
    | cons c p =>
      let z := val (Polynomial.X : Polynomial R) (c::p)
      have hz : z.natDegree ≤ p.length := by simpa [z] using ih
      have hm : ((Polynomial.X : Polynomial R)*z).natDegree ≤ p.length+1 := by
        apply (Polynomial.natDegree_mul_le ..).trans
        rw [Polynomial.natDegree_X]
        omega
      cases b
      · simpa [z, val] using hm
      · change (1 + (Polynomial.X : Polynomial R)*z).natDegree ≤ (true::c::p).length-1
        exact (Polynomial.natDegree_add_le ..).trans (max_le (by simp) (by simpa using hm))

def maskPoly (x : R) (n : Nat) : R := val x (bits n)

omit [CharP R 2] in
theorem code_degree [Nontrivial R] (n : Nat) :
    (maskPoly (Polynomial.X : Polynomial R) n).natDegree ≤ n.log2 := by
  simpa [maskPoly,bits] using (val_bound (R:=R) (bits n))

end CollatzConjecture.QuarticBinaryPolynomial

/- QuarticReciprocalData -/
namespace CollatzConjecture.QuarticReciprocalData
open QuarticBinaryPolynomial

structure Slopes where
  l : Nat
  m : Nat
  p : Nat
  q : Nat

structure Adjustment where
  c : Nat
  t : Nat
  u : Nat

structure Edge where
  dest : Fin 7
  mat : Slopes
  adj : Fin 3 → Adjustment

def directions : Fin 7 → Fin 3 → Nat × Nat := ![![(1, 1), (1, 0), (0, 1)], ![(1, 12), (1, 6), (1, 5)], ![(0, 1), (1, 14), (1, 9)], ![(0, 1), (1, 4), (1, 10)], ![(0, 1), (1, 8), (1, 12)], ![(1, 12), (1, 4), (1, 10)], ![(0, 1), (1, 2), (1, 15)]]

def entries : Fin 7 → Bool → Edge := ![(fun b => if b then ⟨1, ⟨99, 19, 31, 95⟩, ![⟨7, 0, 2⟩, ⟨5, 0, 1⟩, ⟨1, 0, 0⟩]⟩ else ⟨0, ⟨1, 0, 0, 1⟩, ![⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩]⟩), (fun b => if b then ⟨3, ⟨112, 43, 64, 127⟩, ![⟨7, 8, 24⟩, ⟨10, 2, 4⟩, ⟨15, 2, 1⟩]⟩ else ⟨2, ⟨0, 1, 1, 0⟩, ![⟨1, 5, 0⟩, ⟨11, 1, 5⟩, ⟨2, 1, 1⟩]⟩), (fun b => if b then ⟨1, ⟨15, 112, 79, 64⟩, ![⟨7, 0, 2⟩, ⟨5, 28, 17⟩, ⟨1, 28, 16⟩]⟩ else ⟨4, ⟨1, 0, 1, 1⟩, ![⟨1, 0, 0⟩, ⟨1, 0, 7⟩, ⟨1, 0, 4⟩]⟩), (fun b => if b then ⟨5, ⟨91, 112, 63, 64⟩, ![⟨7, 0, 2⟩, ⟨15, 6, 7⟩, ⟨14, 29, 23⟩]⟩ else ⟨2, ⟨1, 0, 1, 1⟩, ![⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 4⟩]⟩), (fun b => if b then ⟨1, ⟨100, 112, 27, 64⟩, ![⟨7, 0, 2⟩, ⟨5, 27, 21⟩, ⟨1, 27, 20⟩]⟩ else ⟨6, ⟨1, 0, 0, 1⟩, ![⟨1, 0, 0⟩, ⟨1, 0, 6⟩, ⟨1, 0, 5⟩]⟩), (fun b => if b then ⟨4, ⟨48, 127, 64, 27⟩, ![⟨3, 24, 7⟩, ⟨2, 6, 0⟩, ⟨6, 30, 4⟩]⟩ else ⟨6, ⟨0, 1, 1, 0⟩, ![⟨1, 5, 0⟩, ⟨15, 1, 1⟩, ⟨8, 4, 7⟩]⟩), (fun b => if b then ⟨5, ⟨48, 112, 107, 64⟩, ![⟨7, 0, 2⟩, ⟨15, 1, 3⟩, ⟨14, 26, 19⟩]⟩ else ⟨3, ⟨1, 0, 0, 1⟩, ![⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 5⟩]⟩)]



def modulus : Fin 3 → Nat := ![16,31,19]

def square (n : Nat) := times (bits n) (bits n)

def numerator (l m a b : Nat) := plus (times (bits l) (square a)) (times (bits m) (square b))

def side (c x f t d : Nat) :=
  times (plus (times (bits c) (bits x)) (times (bits f) (bits t))) (bits d)

def edgeCheck (s : Fin 7) (b : Bool) (i : Fin 3) : Bool :=
  let g := entries s b
  let h := g.mat
  let t := g.adj i
  let old := directions s i
  let new := directions g.dest i
  let f := modulus i
  let d := if b then f else 1
  same (numerator h.l h.m old.1 old.2) (side t.c new.1 f t.t d) &&
    same (numerator h.p h.q old.1 old.2) (side t.c new.2 f t.u d)

def detCheck (s : Fin 7) (b : Bool) : Bool :=
  let h := (entries s b).mat
  same (plus (times (bits h.l) (bits h.q)) (times (bits h.m) (bits h.p)))
    (if b then times (times (bits (modulus 0)) (bits (modulus 1))) (bits (modulus 2))
     else bits 1)

def degCheck (s : Fin 7) (b : Bool) : Prop :=
  let h := (entries s b).mat
  let k := if b then 6 else 0
  h.l.log2 ≤ k ∧ h.m.log2 ≤ k ∧ h.p.log2 ≤ k ∧ h.q.log2 ≤ k

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem checked (s : Fin 7) (b : Bool) (i : Fin 3) : edgeCheck s b i = true := by
  fin_cases s <;> cases b <;> fin_cases i <;> decide +kernel

theorem det_checked (s : Fin 7) (b : Bool) : detCheck s b = true := by
  fin_cases s <;> cases b <;> decide +kernel

theorem deg_checked (s : Fin 7) (b : Bool) : degCheck s b := by
  fin_cases s <;> cases b <;> unfold degCheck <;> decide +kernel

variable {R : Type*} [CommRing R] [CharP R 2]

omit [CharP R 2] in
private theorem val_bits (x : R) (n : Nat) : val x (bits n) = maskPoly x n := rfl

omit [CharP R 2] in
theorem one_code (x : R) : maskPoly x 1 = 1 := by
  change val x [true] = 1
  simp [val]

omit [CharP R 2] in
theorem zero_code (x : R) : maskPoly x 0 = 0 := by
  change val x [false] = 0
  simp [val]

theorem edge_identity (x : R) (s : Fin 7) (b : Bool) (i : Fin 3) :
    let g := entries s b
    let h := g.mat
    let t := g.adj i
    let old := directions s i
    let new := directions g.dest i
    let v := maskPoly x
    let f := v (modulus i)
    let d := if b then f else 1
    v h.l*(v old.1)^2+v h.m*(v old.2)^2 = (v t.c*v new.1+f*v t.t)*d ∧
    v h.p*(v old.1)^2+v h.q*(v old.2)^2 = (v t.c*v new.2+f*v t.u)*d := by
  have z := checked s b i
  simp only [edgeCheck, Bool.and_eq_true] at z
  obtain ⟨a,c⟩ := z
  constructor
  · have H := vsame x a
    cases b <;> simpa only [numerator, square, side, vplus, vtimes, val_bits,
      pow_two, Bool.false_eq_true, ite_false, ite_true, one_code] using H
  · have H := vsame x c
    cases b <;> simpa only [numerator, square, side, vplus, vtimes, val_bits,
      pow_two, Bool.false_eq_true, ite_false, ite_true, one_code] using H

theorem determinant (x : R) (s : Fin 7) (b : Bool) :
    let h := (entries s b).mat
    let v := maskPoly x
    v h.l * v h.q - v h.m * v h.p =
      if b then v (modulus 0) * v (modulus 1) * v (modulus 2) else 1 := by
  have hh := det_checked s b
  unfold detCheck at hh
  have H := vsame x hh
  have neg (a : R) : -a = a := neg_eq_of_add_eq_zero_left (double0 a)
  cases b <;> simpa only [vplus,vtimes, val_bits, Bool.false_eq_true, ite_false, ite_true, one_code,
    sub_eq_add_neg,neg] using H

end CollatzConjecture.QuarticReciprocalData

/- Ray29LinearHeightAlgebra -/
namespace CollatzConjecture.Ray29LinearHeightAlgebra

@[ext] structure Row (R : Type*) where
  a : R
  b : R
  c : R
deriving DecidableEq

variable {R : Type*} [CommRing R]

def Row.rel (t : Row R) (U V : R) : Prop := t.a + t.b * U + t.c * V = 0

def combine (r s : Row R) (L M : R) : Row R :=
  ⟨L * r.a + M * s.a, L * r.b + M * s.b, L * r.c + M * s.c⟩

structure Frame (U V : R) where
  r : Row R
  s : Row R
  unitMinor : r.b * s.c - r.c * s.b = 1
  minorU : r.c * s.a - r.a * s.c = U
  minorV : r.a * s.b - r.b * s.a = V

namespace Frame

variable {U V : R} (f : Frame U V)

def left (t : Row R) := t.b * f.s.c - t.c * f.s.b
def right (t : Row R) := f.r.b * t.c - f.r.c * t.b

theorem coordinates (t : Row R) (hrt : t.rel U V) :
    combine f.r f.s (f.left t) (f.right t) = t := by
  have ha : -(t.b * U + t.c * V) = t.a := by
    apply neg_eq_iff_add_eq_zero.mpr
    simpa [Row.rel, add_assoc, add_comm, add_left_comm] using hrt
  cases t with
  | mk a b c =>
    apply Row.ext
    · change (b * f.s.c - c * f.s.b) * f.r.a + (f.r.b * c - f.r.c * b) * f.s.a = a
      calc
        _ = -(b * (f.r.c * f.s.a - f.r.a * f.s.c) +
              c * (f.r.a * f.s.b - f.r.b * f.s.a)) := by ring
        _ = a := by rw [f.minorU, f.minorV]; exact ha
    · change (b * f.s.c - c * f.s.b) * f.r.b + (f.r.b * c - f.r.c * b) * f.s.b = b
      calc
        _ = b * (f.r.b * f.s.c - f.r.c * f.s.b) := by ring
        _ = b := by rw [f.unitMinor, mul_one]
    · change (b * f.s.c - c * f.s.b) * f.r.c + (f.r.b * c - f.r.c * b) * f.s.c = c
      calc
        _ = c * (f.r.b * f.s.c - f.r.c * f.s.b) := by ring
        _ = c := by rw [f.unitMinor, mul_one]

theorem recover (L M : R) :
    f.left (combine f.r f.s L M) = L ∧ f.right (combine f.r f.s L M) = M := by
  constructor
  · calc
      _ = L * (f.r.b * f.s.c - f.r.c * f.s.b) := by simp only [left, combine]; ring
      _ = L := by rw [f.unitMinor, mul_one]
  · calc
      _ = M * (f.r.b * f.s.c - f.r.c * f.s.b) := by simp only [right, combine]; ring
      _ = M := by rw [f.unitMinor, mul_one]

theorem cramerU (t : Row R) (hrt : t.rel U V) :
    f.left t * U = t.c * f.s.a - t.a * f.s.c ∧
    f.right t * U = f.r.c * t.a - f.r.a * t.c := by
  have h := f.coordinates t hrt
  have ha := congrArg Row.a h
  have hc := congrArg Row.c h
  dsimp only [combine] at ha hc
  constructor
  · rw [← ha, ← hc]; conv_lhs => rhs; rw [← f.minorU]
    ring
  · rw [← ha, ← hc]; conv_lhs => rhs; rw [← f.minorU]
    ring

theorem rows_rel : f.r.rel U V ∧ f.s.rel U V := by
  have minors (x y z : R)
      (zero : x*(f.r.b*f.s.c-f.r.c*f.s.b)
        + y*(f.r.c*f.s.a-f.r.a*f.s.c) + z*(f.r.a*f.s.b-f.r.b*f.s.a) = 0) :
      x + y*U + z*V = 0 := by
    simpa only [f.minorU, f.minorV, f.unitMinor, mul_one] using zero
  exact ⟨minors _ _ _ (by ring), minors _ _ _ (by ring)⟩

def base : Frame (1 : R) 1 where
  r := ⟨-1,1,0⟩
  s := ⟨-1,0,1⟩
  unitMinor := by simp
  minorU := by simp
  minorV := by simp

def map {S : Type*} [CommRing S] (g : R →+* S) : Frame (g U) (g V) where
  r := ⟨g f.r.a, g f.r.b, g f.r.c⟩
  s := ⟨g f.s.a, g f.s.b, g f.s.c⟩
  unitMinor := by simpa only [map_sub, map_mul, map_one] using congrArg g f.unitMinor
  minorU := by simpa only [map_sub, map_mul] using congrArg g f.minorU
  minorV := by simpa only [map_sub, map_mul] using congrArg g f.minorV

def square [CharP R 2] : Frame (U^2) (V^2) := f.map (frobenius R 2)

end Frame


/-- Embed a child relation over (u*U,v*V) into the parent's relation module. -/
def Row.lift (t : Row R) (u v : R) : Row R := ⟨t.a, t.b*u, t.c*v⟩

theorem Row.rel_lift {t : Row R} {u v U V : R} (ht : t.rel (u*U) (v*V)) :
    (t.lift u v).rel U V := by
  simpa only [Row.rel, Row.lift, mul_assoc] using ht

namespace Frame

variable {U V : R} (f : Frame U V)

private theorem detTransform (a b c d L M P Q : R) :
    (L*a+M*c)*(P*b+Q*d)-(L*b+M*d)*(P*a+Q*c) = (L*Q-M*P)*(a*d-b*c) := by ring

/-- Two rows obtained by dividing a change of basis in a parent frame.
The four multipliers have determinant u*v. This constructs the new minors directly. -/
def transformDiv [IsDomain R] {u v : R} (hu : u ≠ 0) (hv : v ≠ 0)
    (L M P Q : R) (r s : Row R)
    (hL : combine f.r f.s L M = r.lift u v)
    (hP : combine f.r f.s P Q = s.lift u v)
    (hdet : L*Q - M*P = u*v) : Frame (u*U) (v*V) := by
  have ha := congrArg Row.a hL
  have hb := congrArg Row.b hL
  have hc := congrArg Row.c hL
  have ia := congrArg Row.a hP
  have ib := congrArg Row.b hP
  have ic := congrArg Row.c hP
  dsimp only [combine, Row.lift] at ha hb hc ia ib ic
  refine ⟨r,s,?_,?_,?_⟩
  · apply mul_right_cancel₀ (mul_ne_zero hu hv)
    calc
      (r.b*s.c-r.c*s.b)*(u*v) = (r.b*u)*(s.c*v)-(r.c*v)*(s.b*u) := by ring
      _ = (L*Q-M*P)*(f.r.b*f.s.c-f.r.c*f.s.b) := by
        rw [← hb, ← ic, ← hc, ← ib]; exact detTransform .. 
      _ = 1*(u*v) := by rw [hdet, f.unitMinor, mul_one, one_mul]
  · apply mul_right_cancel₀ hv
    calc
      (r.c*s.a-r.a*s.c)*v = (r.c*v)*s.a-r.a*(s.c*v) := by ring
      _ = (L*Q-M*P)*(f.r.c*f.s.a-f.r.a*f.s.c) := by
        rw [← hc, ← ia, ← ha, ← ic]; exact detTransform ..
      _ = (u*U)*v := by rw [hdet, f.minorU]; ring
  · apply mul_right_cancel₀ hu
    calc
      (r.a*s.b-r.b*s.a)*u = r.a*(s.b*u)-(r.b*u)*s.a := by ring
      _ = (L*Q-M*P)*(f.r.a*f.s.b-f.r.b*f.s.a) := by
        rw [← ha, ← ib, ← hb, ← ia]; exact detTransform ..
      _ = (v*V)*u := by rw [hdet, f.minorV]; ring

end Frame

open Polynomial

variable {K : Type*} [Field K]

def Row.bounded (t : Row (Polynomial K)) (d : ℕ) : Prop :=
  t.a.natDegree ≤ d ∧ t.b.natDegree ≤ d ∧ t.c.natDegree ≤ d

private theorem detDegree (a b c d : Polynomial K) (h m : ℕ)
    (ha : a.natDegree ≤ h) (hb : b.natDegree ≤ m)
    (hc : c.natDegree ≤ h) (hd : d.natDegree ≤ m) :
    (a*b-c*d).natDegree ≤ h+m := by
  apply le_trans (natDegree_sub_le _ _)
  exact max_le ((natDegree_mul_le ..).trans (Nat.add_le_add ha hb))
    ((natDegree_mul_le ..).trans (Nat.add_le_add hc hd))

namespace Frame

variable {U V : Polynomial K} (f : Frame U V)

theorem coordinateDegree (t : Row (Polynomial K)) (hrt : t.rel U V) {h d : ℕ}
    (hr : f.r.bounded d) (hs : f.s.bounded d) (ht : t.bounded h) :
    (f.left t * U).natDegree ≤ h+d ∧ (f.right t * U).natDegree ≤ h+d := by
  obtain ⟨hl,hm⟩ := f.cramerU t hrt
  rw [hl, hm, mul_comm f.r.c, mul_comm f.r.a]
  exact ⟨detDegree _ _ _ _ h d ht.2.2 hs.1 ht.1 hs.2.2,
    detDegree _ _ _ _ h d ht.1 hr.2.2 ht.2.2 hr.1⟩

theorem coordinates_bounded (t : Row (Polynomial K)) (hrt : t.rel U V) {w d : ℕ}
    (hu : U ≠ 0) (hd : U.natDegree = 2*d)
    (hr : f.r.bounded d) (hs : f.s.bounded d) (ht : t.bounded (d+w)) :
    (f.left t).natDegree ≤ w ∧ (f.right t).natDegree ≤ w := by
  obtain ⟨hl,hm⟩ := f.coordinateDegree t hrt hr hs ht
  have cut (p : Polynomial K) (hp : (p*U).natDegree ≤ d+w+d) : p.natDegree ≤ w := by
    by_cases h : p = 0
    · simp [h]
    · rw [natDegree_mul h hu, hd] at hp
      omega
  exact ⟨cut _ hl, cut _ hm⟩

theorem no_short (t : Row (Polynomial K)) (hrt : t.rel U V) {h d : ℕ}
    (hu : U ≠ 0) (hd : U.natDegree = 2*d) (hshort : h < d)
    (hr : f.r.bounded d) (hs : f.s.bounded d) (ht : t.bounded h) :
    t = ⟨0,0,0⟩ := by
  obtain ⟨hl,hm⟩ := f.coordinateDegree t hrt hr hs ht
  have cut (p : Polynomial K) (hp : (p*U).natDegree ≤ h+d) : p = 0 := by
    by_contra hn
    rw [natDegree_mul hn hu, hd] at hp
    omega
  have eq := f.coordinates t hrt
  rw [cut _ hl, cut _ hm] at eq
  simpa only [combine, zero_mul, add_zero] using eq.symm


theorem least_height (d : ℕ) (hu : U ≠ 0) (hd : U.natDegree = 2*d)
    (hr : f.r.bounded d) (hs : f.s.bounded d) (h : ℕ) :
    (∃ t : Row (Polynomial K), t.rel U V ∧ t.bounded h ∧ t ≠ ⟨0,0,0⟩) ↔ d ≤ h := by
  constructor
  · rintro ⟨t, hrel, hb, hn⟩
    by_contra! hh
    exact hn (f.no_short t hrel hu hd hh hr hs hb)
  · intro hle
    refine ⟨f.r, f.rows_rel.1, ⟨hr.1.trans hle, hr.2.1.trans hle, hr.2.2.trans hle⟩, ?_⟩
    intro z
    have eq := f.unitMinor
    rw [z] at eq
    simp at eq

/-- Descent restricted to multiplier degree w, including the affine equivalent
of the infinity condition: the first numerator has the child's original height. -/
theorem odd_descent (t : Row (Polynomial K)) {u v : Polynomial K} {w d h : ℕ}
    (ht : t.rel (u*U) (v*V)) (hwidth : t.bounded h)
    (hu : U ≠ 0) (hd : U.natDegree = 2*d)
    (hr : f.r.bounded d) (hs : f.s.bounded d)
    (hmax : h ≤ d+w) (humax : h + u.natDegree ≤ d+w)
    (hvmax : h + v.natDegree ≤ d+w) :
    ∃ L M : Polynomial K, L.natDegree ≤ w ∧ M.natDegree ≤ w ∧
      (combine f.r f.s L M).a.natDegree ≤ h ∧
      combine f.r f.s L M = t.lift u v := by
  have hrt := Row.rel_lift ht
  have hbt : (t.lift u v).bounded (d+w) := by
    refine ⟨hwidth.1.trans hmax, ?_, ?_⟩
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right hwidth.2.1 _).trans humax)
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right hwidth.2.2 _).trans hvmax)
  obtain ⟨hL,hM⟩ := f.coordinates_bounded _ hrt hu hd hr hs hbt
  refine ⟨_,_,hL,hM,?_,f.coordinates _ hrt⟩
  calc
    _ = (t.lift u v).a.natDegree := congrArg (fun n => n.a.natDegree) (f.coordinates _ hrt)
    _ ≤ h := hwidth.1



theorem square_bounded [CharP K 2] {d : ℕ} (hr : f.r.bounded d) (hs : f.s.bounded d) :
    f.square.r.bounded (2*d) ∧ f.square.s.bounded (2*d) := by
  have bound (p : Polynomial K) (hp : p.natDegree ≤ d) : (p^2).natDegree ≤ 2*d := by
    rw [pow_two, two_mul]
    exact (natDegree_mul_le ..).trans (Nat.add_le_add hp hp)
  exact ⟨⟨bound _ hr.1, bound _ hr.2.1, bound _ hr.2.2⟩,
    ⟨bound _ hs.1, bound _ hs.2.1, bound _ hs.2.2⟩⟩

private theorem comboBound (d : ℕ) {L M x y : Polynomial K}
    (hL : L.natDegree ≤ 6) (hM : M.natDegree ≤ 6)
    (hx : x.natDegree ≤ d) (hy : y.natDegree ≤ d) :
    (L*x+M*y).natDegree ≤ d+6 := by
  rw [Nat.add_comm d]
  exact (natDegree_add_le ..).trans (max_le
    ((natDegree_mul_le ..).trans (Nat.add_le_add hL hx))
    ((natDegree_mul_le ..).trans (Nat.add_le_add hM hy)))

/-- Bounded odd child of a frame, using the explicit two rows of the finite
degree-six kernel and its determinant. The output keeps both literal lifts. -/
theorem odd_lift {d : ℕ} (hr : f.r.bounded d) (hs : f.s.bounded d)
    {u v : Polynomial K} (hu : u.natDegree = 4) (hv : v.natDegree = 4)
    {L M P Q : Polynomial K}
    (hL : L.natDegree ≤ 6) (hM : M.natDegree ≤ 6)
    (hP : P.natDegree ≤ 6) (hQ : Q.natDegree ≤ 6)
    (hdet : L*Q-M*P = u*v)
    (ra : (combine f.r f.s L M).a.natDegree ≤ d+2)
    (sa : (combine f.r f.s P Q).a.natDegree ≤ d+2)
    (rb : u ∣ (combine f.r f.s L M).b) (rc : v ∣ (combine f.r f.s L M).c)
    (sb : u ∣ (combine f.r f.s P Q).b) (sc : v ∣ (combine f.r f.s P Q).c) :
    ∃ g : Frame (u*U) (v*V), g.r.bounded (d+2) ∧ g.s.bounded (d+2) ∧
      combine f.r f.s L M = g.r.lift u v ∧ combine f.r f.s P Q = g.s.lift u v := by
  have pos (a : Polynomial K) (h : a.natDegree = 4) : a ≠ 0 := by
    rintro rfl
    simp at h
  have divBound (a b : Polynomial K) (ha : a.natDegree = 4)
      (hb : (a*b).natDegree ≤ d+6) : b.natDegree ≤ d+2 := by
    by_cases h : b = 0
    · simp [h]
    · rw [natDegree_mul (pos _ ha) h, ha] at hb
      omega
  have oneRow (A B : Polynomial K) (hA : A.natDegree ≤ 6) (hB : B.natDegree ≤ 6)
      (ha : (combine f.r f.s A B).a.natDegree ≤ d+2)
      (hb : u ∣ (combine f.r f.s A B).b) (hc : v ∣ (combine f.r f.s A B).c) :
      ∃ t : Row (Polynomial K), t.bounded (d+2) ∧ combine f.r f.s A B = t.lift u v := by
    obtain ⟨b, eb⟩ := hb
    obtain ⟨c, ec⟩ := hc
    have hb' := comboBound d hA hB hr.2.1 hs.2.1
    have hc' := comboBound d hA hB hr.2.2 hs.2.2
    change ((combine f.r f.s A B).b).natDegree ≤ d+6 at hb'
    change ((combine f.r f.s A B).c).natDegree ≤ d+6 at hc'
    rw [eb] at hb'
    rw [ec] at hc'
    refine ⟨⟨(combine f.r f.s A B).a,b,c⟩, ⟨ha,divBound _ _ hu hb',divBound _ _ hv hc'⟩,?_⟩
    apply Row.ext
    · rfl
    · exact eb.trans (mul_comm _ _)
    · exact ec.trans (mul_comm _ _)
  obtain ⟨r,br,er⟩ := oneRow L M hL hM ra rb rc
  obtain ⟨s,bs,es⟩ := oneRow P Q hP hQ sa sb sc
  exact ⟨f.transformDiv (pos _ hu) (pos _ hv) L M P Q r s er es hdet,br,bs,er,es⟩

end Frame
end CollatzConjecture.Ray29LinearHeightAlgebra

/- Ray29LinearHeightThree -/
namespace CollatzConjecture.Ray29LinearHeightAlgebra

variable {R : Type*} [CommRing R]

def Row.rel3 (t : Row R) (A B C : R) : Prop := t.a*A + t.b*B + t.c*C = 0

def Row.scale3 (t : Row R) (a b c : R) : Row R := ⟨t.a*a,t.b*b,t.c*c⟩

structure Frame3 (A B C : R) where
  r : Row R
  s : Row R
  minorA : r.b * s.c - r.c * s.b = A
  minorB : r.c * s.a - r.a * s.c = B
  minorC : r.a * s.b - r.b * s.a = C

namespace Frame3

variable {A B C : R} (f : Frame3 A B C)

theorem rows_rel : f.r.rel3 A B C ∧ f.s.rel3 A B C := by
  have go (x y z : R)
      (h : x*(f.r.b*f.s.c-f.r.c*f.s.b) + y*(f.r.c*f.s.a-f.r.a*f.s.c) +
        z*(f.r.a*f.s.b-f.r.b*f.s.a) = 0) : x*A + y*B + z*C = 0 := by
    simpa only [f.minorA,f.minorB,f.minorC] using h
  exact ⟨go _ _ _ (by ring),go _ _ _ (by ring)⟩

def base : Frame3 (1 : R) 1 1 where
  r := ⟨-1,1,0⟩
  s := ⟨-1,0,1⟩
  minorA := by simp
  minorB := by simp
  minorC := by simp

def map {S : Type*} [CommRing S] (g : R →+* S) : Frame3 (g A) (g B) (g C) where
  r := ⟨g f.r.a,g f.r.b,g f.r.c⟩
  s := ⟨g f.s.a,g f.s.b,g f.s.c⟩
  minorA := by simpa only [map_sub,map_mul] using congrArg g f.minorA
  minorB := by simpa only [map_sub,map_mul] using congrArg g f.minorB
  minorC := by simpa only [map_sub,map_mul] using congrArg g f.minorC

def square [CharP R 2] : Frame3 (A^2) (B^2) (C^2) := f.map (frobenius R 2)

private theorem detTransform (a b c d L M P Q : R) :
    (L*a+M*c)*(P*b+Q*d)-(L*b+M*d)*(P*a+Q*c) = (L*Q-M*P)*(a*d-b*c) := by ring

def transformDiv [IsDomain R] {a b c : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (L M P Q : R) (r s : Row R)
    (er : combine f.r f.s L M = r.scale3 a b c)
    (es : combine f.r f.s P Q = s.scale3 a b c)
    (hdet : L*Q-M*P = a*b*c) : Frame3 (a*A) (b*B) (c*C) := by
  have ra := congrArg Row.a er
  have rb := congrArg Row.b er
  have rc := congrArg Row.c er
  have sa := congrArg Row.a es
  have sb := congrArg Row.b es
  have sc := congrArg Row.c es
  dsimp only [combine,Row.scale3] at ra rb rc sa sb sc
  refine ⟨r,s,?_,?_,?_⟩
  · apply mul_right_cancel₀ (mul_ne_zero hb hc)
    calc
      _ = (r.b*b)*(s.c*c)-(r.c*c)*(s.b*b) := by ring
      _ = (L*Q-M*P)*(f.r.b*f.s.c-f.r.c*f.s.b) := by
        rw [← rb,← sc,← rc,← sb]; exact detTransform ..
      _ = _ := by rw [hdet,f.minorA]; ring
  · apply mul_right_cancel₀ (mul_ne_zero hc ha)
    calc
      _ = (r.c*c)*(s.a*a)-(r.a*a)*(s.c*c) := by ring
      _ = (L*Q-M*P)*(f.r.c*f.s.a-f.r.a*f.s.c) := by
        rw [← rc,← sa,← ra,← sc]; exact detTransform ..
      _ = _ := by rw [hdet,f.minorB]; ring
  · apply mul_right_cancel₀ (mul_ne_zero ha hb)
    calc
      _ = (r.a*a)*(s.b*b)-(r.b*b)*(s.a*a) := by ring
      _ = (L*Q-M*P)*(f.r.a*f.s.b-f.r.b*f.s.a) := by
        rw [← ra,← sb,← rb,← sa]; exact detTransform ..
      _ = _ := by rw [hdet,f.minorC]; ring

end Frame3

open Polynomial

variable {K : Type*} [Field K]

namespace Frame3

variable {A B C : Polynomial K} (f : Frame3 A B C)

theorem square_bounded [CharP K 2] {d : ℕ} (hr : f.r.bounded d) (hs : f.s.bounded d) :
    f.square.r.bounded (2*d) ∧ f.square.s.bounded (2*d) := by
  have bound (p : Polynomial K) (hp : p.natDegree ≤ d) : (p^2).natDegree ≤ 2*d := by
    rw [pow_two,two_mul]
    exact (natDegree_mul_le ..).trans (Nat.add_le_add hp hp)
  exact ⟨⟨bound _ hr.1,bound _ hr.2.1,bound _ hr.2.2⟩,
    ⟨bound _ hs.1,bound _ hs.2.1,bound _ hs.2.2⟩⟩

/-- Lift two degree-six coefficient pairs when all three moduli are monic
quartics in the same affine chart. The child records all six quotients. -/
theorem odd_lift {d : ℕ} (hr : f.r.bounded d) (hs : f.s.bounded d)
    {a b c : Polynomial K} (ha : a.natDegree = 4) (hb : b.natDegree = 4) (hc : c.natDegree = 4)
    {L M P Q : Polynomial K}
    (hL : L.natDegree ≤ 6) (hM : M.natDegree ≤ 6)
    (hP : P.natDegree ≤ 6) (hQ : Q.natDegree ≤ 6)
    (hdet : L*Q-M*P = a*b*c)
    (ra : a ∣ (combine f.r f.s L M).a) (rb : b ∣ (combine f.r f.s L M).b)
    (rc : c ∣ (combine f.r f.s L M).c) (sa : a ∣ (combine f.r f.s P Q).a)
    (sb : b ∣ (combine f.r f.s P Q).b) (sc : c ∣ (combine f.r f.s P Q).c) :
    ∃ g : Frame3 (a*A) (b*B) (c*C), g.r.bounded (d+2) ∧ g.s.bounded (d+2) ∧
      combine f.r f.s L M = g.r.scale3 a b c ∧ combine f.r f.s P Q = g.s.scale3 a b c := by
  have nz (u : Polynomial K) (h : u.natDegree = 4) : u ≠ 0 := by
    rintro rfl
    simp at h
  have oneCoord (J N x y u : Polynomial K) (hJ : J.natDegree ≤ 6) (hN : N.natDegree ≤ 6)
      (hx : x.natDegree ≤ d) (hy : y.natDegree ≤ d) (hu : u.natDegree = 4)
      (dv : u ∣ J*x+N*y) : ∃ z, z.natDegree ≤ d+2 ∧ J*x+N*y=z*u := by
    obtain ⟨z,e⟩ := dv
    refine ⟨z,?_,e.trans (mul_comm _ _)⟩
    have h : (J*x+N*y).natDegree ≤ 6+d :=
      (natDegree_add_le ..).trans (max_le ((natDegree_mul_le ..).trans (Nat.add_le_add hJ hx))
        ((natDegree_mul_le ..).trans (Nat.add_le_add hN hy)))
    by_cases zero : z = 0
    · simp [zero]
    · rw [e,natDegree_mul (nz _ hu) zero,hu] at h
      omega
  have oneRow (J N : Polynomial K) (hJ : J.natDegree ≤ 6) (hN : N.natDegree ≤ 6)
      (da : a ∣ (combine f.r f.s J N).a) (db : b ∣ (combine f.r f.s J N).b)
      (dc : c ∣ (combine f.r f.s J N).c) :
      ∃ t : Row (Polynomial K), t.bounded (d+2) ∧ combine f.r f.s J N = t.scale3 a b c := by
    obtain ⟨x,hx,ex⟩ := oneCoord J N _ _ a hJ hN hr.1 hs.1 ha da
    obtain ⟨y,hy,ey⟩ := oneCoord J N _ _ b hJ hN hr.2.1 hs.2.1 hb db
    obtain ⟨z,hz,ez⟩ := oneCoord J N _ _ c hJ hN hr.2.2 hs.2.2 hc dc
    exact ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,Row.ext ex ey ez⟩
  obtain ⟨r,br,er⟩ := oneRow L M hL hM ra rb rc
  obtain ⟨s,bs,es⟩ := oneRow P Q hP hQ sa sb sc
  exact ⟨f.transformDiv (nz _ ha) (nz _ hb) (nz _ hc) L M P Q r s er es hdet,br,bs,er,es⟩

theorem no_short (t : Row (Polynomial K)) (ht : t.rel3 A B C) {h d : ℕ}
    (hcop : IsCoprime A B) (hn : A ≠ 0) (hd : A.natDegree = 2*d) (sh : h < d)
    (hr : f.r.bounded d) (hs : f.s.bounded d) (hb : t.bounded h) :
    t = ⟨0,0,0⟩ := by
  have van (v : Row (Polynomial K)) (hv : v.rel3 A B C) (hdeg : v.bounded d) :
      t.b*v.c-t.c*v.b = 0 := by
    have ec : (t.b*v.c-t.c*v.b)*B = (t.c*v.a-t.a*v.c)*A := by
      dsimp only [Row.rel3] at ht hv
      linear_combination v.c*ht - t.c*hv
    obtain ⟨j,k,hjk⟩ := hcop
    let m := t.b*v.c-t.c*v.b
    let m' := t.c*v.a-t.a*v.c
    have divs : A ∣ m := by
      refine ⟨m*j+m'*k,?_⟩
      calc
        m = m*1 := (mul_one _).symm
        _ = m*(j*A+k*B) := congrArg _ hjk.symm
        _ = (m*j)*A + (m*B)*k := by ring
        _ = A*(m*j+m'*k) := by rw [show m*B=m'*A from ec]; ring
    obtain ⟨z,ez⟩ := divs
    have lim : m.natDegree ≤ h+d :=
      (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans (Nat.add_le_add hb.2.1 hdeg.2.2))
        ((natDegree_mul_le ..).trans (Nat.add_le_add hb.2.2 hdeg.2.1)))
    by_cases hz : z=0
    · simpa only [hz,mul_zero,m] using ez
    · rw [ez,natDegree_mul hn hz,hd] at lim
      omega
  have er := van f.r f.rows_rel.1 hr
  have es := van f.s f.rows_rel.2 hs
  have tb : t.b = 0 := by
    apply (mul_eq_zero.mp (show t.b*A=0 from ?_)).resolve_right hn
    calc
      _ = t.b*(f.r.b*f.s.c-f.r.c*f.s.b) := congrArg _ f.minorA.symm
      _ = 0 := by linear_combination f.r.b*es - f.s.b*er
  have tc : t.c = 0 := by
    apply (mul_eq_zero.mp (show t.c*A=0 from ?_)).resolve_right hn
    calc
      _ = t.c*(f.r.b*f.s.c-f.r.c*f.s.b) := congrArg _ f.minorA.symm
      _ = 0 := by linear_combination f.r.c*es - f.s.c*er
  have ta : t.a = 0 := (mul_eq_zero.mp (by simpa only [Row.rel3,tb,tc,zero_mul,add_zero] using ht)).resolve_right hn
  exact Row.ext ta tb tc

theorem least_height (d : ℕ) (hcop : IsCoprime A B) (hn : A ≠ 0) (hd : A.natDegree = 2*d)
    (hr : f.r.bounded d) (hs : f.s.bounded d) (h : ℕ) :
    (∃ t : Row (Polynomial K), t.rel3 A B C ∧ t.bounded h ∧ t ≠ ⟨0,0,0⟩) ↔ d ≤ h := by
  constructor
  · rintro ⟨t,ht,hh,nz⟩
    by_contra! sh
    exact nz (f.no_short t ht hcop hn hd sh hr hs hh)
  · intro ge
    refine ⟨f.r,f.rows_rel.1,⟨hr.1.trans ge,hr.2.1.trans ge,hr.2.2.trans ge⟩,?_⟩
    intro zero
    have eq := f.minorA
    rw [zero] at eq
    exact hn (by simpa only [zero_mul, sub_self] using eq.symm)

end Frame3
end CollatzConjecture.Ray29LinearHeightAlgebra

/- Ray29LinearHeightReciprocal -/
namespace CollatzConjecture.Ray29LinearHeightAlgebra

noncomputable section

open Polynomial
variable {K : Type*} [Field K]

def Row.flip (t : Row (Polynomial K)) (d : ℕ) : Row (Polynomial K) :=
  ⟨reflect d t.a, reflect d t.b, reflect d t.c⟩

theorem Row.flip_bounded (t : Row (Polynomial K)) {d : ℕ} (ht : t.bounded d) :
    (t.flip d).bounded d := by
  have cut (p : Polynomial K) (h : p.natDegree ≤ d) : (reflect d p).natDegree ≤ d :=
    natDegree_reflect_le.trans (max_le (by rfl) h)
  exact ⟨cut _ ht.1,cut _ ht.2.1,cut _ ht.2.2⟩

namespace Frame3

variable {A B C : Polynomial K}

def flip (f : Frame3 A B C) (d : ℕ) (hr : f.r.bounded d) (hs : f.s.bounded d) :
    Frame3 (reflect (d+d) A) (reflect (d+d) B) (reflect (d+d) C) := by
  have trans (x y z w T : Polynomial K)
      (hx : x.natDegree ≤ d) (hy : y.natDegree ≤ d)
      (hz : z.natDegree ≤ d) (hw : w.natDegree ≤ d) (ht : x*y-z*w=T) :
      reflect d x * reflect d y - reflect d z * reflect d w = reflect (d+d) T := by
    rw [← ht,reflect_sub,reflect_mul _ _ hx hy,reflect_mul _ _ hz hw]
  exact ⟨f.r.flip d,f.s.flip d,
    trans _ _ _ _ _ hr.2.1 hs.2.2 hr.2.2 hs.2.1 f.minorA,
    trans _ _ _ _ _ hr.2.2 hs.1 hr.1 hs.2.2 f.minorB,
    trans _ _ _ _ _ hr.1 hs.2.1 hr.2.1 hs.1 f.minorC⟩

def toAffine (f : Frame3 (1 : Polynomial K) B C) : Frame B C :=
  ⟨f.r,f.s,f.minorA,f.minorB,f.minorC⟩

end Frame3

def quarticU : Polynomial K := 1+X+X^2+X^3+X^4
def quarticV : Polynomial K := 1+X^3+X^4
def reciprocalV : Polynomial K := 1+X+X^4

private theorem quarticU_deg : (quarticU : Polynomial K).natDegree = 4 := by
  unfold quarticU
  compute_degree <;> first | exact one_ne_zero | decide

private theorem reciprocalV_deg : (reciprocalV : Polynomial K).natDegree = 4 := by
  unfold reciprocalV
  compute_degree
  exact one_ne_zero

private theorem reflectU : reflect 4 (quarticU : Polynomial K) = quarticU := by
  unfold quarticU
  simp only [reflect_add, reflect_one, reflect_monomial]
  rw [show reflect 4 (X : Polynomial K) = X^3 by
    simpa only [pow_one,revAt_le (show 1 ≤ 4 by decide)] using (reflect_monomial (R:=K) 4 1)]
  rw [revAt_le (show 2 ≤ 4 by decide),revAt_le (show 3 ≤ 4 by decide),revAt_le (show 4 ≤ 4 by decide)]
  change X^4+X^3+X^2+X^1+X^0=_
  ring

private theorem reflectV : reflect 4 (reciprocalV : Polynomial K) = quarticV := by
  unfold reciprocalV quarticV
  simp only [reflect_add,reflect_one,reflect_monomial]
  rw [show reflect 4 (X : Polynomial K) = X^3 by
    simpa only [pow_one,revAt_le (show 1 ≤ 4 by decide)] using (reflect_monomial (R:=K) 4 1)]
  rw [revAt_le (show 4 ≤ 4 by decide)]
  change X^4+X^3+X^0=_
  ring

private theorem reflectPowers (p : Polynomial K) (h : p.natDegree ≤ 4) (e : ℕ) :
    reflect (4*e) (p^e) = (reflect 4 p)^e := by
  induction e with
  | zero => simp [reflect_one]
  | succ e ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ,reflect_mul]
    · rw [ih]
    · rw [natDegree_pow]; exact (Nat.mul_comm e 4) ▸ Nat.mul_le_mul_left e h
    · exact h

/-- The three ordinary polynomials in the reciprocal chart recover the original
quartic pair, including the actual minimum-height assertion with no gcd premise. -/
theorem original_height (e : ℕ)
    (f : Frame3 (((X : Polynomial K)^4)^e) (quarticU^e) (reciprocalV^e))
    (hr : f.r.bounded (2*e)) (hs : f.s.bounded (2*e)) (h : ℕ) :
    (∃ t : Row (Polynomial K), t.rel (quarticU^e) (quarticV^e) ∧ t.bounded h ∧ t ≠ ⟨0,0,0⟩)
      ↔ 2*e ≤ h := by
  let g := f.flip (2*e) hr hs
  have gr := f.r.flip_bounded hr
  have gs := f.s.flip_bounded hs
  have gcon : 2*e+2*e=4*e := by omega
  have hA : reflect (2*e+2*e) (((X:Polynomial K)^4)^e) = 1 := by
    rw [gcon,←pow_mul,←reflect_one,reflect_reflect]
  have hB : reflect (2*e+2*e) (quarticU^e : Polynomial K) = quarticU^e := by
    rw [gcon,reflectPowers _ (le_of_eq quarticU_deg),reflectU]
  have hC : reflect (2*e+2*e) (reciprocalV^e : Polynomial K) = quarticV^e := by
    rw [gcon,reflectPowers _ (le_of_eq reciprocalV_deg),reflectV]
  let aff : Frame (quarticU^e : Polynomial K) (quarticV^e) :=
    ⟨g.r,g.s,g.minorA.trans hA,g.minorB.trans hB,g.minorC.trans hC⟩
  have hu : (quarticU : Polynomial K) ≠ 0 := fun hz => by
    have hd : (quarticU : Polynomial K).natDegree=4 := quarticU_deg
    rw [hz,natDegree_zero] at hd
    omega
  apply aff.least_height (2*e) (pow_ne_zero _ hu) _ gr gs
  rw [natDegree_pow,quarticU_deg]
  omega

end
end CollatzConjecture.Ray29LinearHeightAlgebra

/- Ray29LinearHeightGraph -/
namespace CollatzConjecture.Ray29LinearHeightAlgebra

noncomputable section
open Polynomial

variable {K : Type*} [Field K]

def Row.get {R : Type*} (r : Row R) (i : Fin 3) : R :=
  if i=0 then r.a else if i=1 then r.b else r.c

def graphModulus (i : Fin 3) : Polynomial K :=
  if i=0 then X^4 else if i=1 then quarticU else reciprocalV

structure Four (R : Type*) where
  l : R
  m : R
  p : R
  q : R

def Four.bounded (a : Four (Polynomial K)) (d : ℕ) : Prop :=
  a.l.natDegree ≤ d ∧ a.m.natDegree ≤ d ∧ a.p.natDegree ≤ d ∧ a.q.natDegree ≤ d

/-- A graph with three tables and proofs of the six compatibility conditions. -/
structure CheckedGraph (D N C : Type*) (R₀ R₁ R₂ : D → Prop)
    (B E : C → Prop) (S : D → N → C → Prop) where
  dir : D
  next : N
  coeff : C
  root0 : R₀ dir
  root1 : R₁ dir
  root2 : R₂ dir
  bound : B coeff
  det : E coeff
  localStep : S dir next coeff

abbrev QuadGraph (K : Type*) [Field K] [CharP K 2] :=
  CheckedGraph
    (Fin 7 → Fin 3 → Polynomial K × Polynomial K)
    (Fin 7 → Bool → Fin 7)
    (Fin 7 → Bool → Four (Polynomial K))
    (fun dir => dir 0 0 = (1,1))
    (fun dir => dir 0 1 = (1,0))
    (fun dir => dir 0 2 = (0,1))
    (fun coeff => ∀ s b, (coeff s b).bounded (if b then 6 else 0))
    (fun coeff => ∀ s b, (coeff s b).l*(coeff s b).q-(coeff s b).m*(coeff s b).p =
      if b then graphModulus 0*graphModulus 1*graphModulus 2 else 1)
    (fun dir next coeff => ∀ s b (i : Fin 3),
      let k := coeff s b
      let a := dir s i
      let n := dir (next s b) i
      let f : Polynomial K := graphModulus i
      ∃ c t t' : Polynomial K,
        k.l*a.1^2+k.m*a.2^2=(c*n.1+f*t)*(if b then f else 1) ∧
        k.p*a.1^2+k.q*a.2^2=(c*n.2+f*t')*(if b then f else 1))

namespace QuadGraph

variable [CharP K 2] (G : QuadGraph K)

private def Tracks (r s : Row (Polynomial K)) (j : Fin 7) : Prop :=
  ∀ i, ∃ u h k : Polynomial K,
    r.get i=u*(G.dir j i).1+graphModulus i*h ∧ s.get i=u*(G.dir j i).2+graphModulus i*k

private def Ready (e : ℕ) : Prop :=
  ∃ j : Fin 7, ∃ f : Frame3 ((graphModulus 0 : Polynomial K)^e)
          ((graphModulus 1)^e) ((graphModulus 2)^e),
    f.r.bounded (2*e) ∧ f.s.bounded (2*e) ∧ G.Tracks f.r f.s j

omit [CharP K 2] in
private theorem modDegree (i : Fin 3) : (graphModulus i : Polynomial K).natDegree=4 := by
  fin_cases i
  · change (X^4 : Polynomial K).natDegree=4
    simp
  · change (1+X+X^2+X^3+X^4 : Polynomial K).natDegree=4
    compute_degree <;> first | exact one_ne_zero | decide
  · change (1+X+X^4 : Polynomial K).natDegree=4
    compute_degree
    exact one_ne_zero

private theorem initial : G.Ready 0 := by
  have minus : (-1:Polynomial K)=1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    calc (1:Polynomial K)+1 = 2 := by ring
         _ = 0 := CharP.cast_eq_zero (Polynomial K) 2
  let f : Frame3 ((graphModulus 0 : Polynomial K)^0) ((graphModulus 1)^0) ((graphModulus 2)^0) :=
    ⟨Frame3.base.r,Frame3.base.s,Frame3.base.minorA.trans (pow_zero _).symm,
      Frame3.base.minorB.trans (pow_zero _).symm,Frame3.base.minorC.trans (pow_zero _).symm⟩
  refine ⟨0,f,?_,?_,?_⟩
  · simp [f,Frame3.base,Row.bounded]
  · simp [f,Frame3.base,Row.bounded]
  · intro i
    refine ⟨1,0,0,?_⟩
    fin_cases i
    · simp [f,Frame3.base,Row.get,G.root0,minus]
    · simp [f,Frame3.base,Row.get,G.root1]
    · simp [f,Frame3.base,Row.get,G.root2]

private def denom (b : Bool) (f : Polynomial K) : Polynomial K := if b then f else 1

private theorem weighted {b : Bool} {f u x y k l i j p L M c t : Polynomial K}
    (hr : i=u*x+f*k) (hs : j=u*y+f*l) (ht : L*x^2+M*y^2=(c*p+f*t)*denom b f) :
    L*i^2+M*j^2 = ((u^2*c)*p+f*(u^2*t+(if b then 1 else f)*(L*k^2+M*l^2)))*denom b f := by
  have sq (a z : Polynomial K) : (a+z)^2=a^2+z^2 := (frobenius (Polynomial K) 2).map_add a z
  rw [hr,hs,sq,sq]
  calc
    _ = u^2*(L*x^2+M*y^2)+f^2*(L*k^2+M*l^2) := by ring
    _ = _ := by rw [ht]; cases b <;> simp only [denom,Bool.false_eq_true,ite_false,ite_true] <;> ring

private theorem localLift {j : Fin 7} {r s : Row (Polynomial K)}
    (old : G.Tracks r s j) (b : Bool) (i : Fin 3) :
    let k := G.coeff j b
    let p := G.dir (G.next j b) i
    let f : Polynomial K := graphModulus i
    ∃ u t t' : Polynomial K,
      k.l*(r.get i)^2+k.m*(s.get i)^2 = (u*p.1+f*t)*denom b f ∧
      k.p*(r.get i)^2+k.q*(s.get i)^2 = (u*p.2+f*t')*denom b f := by
  obtain ⟨u,h,l,hr,hs⟩ := old i
  obtain ⟨c,t,t',hp,hq⟩ := G.localStep j b i
  exact ⟨_,_,_,weighted hr hs hp,weighted hr hs hq⟩

omit [CharP K 2] in
private theorem getBound {r : Row (Polynomial K)} {d : ℕ} (h : r.bounded d) (i : Fin 3) :
    (r.get i).natDegree ≤ d := by
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

omit [CharP K 2] in
private theorem boundLift (b : Bool) (e : ℕ) (i : Fin 3) (L M r s p : Polynomial K)
    (hL : L.natDegree ≤ if b then 6 else 0) (hM : M.natDegree ≤ if b then 6 else 0)
    (hr : r.natDegree ≤ 2*e) (hs : s.natDegree ≤ 2*e)
    (eq : L*r^2+M*s^2=p*denom b (graphModulus i)) :
    p.natDegree ≤ 2*(2*e+b.toNat) := by
  have rs (a : Polynomial K) (ha : a.natDegree ≤ 2*e) : (a^2).natDegree ≤ 4*e := by
    rw [natDegree_pow]
    omega
  have lim : (L*r^2+M*s^2).natDegree ≤ (if b then 6 else 0)+4*e :=
    (natDegree_add_le ..).trans (max_le ((natDegree_mul_le ..).trans (Nat.add_le_add hL (rs _ hr)))
      ((natDegree_mul_le ..).trans (Nat.add_le_add hM (rs _ hs))))
  rw [eq] at lim
  cases b
  · simp [denom] at lim
    simp only [Bool.toNat_false,Nat.add_zero]
    omega
  · have deg := modDegree (K:=K) i
    have nz : (graphModulus i : Polynomial K) ≠ 0 := by
      intro ng
      simp [ng] at deg
    by_cases z : p=0
    · simp [z]
    · simp only [denom,ite_true,natDegree_mul z nz,deg] at lim
      simp only [Bool.toNat_true]
      omega

private theorem advance {e : ℕ} (w : G.Ready e) (b : Bool) : G.Ready (2*e+b.toNat) := by
  classical
  obtain ⟨s,f,fr,fs,old⟩ := w
  let c := G.coeff s b
  let n := G.next s b
  choose u k l both using (fun i => G.localLift old b i)
  let rowL (i : Fin 3) := u i*(G.dir n i).1+graphModulus i*k i
  let rowM (i : Fin 3) := u i*(G.dir n i).2+graphModulus i*l i
  let r : Row (Polynomial K) := ⟨rowL 0,rowL 1,rowL 2⟩
  let t : Row (Polynomial K) := ⟨rowM 0,rowM 1,rowM 2⟩
  have er : combine f.square.r f.square.s c.l c.m =
      r.scale3 (denom b (graphModulus 0)) (denom b (graphModulus 1)) (denom b (graphModulus 2)) :=
    Row.ext (both 0).1 (both 1).1 (both 2).1
  have et : combine f.square.r f.square.s c.p c.q =
      t.scale3 (denom b (graphModulus 0)) (denom b (graphModulus 1)) (denom b (graphModulus 2)) :=
    Row.ext (both 0).2 (both 1).2 (both 2).2
  have det : c.l*c.q-c.m*c.p =
      denom b (graphModulus 0)*denom b (graphModulus 1)*denom b (graphModulus 2) := by
    cases b
    · exact (G.det s false).trans (by simp [denom])
    · exact G.det s true
  have pos (i : Fin 3) : denom b (graphModulus i : Polynomial K) ≠ 0 := by
    cases b
    · simp [denom]
    · change (graphModulus i : Polynomial K) ≠ 0
      intro h
      have d := modDegree (K:=K) i
      simp [h] at d
  let temp := f.square.transformDiv (pos 0) (pos 1) (pos 2) c.l c.m c.p c.q r t er et det
  have exp (p : Polynomial K) : denom b p*(p^e)^2=p^(2*e+b.toNat) := by
    cases b <;> simp [denom,pow_add,pow_mul,Nat.mul_comm 2 e,mul_comm]
  let g : Frame3 ((graphModulus 0 : Polynomial K)^(2*e+b.toNat))
        ((graphModulus 1)^(2*e+b.toNat)) ((graphModulus 2)^(2*e+b.toNat)) :=
    ⟨r,t,temp.minorA.trans (exp _),temp.minorB.trans (exp _),temp.minorC.trans (exp _)⟩
  have lim := G.bound s b
  have bl (i : Fin 3) : (rowL i).natDegree ≤ 2*(2*e+b.toNat) :=
    boundLift b e i _ _ _ _ _ lim.1 lim.2.1 (getBound fr i) (getBound fs i) (both i).1
  have bm (i : Fin 3) : (rowM i).natDegree ≤ 2*(2*e+b.toNat) :=
    boundLift b e i _ _ _ _ _ lim.2.2.1 lim.2.2.2 (getBound fr i) (getBound fs i) (both i).2
  refine ⟨n,g,⟨bl 0,bl 1,bl 2⟩,⟨bm 0,bm 1,bm 2⟩,?_⟩
  intro i
  refine ⟨u i,k i,l i,?_⟩
  fin_cases i <;> constructor <;> rfl

private theorem all_ready (e : ℕ) : G.Ready e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases h : e=0
    · subst e
      exact G.initial
    · have prev := ih (e/2) (by omega)
      by_cases par : e%2=0
      · convert G.advance prev false using 1
        simp
        omega
      · convert G.advance prev true using 1
        simp
        omega

include G in
theorem exact (e h : ℕ) :
    (∃ t : Row (Polynomial K), t.rel (quarticU^e) (quarticV^e) ∧ t.bounded h ∧ t ≠ ⟨0,0,0⟩)
      ↔ 2*e ≤ h := by
  obtain ⟨_,f,hr,hs,_⟩ := G.all_ready e
  exact original_height e f hr hs h

end QuadGraph
end
end CollatzConjecture.Ray29LinearHeightAlgebra

/- QuarticLinearHeight -/
namespace CollatzConjecture.QuarticLinearHeight

noncomputable section
open Polynomial QuarticBinaryPolynomial QuarticReciprocalData Ray29LinearHeightAlgebra

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
private theorem mod_code (i : Fin 3) :
    maskPoly (X : Polynomial K) (modulus i) = graphModulus i := by
  fin_cases i
  · change val (X : Polynomial K) [false,false,false,false,true] = X^4
    simp only [val, Bool.false_eq_true,ite_false,ite_true,mul_zero,add_zero,
      zero_add,mul_one]
    ring
  · change val (X : Polynomial K) [true,true,true,true,true] = 1+X+X^2+X^3+X^4
    simp only [val,ite_true,mul_zero,add_zero,mul_one]
    ring
  · change val (X : Polynomial K) [true,true,false,false,true] = 1+X+X^4
    simp only [val,Bool.false_eq_true,ite_false,ite_true,mul_zero,add_zero,zero_add,mul_one]
    ring

private def graph : QuadGraph K where
  dir s i := (maskPoly X (directions s i).1, maskPoly X (directions s i).2)
  next s b := (entries s b).dest
  coeff s b := let h := (entries s b).mat
               ⟨maskPoly X h.l,maskPoly X h.m,maskPoly X h.p,maskPoly X h.q⟩
  root0 := by
    change (maskPoly (X : Polynomial K) 1, maskPoly X 1) = (1,1)
    rw [one_code]
  root1 := by
    change (maskPoly (X : Polynomial K) 1, maskPoly X 0) = (1,0)
    rw [one_code,zero_code]
  root2 := by
    change (maskPoly (X : Polynomial K) 0, maskPoly X 1) = (0,1)
    rw [one_code,zero_code]
  bound s b := by
    have h := deg_checked s b
    exact ⟨(code_degree _).trans h.1, (code_degree _).trans h.2.1,
      (code_degree _).trans h.2.2.1, (code_degree _).trans h.2.2.2⟩
  det s b := by
    simpa only [← mod_code] using (determinant (X : Polynomial K) s b)
  localStep s b i := by
    let z := (entries s b).adj i
    refine ⟨maskPoly X z.c,maskPoly X z.t,maskPoly X z.u,?_⟩
    simpa only [← mod_code] using (edge_identity (X : Polynomial K) s b i)

/-- Exact least possible coefficient height of a nonzero linear equation on
the quartic pair over any constant field of characteristic two. -/
theorem exact_height (e h : ℕ) :
    (∃ t : Row (Polynomial K), t.rel (quarticU^e) (quarticV^e) ∧
      t.bounded h ∧ t ≠ ⟨0,0,0⟩) ↔ 2*e ≤ h :=
  (graph (K:=K)).exact e h

/-- Three-polynomial version of the exact least height, with the original affine inputs. -/
theorem linear_height_iff (e h : ℕ) :
    (∃ A B C : Polynomial K,
      A + B * (1+X+X^2+X^3+X^4)^e + C * (1+X^3+X^4)^e = 0 ∧
      A.natDegree ≤ h ∧ B.natDegree ≤ h ∧ C.natDegree ≤ h ∧ (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)) ↔ 2*e ≤ h := by
  rw [← exact_height (K:=K) e h]
  constructor
  · rintro ⟨a,b,c,he,ha,hb,hc,hn⟩
    refine ⟨⟨a,b,c⟩,he,⟨ha,hb,hc⟩,?_⟩
    intro zero
    have za := congrArg Row.a zero
    have zb := congrArg Row.b zero
    have zc := congrArg Row.c zero
    rcases hn with h | h | h
    · exact h za
    · exact h zb
    · exact h zc
  · rintro ⟨⟨a,b,c⟩,he,⟨ha,hb,hc⟩,hn⟩
    refine ⟨a,b,c,he,ha,hb,hc,?_⟩
    by_contra! allzero
    exact hn (by simp [allzero.1,allzero.2.1,allzero.2.2])

end
end CollatzConjecture.QuarticLinearHeight
