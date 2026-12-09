import Mathlib
import Collatz.Community.Ledger.CompleteRunNormalization
import Collatz.Community.Ledger.ConsecutiveRunDeterminant

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.ConsecutiveRunIntervalTheory
section

/-! Sound interval tests and scaling for the existing elementary consecutive-run cuts. GPT-6.1-Sol. -/


/-! Sound rational enclosures for the existing consecutive-run certificate.
These elementary interval facts are used to prove soundness of the concrete
bilinear cuts; they are not a separate research route or growth assumption. -/

namespace CollatzConjecture.ConsecutiveRunInterval

structure I where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

namespace I
def Mem (b : I) (x : ℝ) : Prop := (b.lo:ℝ)≤x ∧ x≤b.hi
def pt (q : ℚ) : I := ⟨q,q⟩
def add (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : I) : I := ⟨-a.hi,-a.lo⟩
def sub (a b : I) : I := add a (neg b)
def mul (a b : I) : I :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def pos (a : I) : I := ⟨max 0 a.lo,max 0 a.hi⟩
def minHull (a b : I) : I := ⟨min a.lo b.lo,min a.hi b.hi⟩

instance : Add I := ⟨add⟩
instance : Neg I := ⟨neg⟩
instance : Sub I := ⟨sub⟩
instance : Mul I := ⟨mul⟩
instance (n : ℕ) : OfNat I n := ⟨pt n⟩

theorem mem_pt (q : ℚ) : (pt q).Mem (q:ℝ) := ⟨le_rfl,le_rfl⟩

theorem mem_add {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (add a b).Mem (x+y) := by
  dsimp [Mem,add] at *
  push_cast
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem mem_neg {a : I} {x : ℝ} (hx : a.Mem x) : (neg a).Mem (-x) := by
  dsimp [Mem,neg] at *
  push_cast
  constructor <;> linarith [hx.1,hx.2]

theorem mem_sub {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (sub a b).Mem (x-y) := by
  simpa only [sub_eq_add_neg,sub] using mem_add hx (mem_neg hy)

private theorem between_mul {a b x : ℝ} (hx : a≤x ∧ x≤b) (y : ℝ) :
    min (a*y) (b*y)≤x*y ∧ x*y ≤ max (a*y) (b*y) := by
  by_cases hy : 0≤y
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans (le_max_right _ _)⟩
  · have hy' : y≤0 := le_of_not_ge hy
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hy'),
      (mul_le_mul_of_nonpos_right hx.1 hy').trans (le_max_left _ _)⟩

theorem product_bounds {a b c d x y : ℝ} (hx : a≤x ∧ x≤b) (hy : c≤y ∧ y≤d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d))≤x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have hxy := between_mul hx y
  have ha : min (a*c) (a*d)≤a*y ∧ a*y ≤ max (a*c) (a*d) := by
    simpa only [mul_comm] using between_mul hy a
  have hb : min (b*c) (b*d)≤b*y ∧ b*y ≤ max (b*c) (b*d) := by
    simpa only [mul_comm] using between_mul hy b
  constructor
  · exact (min_le_min ha.1 hb.1).trans hxy.1
  · exact hxy.2.trans (max_le_max ha.2 hb.2)

theorem mem_mul {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (mul a b).Mem (x*y) := by
  have h := product_bounds hx hy
  simpa only [Mem,mul,Rat.cast_min,Rat.cast_max,Rat.cast_mul] using h

theorem mem_pos {a : I} {x : ℝ} (hx : a.Mem x) : (pos a).Mem (max 0 x) := by
  dsimp [Mem,pos]
  push_cast
  exact ⟨max_le_max le_rfl hx.1,max_le_max le_rfl hx.2⟩

theorem mem_clip {a : I} {x : ℝ} (hx : a.Mem x) (h : 0≤x) : (pos a).Mem x := by
  simpa only [max_eq_right h] using mem_pos hx

theorem mem_min {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (minHull a b).Mem (min x y) := by
  dsimp [Mem,minHull]
  push_cast
  exact ⟨min_le_min hx.1 hy.1,min_le_min hx.2 hy.2⟩

def disjoint (a b : I) : Bool := decide (a.hi<b.lo ∨ b.hi<a.lo)

theorem ne_of_disjoint {a b : I} {x y : ℝ} (hd : disjoint a b=true)
    (hx : a.Mem x) (hy : b.Mem y) : x≠y := by
  have hq : a.hi<b.lo ∨ b.hi<a.lo := of_decide_eq_true hd
  rcases hq with h|h
  · have hr : (a.hi:ℝ)<b.lo := by exact_mod_cast h
    linarith [hx.2,hy.1]
  · have hr : (b.hi:ℝ)<a.lo := by exact_mod_cast h
    linarith [hy.2,hx.1]

end I

structure Point where
  theta : ℝ
  t : ℝ
  a0 : ℝ
  a1 : ℝ
  a2 : ℝ
  h1 : ℝ
  h2 : ℝ
  v0 : ℝ
  v1 : ℝ
  e0 : ℝ
  e1 : ℝ

namespace Point
def u0 (p : Point) : ℝ := 1-p.a0-p.t
def u1 (p : Point) : ℝ := (1-p.a1)*p.h1-p.t
def u2 (p : Point) : ℝ := (1-p.a2)*p.h2-p.t
def s0 (p : Point) : ℝ := 1+(p.theta-1)*p.u0-p.h1+p.theta*p.v0+p.e0
def s1 (p : Point) : ℝ := p.h1+(p.theta-1)*p.u1-p.h2+p.theta*p.v1+p.e1
def m0 (p : Point) : ℝ := p.u0+p.v0
def m1 (p : Point) : ℝ := p.u1+p.v1
def l0 (p : Point) : ℝ := p.u1+p.s0
def l1 (p : Point) : ℝ := p.u2+p.s1
def r2a (p : Point) : ℝ := p.a1*p.h1+p.s0+p.theta*max 0 (p.m1-p.m0)
def r2b (p : Point) : ℝ := p.a0+p.s1+p.theta*max 0 (p.m0-p.m1)
def r3a (p : Point) : ℝ := p.a1*p.h1+p.s1+max 0 (p.l0-p.l1)
def r3b (p : Point) : ℝ := p.a2*p.h2+p.s0+max 0 (p.l1-p.l0)

/-- Exactly the nonnegative counts and adjacent-master consequences.
This contains no proposed growth bound. The equal-L case remains allowed. -/
structure Physical (p : Point) : Prop where
  u0 : 0≤p.u0
  u1 : 0≤p.u1
  u2 : 0≤p.u2
  s0 : 0≤p.s0
  s1 : 0≤p.s1
  necessary : p.l0≠p.l1 →
    min p.l0 p.l1 < max p.r2a p.r2b ∧
      p.theta*min p.m0 p.m1 < max p.r3a p.r3b
end Point

structure Box where
  theta : I
  t : I
  a0 : I
  a1 : I
  a2 : I
  h1 : I
  h2 : I
  nu : I
  e0 : I
  e1 : I

namespace Box
structure Mem (b : Box) (p : Point) : Prop where
  theta : b.theta.Mem p.theta
  t : b.t.Mem p.t
  a0 : b.a0.Mem p.a0
  a1 : b.a1.Mem p.a1
  a2 : b.a2.Mem p.a2
  h1 : b.h1.Mem p.h1
  h2 : b.h2.Mem p.h2
  v0 : b.nu.Mem p.v0
  v1 : b.nu.Mem p.v1
  e0 : b.e0.Mem p.e0
  e1 : b.e1.Mem p.e1

def rawU0 (b : Box) : I := 1-b.a0-b.t
def rawU1 (b : Box) : I := (1-b.a1)*b.h1-b.t
def rawU2 (b : Box) : I := (1-b.a2)*b.h2-b.t
def rawS0 (b : Box) : I := 1+(b.theta-1)*b.rawU0-b.h1+b.theta*b.nu+b.e0
def rawS1 (b : Box) : I := b.h1+(b.theta-1)*b.rawU1-b.h2+b.theta*b.nu+b.e1
def u0 (b : Box) : I := b.rawU0.pos
def u1 (b : Box) : I := b.rawU1.pos
def u2 (b : Box) : I := b.rawU2.pos
def s0 (b : Box) : I := b.rawS0.pos
def s1 (b : Box) : I := b.rawS1.pos
def m0 (b : Box) : I := b.u0+b.nu
def m1 (b : Box) : I := b.u1+b.nu
def l0 (b : Box) : I := b.u1+b.s0
def l1 (b : Box) : I := b.u2+b.s1
def r2a (b : Box) : I := b.a1*b.h1+b.s0+b.theta*(b.m1-b.m0).pos
def r2b (b : Box) : I := b.a0+b.s1+b.theta*(b.m0-b.m1).pos
def r3a (b : Box) : I := b.a1*b.h1+b.s1+(b.l0-b.l1).pos
def r3b (b : Box) : I := b.a2*b.h2+b.s0+(b.l1-b.l0).pos

theorem mem_rawU0 {b : Box} {p : Point} (h : b.Mem p) : b.rawU0.Mem p.u0 := by
  exact I.mem_sub (I.mem_sub (I.mem_pt 1) h.a0) h.t
theorem mem_rawU1 {b : Box} {p : Point} (h : b.Mem p) : b.rawU1.Mem p.u1 := by
  exact I.mem_sub (I.mem_mul (I.mem_sub (I.mem_pt 1) h.a1) h.h1) h.t
theorem mem_rawU2 {b : Box} {p : Point} (h : b.Mem p) : b.rawU2.Mem p.u2 := by
  exact I.mem_sub (I.mem_mul (I.mem_sub (I.mem_pt 1) h.a2) h.h2) h.t
theorem mem_rawS0 {b : Box} {p : Point} (h : b.Mem p) : b.rawS0.Mem p.s0 := by
  exact I.mem_add (I.mem_add (I.mem_sub
    (I.mem_add (I.mem_pt 1) (I.mem_mul (I.mem_sub h.theta (I.mem_pt 1)) (mem_rawU0 h)))
    h.h1) (I.mem_mul h.theta h.v0)) h.e0
theorem mem_rawS1 {b : Box} {p : Point} (h : b.Mem p) : b.rawS1.Mem p.s1 := by
  exact I.mem_add (I.mem_add (I.mem_sub
    (I.mem_add h.h1 (I.mem_mul (I.mem_sub h.theta (I.mem_pt 1)) (mem_rawU1 h)))
    h.h2) (I.mem_mul h.theta h.v1)) h.e1

theorem mem_u0 {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.u0.Mem p.u0 :=
  I.mem_clip (mem_rawU0 h) hp.u0
theorem mem_u1 {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.u1.Mem p.u1 :=
  I.mem_clip (mem_rawU1 h) hp.u1
theorem mem_u2 {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.u2.Mem p.u2 :=
  I.mem_clip (mem_rawU2 h) hp.u2
theorem mem_s0 {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.s0.Mem p.s0 :=
  I.mem_clip (mem_rawS0 h) hp.s0
theorem mem_s1 {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.s1.Mem p.s1 :=
  I.mem_clip (mem_rawS1 h) hp.s1
theorem mem_m0 {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.m0.Mem p.m0 :=
  I.mem_add (mem_u0 h hp) h.v0
theorem mem_m1 {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.m1.Mem p.m1 :=
  I.mem_add (mem_u1 h hp) h.v1
theorem mem_l0 {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.l0.Mem p.l0 :=
  I.mem_add (mem_u1 h hp) (mem_s0 h hp)
theorem mem_l1 {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.l1.Mem p.l1 :=
  I.mem_add (mem_u2 h hp) (mem_s1 h hp)
theorem mem_r2a {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.r2a.Mem p.r2a :=
  I.mem_add (I.mem_add (I.mem_mul h.a1 h.h1) (mem_s0 h hp))
    (I.mem_mul h.theta (I.mem_pos (I.mem_sub (mem_m1 h hp) (mem_m0 h hp))))
theorem mem_r2b {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.r2b.Mem p.r2b :=
  I.mem_add (I.mem_add h.a0 (mem_s1 h hp))
    (I.mem_mul h.theta (I.mem_pos (I.mem_sub (mem_m0 h hp) (mem_m1 h hp))))
theorem mem_r3a {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.r3a.Mem p.r3a :=
  I.mem_add (I.mem_add (I.mem_mul h.a1 h.h1) (mem_s1 h hp))
    (I.mem_pos (I.mem_sub (mem_l0 h hp) (mem_l1 h hp)))
theorem mem_r3b {b : Box} {p : Point} (h : b.Mem p) (hp : p.Physical) : b.r3b.Mem p.r3b :=
  I.mem_add (I.mem_add (I.mem_mul h.a2 h.h2) (mem_s0 h hp))
    (I.mem_pos (I.mem_sub (mem_l1 h hp) (mem_l0 h hp)))

def check2 (b : Box) : Bool := I.disjoint b.l0 b.l1 &&
  decide (max b.r2a.hi b.r2b.hi ≤ min b.l0.lo b.l1.lo)

def check3 (b : Box) : Bool := I.disjoint b.l0 b.l1 &&
  decide (max b.r3a.hi b.r3b.hi≤(b.theta*I.minHull b.m0 b.m1).lo)

theorem check2_sound {b : Box} (hc : b.check2=true) {p : Point}
    (h : b.Mem p) (hp : p.Physical) : False := by
  have hc' : I.disjoint b.l0 b.l1 = true ∧
      decide (max b.r2a.hi b.r2b.hi ≤ min b.l0.lo b.l1.lo) = true := by
    simpa only [check2, Bool.and_eq_true_eq_eq_true_and_eq_true] using hc
  obtain ⟨hd,hq⟩ := hc'
  have hn := I.ne_of_disjoint hd (mem_l0 h hp) (mem_l1 h hp)
  have hlt := (hp.necessary hn).1
  have hb : max b.r2a.hi b.r2b.hi ≤ min b.l0.lo b.l1.lo := of_decide_eq_true hq
  have hr : max (b.r2a.hi:ℝ) b.r2b.hi ≤ min (b.l0.lo:ℝ) b.l1.lo := by exact_mod_cast hb
  have hupper := max_le_max (mem_r2a h hp).2 (mem_r2b h hp).2
  have hlower := min_le_min (mem_l0 h hp).1 (mem_l1 h hp).1
  linarith

theorem check3_sound {b : Box} (hc : b.check3=true) {p : Point}
    (h : b.Mem p) (hp : p.Physical) : False := by
  have hc' : I.disjoint b.l0 b.l1 = true ∧
      decide (max b.r3a.hi b.r3b.hi ≤ (b.theta*I.minHull b.m0 b.m1).lo) = true := by
    simpa only [check3, Bool.and_eq_true_eq_eq_true_and_eq_true] using hc
  obtain ⟨hd,hq⟩ := hc'
  have hn := I.ne_of_disjoint hd (mem_l0 h hp) (mem_l1 h hp)
  have hlt := (hp.necessary hn).2
  have hb : max b.r3a.hi b.r3b.hi≤(b.theta*I.minHull b.m0 b.m1).lo := of_decide_eq_true hq
  have hr : max (b.r3a.hi:ℝ) b.r3b.hi≤((b.theta*I.minHull b.m0 b.m1).lo:ℝ) :=
    by exact_mod_cast hb
  have hupper := max_le_max (mem_r3a h hp).2 (mem_r3b h hp).2
  have hlower := (I.mem_mul h.theta (I.mem_min (mem_m0 h hp) (mem_m1 h hp))).1
  exact (not_lt_of_ge (hupper.trans (hr.trans hlower))) hlt

end Box

#print axioms Box.check2_sound
#print axioms Box.check3_sound
end CollatzConjecture.ConsecutiveRunInterval


/-! Scaling the unnormalized adjacent-run inequalities into the exact point
coordinates used by the finite checker. -/
namespace CollatzConjecture.ConsecutiveRunInterval

private theorem cast_sub_max (a b : ℕ) :
    ((a-b:ℕ):ℝ) = max 0 ((a:ℝ)-b) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h]
    exact (max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))).symm
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact (max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))).symm

private theorem scaled_positive_part (a b : ℕ) (H : ℝ) (hH : 0<H) :
    max 0 ((a:ℝ)/H-(b:ℝ)/H) = ((a-b:ℕ):ℝ)/H := by
  rw [cast_sub_max, ←sub_div, ←max_div_div_right hH.le]
  simp only [zero_div]

/-- Raw integer-exponent bounds imply precisely the normalized necessary
conditions used by both sound interval tests. Every normalization is an
explicit equality, not a growth premise. -/
theorem Point.necessary_of_scaled (p : Point) (H A0 A1 A2 : ℝ)
    (M0 M1 L0 L1 S0 S1 : ℕ) (hH : 0<H)
    (hm0 : p.m0=(M0:ℝ)/H) (hm1 : p.m1=(M1:ℝ)/H)
    (hl0 : p.l0=(L0:ℝ)/H) (hl1 : p.l1=(L1:ℝ)/H)
    (hs0 : p.s0=(S0:ℝ)/H) (hs1 : p.s1=(S1:ℝ)/H)
    (ha0 : p.a0=A0/H) (ha1 : p.a1*p.h1=A1/H)
    (ha2 : p.a2*p.h2=A2/H)
    (raw : L0≠L1 →
      ((min L0 L1:ℕ):ℝ) < max
        (A1+(S0:ℝ)+p.theta*((M1-M0:ℕ):ℝ))
        (A0+(S1:ℝ)+p.theta*((M0-M1:ℕ):ℝ)) ∧
      p.theta*((min M0 M1:ℕ):ℝ) < max
        (A1+(S1:ℝ)+((L0-L1:ℕ):ℝ))
        (A2+(S0:ℝ)+((L1-L0:ℕ):ℝ))) :
    p.l0≠p.l1 →
      min p.l0 p.l1 < max p.r2a p.r2b ∧
      p.theta*min p.m0 p.m1 < max p.r3a p.r3b := by
  intro hn
  have hne : L0≠L1 := by
    intro he
    apply hn
    rw [hl0,hl1,he]
  obtain ⟨h2,h3⟩ := raw hne
  have hr2a : p.r2a=(A1+(S0:ℝ)+p.theta*((M1-M0:ℕ):ℝ))/H := by
    dsimp only [Point.r2a]
    rw [ha1,hs0,hm1,hm0,scaled_positive_part M1 M0 H hH]
    ring
  have hr2b : p.r2b=(A0+(S1:ℝ)+p.theta*((M0-M1:ℕ):ℝ))/H := by
    dsimp only [Point.r2b]
    rw [ha0,hs1,hm0,hm1,scaled_positive_part M0 M1 H hH]
    ring
  have hr3a : p.r3a=(A1+(S1:ℝ)+((L0-L1:ℕ):ℝ))/H := by
    dsimp only [Point.r3a]
    rw [ha1,hs1,hl0,hl1,scaled_positive_part L0 L1 H hH]
    ring
  have hr3b : p.r3b=(A2+(S0:ℝ)+((L1-L0:ℕ):ℝ))/H := by
    dsimp only [Point.r3b]
    rw [ha2,hs0,hl1,hl0,scaled_positive_part L1 L0 H hH]
    ring
  constructor
  · rw [hl0,hl1,hr2a,hr2b,min_div_div_right hH.le,max_div_div_right hH.le]
    simpa only [Nat.cast_min] using div_lt_div_of_pos_right h2 hH
  · rw [hm0,hm1,hr3a,hr3b,min_div_div_right hH.le,max_div_div_right hH.le,
      ←mul_div_assoc]
    simpa only [Nat.cast_min] using div_lt_div_of_pos_right h3 hH

#print axioms Point.necessary_of_scaled
end CollatzConjecture.ConsecutiveRunInterval


/-! Concrete cuts from the frozen elementary 29-bin resource.
All decisions below are reduced by Lean's kernel. -/
namespace CollatzConjecture.ConsecutiveRunInterval

def elementaryBox (a0 a0' a1 a1' a2 a2' c : ℕ) : Box :=
  let w0 : ℚ := (20000+117*(100-a0))/20000
  let w1 : ℚ := (20000+117*(100-a1))/20000
  { theta := ⟨19/12,317/200⟩
    t := ⟨0,1/20000⟩
    a0 := ⟨(a0:ℚ)/100,(a0':ℚ)/100⟩
    a1 := ⟨(a1:ℚ)/100,(a1':ℚ)/100⟩
    a2 := ⟨(a2:ℚ)/100,(a2':ℚ)/100⟩
    h1 := ⟨((c:ℚ)/40000)/w1,w0⟩
    h2 := ⟨(c:ℚ)/40000,w0*w1⟩
    nu := ⟨0,93/20000⟩
    e0 := ⟨0,(317/200)/2^40⟩
    e1 := ⟨0,(317/200)^2/2^40⟩ }

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem cut_two_000 : (elementaryBox 0 2 0 2 0 2 84100).check2 = true := by
  decide +kernel

theorem cut_three_0024 : (elementaryBox 0 2 0 2 52 58 96100).check3 = true := by
  decide +kernel

theorem exclude_two_000 (p : Point) (hp : p.Physical) :
    ¬(elementaryBox 0 2 0 2 0 2 84100).Mem p := by
  intro h
  exact Box.check2_sound cut_two_000 h hp

theorem exclude_three_0024 (p : Point) (hp : p.Physical) :
    ¬(elementaryBox 0 2 0 2 52 58 96100).Mem p := by
  intro h
  exact Box.check3_sound cut_three_0024 h hp

#print axioms exclude_two_000
#print axioms exclude_three_0024
end CollatzConjecture.ConsecutiveRunInterval

namespace CollatzConjecture.ConsecutiveRunInterval

structure CertifiedElementaryCut where
  a0 : ℕ
  a0' : ℕ
  a1 : ℕ
  a1' : ℕ
  a2 : ℕ
  a2' : ℕ
  c : ℕ
  two : Bool
  pass : (if two then (elementaryBox a0 a0' a1 a1' a2 a2' c).check2
    else (elementaryBox a0 a0' a1 a1' a2 a2' c).check3) = true

def CertifiedElementaryCut.box (c : CertifiedElementaryCut) : Box :=
  elementaryBox c.a0 c.a0' c.a1 c.a1' c.a2 c.a2' c.c

theorem CertifiedElementaryCut.excludes (c : CertifiedElementaryCut)
    (p : Point) (hp : p.Physical) : ¬c.box.Mem p := by
  intro h
  have ht := c.pass
  cases he : c.two with
  | false => simp only [he, Bool.false_eq_true, ite_false] at ht
             exact Box.check3_sound ht h hp
  | true => simp only [he, ite_true] at ht
            exact Box.check2_sound ht h hp

end CollatzConjecture.ConsecutiveRunInterval



end
-- END Collatz.Community.Ledger.ConsecutiveRunIntervalTheory

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.ActualConsecutiveRunPoint
section

/-! Actual coordinates for the maintained adjacent-run interval checker.
The normalization, integer masters and raw determinant results retain their
authors' credit. This client supplies exact coordinate and domain premises.
No Growth estimate, period cap or unproved master is assumed. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace CollatzConjecture.ActualConsecutiveRunPoint
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open CompleteRunNormalization ConsecutiveRunInterval

def growth (a : ℝ) : ℝ := 1+(117/200)*(1-a)

theorem theta_enclosure : (19/12 : ℝ) ≤ theta ∧ theta ≤ 317/200 := by
  have h := HercherFloor.delta_bounds
  change (deltaLo : ℝ) ≤ theta ∧ theta ≤ (deltaHi : ℝ) at h
  norm_num [deltaLo,deltaHi] at h
  constructor <;> linarith [h.1,h.2]

variable (w : List ℕ) [NeZero (heavy w).card]

def alpha (s : Fin (heavy w).card) (i : ℕ) : ℝ :=
  Real.logb 2 (cofactor w (phase w s i) : ℝ)/height w s i

def actualPoint (s : Fin (heavy w).card) (b j k : ℕ) : Point :=
  { theta := theta
    t := 1/height w s b
    a0 := alpha w s b
    a1 := alpha w s j
    a2 := alpha w s k
    h1 := height w s j/height w s b
    h2 := height w s k/height w s b
    v0 := ((j-b : ℕ) : ℝ)/height w s b
    v1 := ((k-j : ℕ) : ℝ)/height w s b
    e0 := normalizedError (height w s b) (descentNodes w s b)
      (descentValuations w s b) (j-b)
    e1 := normalizedError (height w s b) (descentNodes w s j)
      (descentValuations w s j) (k-j) }

variable (ha : ∀ a∈w,0 < a) (hd : 0 < cycleDenominator w)
  (hi : (cycleRoot w).den=1)
include ha hd hi

theorem height_pos (s : Fin (heavy w).card) (i : ℕ) : 0 < height w s i := by
  have h := SingleContraction.source_height_ge_one w ha hd hi (phase w s i)
  change 1 ≤ height w s i at h
  linarith

theorem alpha_bounds (s : Fin (heavy w).card) (i : ℕ) :
    0 ≤ alpha w s i ∧ alpha w s i ≤ 1 := by
  have h := SingleContraction.actual_parameter_bounds w ha hd hi (phase w s i)
  exact ⟨h.1,h.2.1⟩

/-- Direct peak/descent bound avoids a hidden global endpoint-floor premise. -/
theorem edge_growth (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j) :
    height w s j/height w s b ≤ growth (alpha w s b) := by
  have hH := height_pos w ha hd hi s b
  have hmono := target_le_source (descentNodes w s b) (descentValuations w s b)
    (j-b) (edge_descends w ha hd hi s he)
  rw [edge_terminal w s he] at hmono
  have hclock := clock_mono hmono
  simp only [descentNodes,ite_true] at hclock
  change height w s j ≤ SingleContraction.peakHeight w (phase w s b) at hclock
  have hpeak := SingleContraction.peak_height_identity w ha hd hi (phase w s b)
  have hu := SingleContraction.normalized_ascent_identity w ha hd hi (phase w s b)
  have hp := SingleContraction.actual_parameter_bounds w ha hd hi (phase w s b)
  change ((rise w s b : ℝ)-1)/height w s b=1-alpha w s b-1/height w s b at hu
  have hu0 : 0 ≤ ((rise w s b : ℝ)-1)/height w s b := hp.2.2.1
  have huhi : ((rise w s b : ℝ)-1)/height w s b ≤ 1-alpha w s b := by
    rw [hu]
    have ht : 0 ≤ 1/height w s b := by positivity
    linarith
  have hq := div_le_div_of_nonneg_right hclock hH.le
  have hpeq : SingleContraction.peakHeight w (phase w s b)/height w s b=
      1+(theta-1)*(((rise w s b : ℝ)-1)/height w s b) := by
    rw [hpeak]
    change (height w s b+(theta-1)*((rise w s b : ℝ)-1))/height w s b= _
    field_simp
  rw [hpeq] at hq
  have ht := mul_le_mul_of_nonneg_right (sub_le_sub_right theta_enclosure.2 1) hu0
  have hm := mul_le_mul_of_nonneg_left huhi (by norm_num : (0 : ℝ) ≤ 117/200)
  unfold growth
  linarith only [hq,ht,hm]

theorem actual_u0 (s : Fin (heavy w).card) (b j k : ℕ) :
    (actualPoint w s b j k).u0=((rise w s b-1 : ℕ) : ℝ)/height w s b := by
  have h := SingleContraction.normalized_ascent_identity w ha hd hi (phase w s b)
  rw [Nat.cast_sub (show 1 ≤ rise w s b from rise_pos w s b),Nat.cast_one]
  exact h.symm

theorem actual_u1 (s : Fin (heavy w).card) (b j k : ℕ) :
    (actualPoint w s b j k).u1=((rise w s j-1 : ℕ) : ℝ)/height w s b := by
  have hH := height_pos w ha hd hi s b
  have hJ := height_pos w ha hd hi s j
  have hid := rise_cofactor_identity w ha hd hi s j
  rw [Nat.cast_sub (show 1 ≤ rise w s j from rise_pos w s j),Nat.cast_one]
  dsimp only [Point.u1,actualPoint,alpha]
  field_simp [hH.ne',hJ.ne']
  nlinarith only [hid]

theorem actual_u2 (s : Fin (heavy w).card) (b j k : ℕ) :
    (actualPoint w s b j k).u2=((rise w s k-1 : ℕ) : ℝ)/height w s b := by
  have hH := height_pos w ha hd hi s b
  have hK := height_pos w ha hd hi s k
  have hid := rise_cofactor_identity w ha hd hi s k
  rw [Nat.cast_sub (show 1 ≤ rise w s k from rise_pos w s k),Nat.cast_one]
  dsimp only [Point.u2,actualPoint,alpha]
  field_simp [hH.ne',hK.ne']
  nlinarith only [hid]

theorem edge_excess_identity (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j) :
    excess (descentNodes w s b) (descentValuations w s b) (j-b)=
      (descentSum w s b (j-b) : ℝ)-theta*((j-b : ℕ) : ℝ)-height w s b-
        (theta-1)*((rise w s b-1 : ℕ) : ℝ)+height w s j := by
  unfold excess
  rw [edge_terminal w s he]
  simp only [descentNodes,ite_true]
  have hpeak := SingleContraction.peak_height_identity w ha hd hi (phase w s b)
  have hcast : ((rise w s b-1 : ℕ) : ℝ)=(rise w s b : ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ rise w s b from rise_pos w s b),Nat.cast_one]
  rw [hcast]
  change (descentSum w s b (j-b) : ℝ)-theta*((j-b : ℕ) : ℝ)-
    SingleContraction.peakHeight w (phase w s b)+height w s j= _
  rw [hpeak]
  dsimp only [height,rise,theta]
  ring

theorem actual_s0 (s : Fin (heavy w).card) {b j : ℕ} (k : ℕ) (he : edge w s b j) :
    (actualPoint w s b j k).s0=(descentSum w s b (j-b) : ℝ)/height w s b := by
  have hH := height_pos w ha hd hi s b
  have heq := edge_excess_identity w ha hd hi s he
  unfold Point.s0
  rw [actual_u0 w ha hd hi]
  dsimp only [actualPoint,normalizedError]
  rw [heq]
  field_simp
  ring

theorem actual_s1 (s : Fin (heavy w).card) (b : ℕ) {j k : ℕ} (he : edge w s j k) :
    (actualPoint w s b j k).s1=(descentSum w s j (k-j) : ℝ)/height w s b := by
  have hH := height_pos w ha hd hi s b
  have heq := edge_excess_identity w ha hd hi s he
  unfold Point.s1
  rw [actual_u1 w ha hd hi]
  dsimp only [actualPoint,normalizedError]
  rw [heq]
  field_simp
  ring

theorem actual_nonnegative (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k) :
    0 ≤ (actualPoint w s b j k).u0 ∧ 0 ≤ (actualPoint w s b j k).u1 ∧
    0 ≤ (actualPoint w s b j k).u2 ∧ 0 ≤ (actualPoint w s b j k).s0 ∧
    0 ≤ (actualPoint w s b j k).s1 := by
  rw [actual_u0 w ha hd hi,actual_u1 w ha hd hi,actual_u2 w ha hd hi,
    actual_s0 w ha hd hi s k he0,actual_s1 w ha hd hi s b he1]
  have hH := height_pos w ha hd hi s b
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem actual_m0 (s : Fin (heavy w).card) (b j k : ℕ) :
    (actualPoint w s b j k).m0=(((rise w s b-1)+(j-b) : ℕ) : ℝ)/height w s b := by
  rw [Point.m0,actual_u0 w ha hd hi]
  simp only [actualPoint,Nat.cast_add,add_div]

theorem actual_m1 (s : Fin (heavy w).card) (b j k : ℕ) :
    (actualPoint w s b j k).m1=(((rise w s j-1)+(k-j) : ℕ) : ℝ)/height w s b := by
  rw [Point.m1,actual_u1 w ha hd hi]
  simp only [actualPoint,Nat.cast_add,add_div]

theorem actual_l0 (s : Fin (heavy w).card) {b j : ℕ} (k : ℕ) (he : edge w s b j) :
    (actualPoint w s b j k).l0=
      (((rise w s j-1)+descentSum w s b (j-b) : ℕ) : ℝ)/height w s b := by
  rw [Point.l0,actual_u1 w ha hd hi,actual_s0 w ha hd hi s k he,Nat.cast_add,add_div]

theorem actual_l1 (s : Fin (heavy w).card) (b : ℕ) {j k : ℕ} (he : edge w s j k) :
    (actualPoint w s b j k).l1=
      (((rise w s k-1)+descentSum w s j (k-j) : ℕ) : ℝ)/height w s b := by
  rw [Point.l1,actual_u2 w ha hd hi,actual_s1 w ha hd hi s b he,Nat.cast_add,add_div]

theorem actual_a1h1 (s : Fin (heavy w).card) (b j k : ℕ) :
    (actualPoint w s b j k).a1*(actualPoint w s b j k).h1=
      Real.logb 2 (cofactor w (phase w s j) : ℝ)/height w s b := by
  have hJ := height_pos w ha hd hi s j
  dsimp only [actualPoint,alpha]
  field_simp

theorem actual_a2h2 (s : Fin (heavy w).card) (b j k : ℕ) :
    (actualPoint w s b j k).a2*(actualPoint w s b j k).h2=
      Real.logb 2 (cofactor w (phase w s k) : ℝ)/height w s b := by
  have hK := height_pos w ha hd hi s k
  dsimp only [actualPoint,alpha]
  field_simp

/-- Both errors use the SAME initial height. The generic composed-error
bound is actually stronger than either scaled finite-checker allowance. -/
theorem actual_error_bounds (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (hj : 43 ≤ height w s j) (hk : 43 ≤ height w s k) :
    0 ≤ (actualPoint w s b j k).e0 ∧ (actualPoint w s b j k).e0 < 1/(2 : ℝ)^40 ∧
    0 ≤ (actualPoint w s b j k).e1 ∧ (actualPoint w s b j k).e1 < 1/(2 : ℝ)^40 := by
  have hH : 1 ≤ height w s b := SingleContraction.source_height_ge_one w ha hd hi _
  have hf0 : 2^42 ≤ descentNodes w s b (j-b) := by
    rw [edge_terminal w s he0]
    exact floor_of_clock hj
  have hf1 : 2^42 ≤ descentNodes w s j (k-j) := by
    rw [edge_terminal w s he1]
    exact floor_of_clock hk
  have h0 := error_dyadic_box (descentNodes w s b) (descentValuations w s b) (j-b)
    (edge_descends w ha hd hi s he0) (Nat.sub_pos_of_lt he0.1) hf0 hH
  have h1 := error_dyadic_box (descentNodes w s j) (descentValuations w s j) (k-j)
    (edge_descends w ha hd hi s he1) (Nat.sub_pos_of_lt he1.1) hf1 hH
  exact ⟨h0.1,h0.2,h1.1,h1.2⟩

theorem actual_pair_growth (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k) :
    (actualPoint w s b j k).h1 ≤ growth (actualPoint w s b j k).a0 ∧
    (actualPoint w s b j k).h2 ≤
      (actualPoint w s b j k).h1*growth (actualPoint w s b j k).a1 := by
  have hH := height_pos w ha hd hi s b
  have hJ := height_pos w ha hd hi s j
  have h0 := edge_growth w ha hd hi s he0
  have h1 := edge_growth w ha hd hi s he1
  refine ⟨h0,?_⟩
  have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hJ.le hH.le)
  have heq : (height w s j/height w s b)*(height w s k/height w s j)=
      height w s k/height w s b := by field_simp
  rw [heq] at hmul
  exact hmul

omit ha hd hi in
theorem growth_bounds {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) :
    1 ≤ growth a ∧ growth a ≤ 317/200 := by
  unfold growth
  constructor <;> linarith [ha.1,ha.2]

/-- Real domain supplied to the finite rational boxes. The descent counts
are bounded independently; a true-run cap is NEVER substituted for heavy.card. -/
structure Domain (p : Point) (Hmin : ℝ) (cap : ℕ) : Prop where
  theta : 19/12 ≤ p.theta ∧ p.theta ≤ 317/200
  t : 0 ≤ p.t ∧ p.t ≤ 1/Hmin
  a0 : 0 ≤ p.a0 ∧ p.a0 ≤ 1
  a1 : 0 ≤ p.a1 ∧ p.a1 ≤ 1
  a2 : 0 ≤ p.a2 ∧ p.a2 ≤ 1
  h1 : 0 ≤ p.h1 ∧ p.h1 ≤ 317/200
  h2 : 0 ≤ p.h2 ∧ p.h2 ≤ (317/200)^2
  v0 : 0 ≤ p.v0 ∧ p.v0 ≤ (cap : ℝ)/Hmin
  v1 : 0 ≤ p.v1 ∧ p.v1 ≤ (cap : ℝ)/Hmin
  e0 : 0 ≤ p.e0 ∧ p.e0 ≤ (317/200)/(2 : ℝ)^40
  e1 : 0 ≤ p.e1 ∧ p.e1 ≤ (317/200)^2/(2 : ℝ)^40

theorem actual_domain (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (Hmin : ℝ) (hH : 43 ≤ Hmin) (hb : Hmin ≤ height w s b)
    (hj : Hmin ≤ height w s j) (hk : Hmin ≤ height w s k)
    (cap : ℕ) (hcap : (heavy w).card ≤ cap) :
    Domain (actualPoint w s b j k) Hmin cap := by
  have hHp : 0 < Hmin := by linarith
  have h0 := height_pos w ha hd hi s b
  have h1 := height_pos w ha hd hi s j
  have h2 := height_pos w ha hd hi s k
  have ha0 := alpha_bounds w ha hd hi s b
  have ha1 := alpha_bounds w ha hd hi s j
  have ha2 := alpha_bounds w ha hd hi s k
  have hg := actual_pair_growth w ha hd hi s he0 he1
  have hc0 : ((j-b : ℕ) : ℝ) ≤ cap := by
    exact_mod_cast (edge_length_le_heavy w s he0).trans hcap
  have hc1 : ((k-j : ℕ) : ℝ) ≤ cap := by
    exact_mod_cast (edge_length_le_heavy w s he1).trans hcap
  have he := actual_error_bounds w ha hd hi s he0 he1 (hH.trans hj) (hH.trans hk)
  refine ⟨theta_enclosure,⟨by dsimp only [actualPoint];positivity,
      one_div_le_one_div_of_le hHp hb⟩,ha0,ha1,ha2,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨div_nonneg h1.le h0.le,hg.1.trans (growth_bounds ha0).2⟩
  · refine ⟨div_nonneg h2.le h0.le,hg.2.trans ?_⟩
    have hg0 : (actualPoint w s b j k).h1 ≤ 317/200 := hg.1.trans (growth_bounds ha0).2
    have hg1 : growth (actualPoint w s b j k).a1 ≤ 317/200 := (growth_bounds ha1).2
    have hh := mul_le_mul hg0 hg1 (le_trans (by norm_num) (growth_bounds ha1).1)
      (by norm_num : (0 : ℝ) ≤ 317/200)
    nlinarith only [hh]
  · exact ⟨by dsimp only [actualPoint];positivity,
      (div_le_div_of_nonneg_right hc0 h0.le).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg cap) hHp hb)⟩
  · exact ⟨by dsimp only [actualPoint];positivity,
      (div_le_div_of_nonneg_right hc1 h0.le).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg cap) hHp hb)⟩
  · exact ⟨he.1,he.2.1.le.trans (by norm_num)⟩
  · exact ⟨he.2.2.1,he.2.2.2.le.trans (by norm_num)⟩

omit ha hd hi in
theorem growth_antitone {a b : ℝ} (h : a ≤ b) : growth b ≤ growth a := by
  unfold growth;linarith

omit ha hd hi in
/-- Exact consumer for the maintained elementary cut boxes. The only
additional geometric premise is the target growth being tested by a cut. -/
theorem mem_elementaryBox_of_domain (p : Point) (hd : Domain p 20000 93)
    (hg0 : p.h1 ≤ growth p.a0) (hg1 : p.h2 ≤ p.h1*growth p.a1)
    (a0 a0' a1 a1' a2 a2' c : ℕ)
    (hb0 : (a0 : ℝ)/100 ≤ p.a0 ∧ p.a0 ≤ (a0' : ℝ)/100)
    (hb1 : (a1 : ℝ)/100 ≤ p.a1 ∧ p.a1 ≤ (a1' : ℝ)/100)
    (hb2 : (a2 : ℝ)/100 ≤ p.a2 ∧ p.a2 ≤ (a2' : ℝ)/100)
    (htarget : (c : ℝ)/40000 ≤ p.h2) :
    (elementaryBox a0 a0' a1 a1' a2 a2' c).Mem p := by
  let w0 : ℝ := growth ((a0 : ℝ)/100)
  let w1 : ℝ := growth ((a1 : ℝ)/100)
  have hw0 : growth p.a0 ≤ w0 := growth_antitone hb0.1
  have hw1 : growth p.a1 ≤ w1 := growth_antitone hb1.1
  have hw1p : 0 < w1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((growth_bounds hd.a1).1.trans hw1)
  have hh1 : p.h1 ≤ w0 := hg0.trans hw0
  have hh2 : p.h2 ≤ p.h1*w1 := hg1.trans
    (mul_le_mul_of_nonneg_left hw1 hd.h1.1)
  have hlo1 : (c : ℝ)/40000/w1 ≤ p.h1 := (div_le_iff₀ hw1p).mpr
    (by simpa only [mul_comm] using htarget.trans hh2)
  have hhi2 : p.h2 ≤ w0*w1 := hh2.trans (mul_le_mul_of_nonneg_right hh1 hw1p.le)
  have weq0 : (((20000+117*(100-(a0 : ℚ)))/20000 : ℚ) : ℝ)=w0 := by
    dsimp only [w0,growth];push_cast;ring
  have weq1 : (((20000+117*(100-(a1 : ℚ)))/20000 : ℚ) : ℝ)=w1 := by
    dsimp only [w1,growth];push_cast;ring
  push_cast at weq0 weq1
  constructor
  · simpa [elementaryBox,I.Mem] using hd.theta
  · simpa [elementaryBox,I.Mem] using hd.t
  · simpa [elementaryBox,I.Mem] using hb0
  · simpa [elementaryBox,I.Mem] using hb1
  · simpa [elementaryBox,I.Mem] using hb2
  · dsimp only [elementaryBox,I.Mem]
    push_cast
    rw [weq1,weq0]
    exact ⟨hlo1,hh1⟩
  · dsimp only [elementaryBox,I.Mem]
    push_cast
    rw [weq0,weq1]
    exact ⟨htarget,hhi2⟩
  · simpa [elementaryBox,I.Mem] using hd.v0
  · simpa [elementaryBox,I.Mem] using hd.v1
  · simpa [elementaryBox,I.Mem] using hd.e0
  · simpa [elementaryBox,I.Mem] using hd.e1

/-- Direct actual-cycle input to every maintained certified elementary cut.
Raw determinant soundness/Physical remains the separate exporter's theorem. -/
theorem actual_elementary_mem (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (hb : 20000 ≤ height w s b) (hj : 20000 ≤ height w s j)
    (hk : 20000 ≤ height w s k) (hcap : (heavy w).card ≤ 93)
    (a0 a0' a1 a1' a2 a2' c : ℕ)
    (hb0 : (a0 : ℝ)/100 ≤ (actualPoint w s b j k).a0 ∧
      (actualPoint w s b j k).a0 ≤ (a0' : ℝ)/100)
    (hb1 : (a1 : ℝ)/100 ≤ (actualPoint w s b j k).a1 ∧
      (actualPoint w s b j k).a1 ≤ (a1' : ℝ)/100)
    (hb2 : (a2 : ℝ)/100 ≤ (actualPoint w s b j k).a2 ∧
      (actualPoint w s b j k).a2 ≤ (a2' : ℝ)/100)
    (htarget : (c : ℝ)/40000 ≤ (actualPoint w s b j k).h2) :
    (elementaryBox a0 a0' a1 a1' a2 a2' c).Mem (actualPoint w s b j k) := by
  have hdomain := actual_domain w ha hd hi s he0 he1 20000 (by norm_num) hb hj hk 93 hcap
  have hg := actual_pair_growth w ha hd hi s he0 he1
  exact mem_elementaryBox_of_domain _ hdomain hg.1 hg.2 _ _ _ _ _ _ _ hb0 hb1 hb2 htarget

#print axioms edge_growth
#print axioms actual_s0
#print axioms actual_s1
#print axioms actual_nonnegative
#print axioms actual_domain
#print axioms actual_elementary_mem
end CollatzConjecture.ActualConsecutiveRunPoint

end
-- END Collatz.Community.Ledger.ActualConsecutiveRunPoint

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.FastEndpointDeterminant
section

/-!
Endpoint separation removes the equal-binary-exponent exception for rapidly
increasing consecutive troughs. Builds on the complete-run normalization and
consecutive-master determinant authors' original proofs, preserving credit.
No prime-distribution, Growth, or cycle-count hypothesis occurs here.
GPT-6.1-Sol.
-/
namespace CollatzConjecture.FastEndpointDeterminant
open CompleteRunNormalization
noncomputable section
set_option maxHeartbeats 2000000

/-- A nonempty descent has a uniform gap between its binary and ternary powers. -/
theorem powers_separated (n : ℕ) (hn : 0<n) :
    4*(3:ℕ)^n ≤ 3*4^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hp : (3:ℕ)^k≤4^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  simp only [pow_succ]
  nlinarith

/-- Pure scalar form, prior to any logarithm or cofactor normalization. -/
theorem ratio_offset_bounds {A B C P Q : ℝ}
    (_hA : 0<A) (hB : 0<B) (hP : 0≤P) (hQ : 1<Q)
    (hgap : 4*B≤3*A) (hC : 0≤C) (hCB : B+C≤A)
    (heq : A*Q=B*P+C) :
    1/(4*(Q+1)) ≤ A*(Q+1)/(B*(P+1))-1 ∧
      A*(Q+1)/(B*(P+1))-1 < 2/(Q-1) := by
  have hd : 0<B*(P+1) := mul_pos hB (by linarith)
  have hq : 0<Q-1 := by linarith
  have hq1 : 0<Q+1 := by linarith
  have hid : A*(Q+1)/(B*(P+1))-1=(A-B+C)/(B*(P+1)) := by
    apply (div_sub_one (ne_of_gt hd)).trans
    congr 1
    linarith
  rw [hid]
  have hnlo : 0≤4*(A-B+C)-A := by linarith
  have hnhi : 0<2*A-(A-B+C) := by linarith
  constructor
  · apply (div_le_div_iff₀ (by positivity : 0<4*(Q+1)) hd).mpr
    nlinarith [mul_nonneg hnlo hq1.le]
  · apply (div_lt_div_iff₀ hd hq).mpr
    nlinarith [mul_pos hnhi hq]

/-- Quantitative error bounds derived directly from actual integer steps. -/
theorem actual_ratio_offset_bounds (x e : ℕ → ℕ) (n : ℕ)
    (h : Descends x e n) (hn : 0<n) (hQ : 2≤x n) :
    1/(4*((x n:ℝ)+1)) ≤ descentRatio x e n-1 ∧
      descentRatio x e n-1 < 2/((x n:ℝ)-1) := by
  have hv := valuation_lower e n (fun k hk => (h k hk).1)
  have hp : (4:ℕ)^n≤2^valuationSum e n := by
    calc
      _ = (2:ℕ)^(2*n) := by rw [pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  have hg : 4*(3:ℕ)^n≤3*2^valuationSum e n :=
    (powers_separated n hn).trans (Nat.mul_le_mul_left 3 hp)
  have hgR : (4:ℝ)*3^n≤3*2^valuationSum e n := by exact_mod_cast hg
  have hb : (3:ℝ)^n+(intercept e n:ℝ)≤2^valuationSum e n := by
    exact_mod_cast intercept_bound e n (fun k hk => (h k hk).1)
  have he : (2:ℝ)^valuationSum e n*(x n:ℝ)=
      (3:ℝ)^n*(x 0:ℝ)+(intercept e n:ℝ) := by
    exact_mod_cast composed x e n h
  exact ratio_offset_bounds (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hQ) hgR (by positivity) hb he

theorem ratios_separated {Q1 Q2 R0 R1 : ℝ}
    (hQ1 : 1<Q1) (_hQ2 : 1<Q2) (hsep : 16*(Q1+1)≤Q2+1)
    (h0 : 1/(4*(Q1+1))≤R0-1) (h1 : R1-1<2/(Q2-1)) : R1<R0 := by
  have hd : 8*(Q1+1)≤Q2-1 := by linarith
  have hb : 2/(Q2-1)≤1/(4*(Q1+1)) := by
    apply (div_le_div_iff₀ (by linarith : 0<Q2-1) (by positivity : 0<4*(Q1+1))).mpr
    linarith
  linarith

/-- No relationship between the lengths or valuations of the two runs is assumed. -/
theorem actual_ratios_separated (x0 e0 x1 e1 : ℕ → ℕ) (n0 n1 : ℕ)
    (h0 : Descends x0 e0 n0) (h1 : Descends x1 e1 n1)
    (hn0 : 0<n0) (hn1 : 0<n1) (hQ0 : 2≤x0 n0) (hQ1 : 2≤x1 n1)
    (hsep : 16*(x0 n0+1)≤x1 n1+1) :
    descentRatio x1 e1 n1 < descentRatio x0 e0 n0 := by
  exact ratios_separated (by exact_mod_cast hQ0) (by exact_mod_cast hQ1)
    (by exact_mod_cast hsep)
    (actual_ratio_offset_bounds x0 e0 n0 h0 hn0 hQ0).1
    (actual_ratio_offset_bounds x1 e1 n1 h1 hn1 hQ1).2

/-- The actual descent ratio equals the master ratio; no offset is supplied. -/
theorem ratio_eq_master (x e : ℕ → ℕ) (n u u' a b : ℕ)
    (hp : x 0+1=2*3^u*a) (hy : x n+1=2^(u'+1)*b) :
    descentRatio x e n =
      (b:ℝ)*2^(u'+valuationSum e n)/((a:ℝ)*3^(u+n)) := by
  have hpr : (x 0:ℝ)+1=2*3^u*a := by exact_mod_cast hp
  have hyr : (x n:ℝ)+1=2^(u'+1)*b := by exact_mod_cast hy
  unfold descentRatio
  rw [hpr,hyr]
  simp only [pow_add,pow_one]
  ring

/-- Positivity comes from the ordered errors, including when the L's agree. -/
theorem aligned_determinant_positive {a0 a1 c0 c1 : ℤ} {M0 M1 : ℕ}
    (ha0 : 0<a0) (ha1 : 0<a1)
    (h : (c1:ℝ)/((a1:ℝ)*3^M1)<(c0:ℝ)/((a0:ℝ)*3^M0)) :
    0<a1*c0*3^(M1-M0)-a0*c1*3^(M0-M1) := by
  have pa0 : 0<(a0:ℝ) := by exact_mod_cast ha0
  have pa1 : 0<(a1:ℝ) := by exact_mod_cast ha1
  have hcross := (div_lt_div_iff₀ (by positivity : 0<(a1:ℝ)*3^M1)
      (by positivity : 0<(a0:ℝ)*3^M0)).mp h
  have hi : a0*c1*3^M0<a1*c0*3^M1 := by
    exact_mod_cast (show (a0:ℝ)*c1*3^M0<(a1:ℝ)*c0*3^M1 by nlinarith only [hcross])
  have hp0 : (3:ℤ)^M0=3^(min M0 M1)*3^(M0-M1) := by
    rw [←pow_add]
    congr 1
    omega
  have hp1 : (3:ℤ)^M1=3^(min M0 M1)*3^(M1-M0) := by
    rw [←pow_add]
    congr 1
    omega
  have hf : a1*c0*3^M1-a0*c1*3^M0=
      (a1*c0*3^(M1-M0)-a0*c1*3^(M0-M1))*3^(min M0 M1) := by
    rw [hp0,hp1]
    ring
  have hprod : 0<(a1*c0*3^(M1-M0)-a0*c1*3^(M0-M1))*3^(min M0 M1) := by
    rw [←hf]
    omega
  by_contra hn
  have hnon : a1*c0*3^(M1-M0)-a0*c1*3^(M0-M1)≤0 := le_of_not_gt hn
  have := mul_nonpos_of_nonpos_of_nonneg hnon
    (by positivity : (0:ℤ)≤3^(min M0 M1))
  omega

/-- One-sided divisibility estimate with no parity or unequal-L hypothesis. -/
theorem positive_two_adic_log {a0 a1 a2 c0 c1 : ℤ}
    {M0 M1 L0 L1 S0 : ℕ}
    (h0 : a1*2^L0=a0*3^M0+c0) (h1 : a2*2^L1=a1*3^M1+c1)
    (ha0 : 0<a0) (ha1 : 0<a1) (hc1 : 0<c1) (hcb : c0≤2^S0)
    (hD : 0<a1*c0*3^(M1-M0)-a0*c1*3^(M0-M1)) :
    (min L0 L1:ℝ) <
      Real.logb 2 (a1:ℝ)+(S0:ℝ)+(M1-M0:ℕ)*Real.logb 2 3 := by
  have hd : (2:ℤ)^min L0 L1 ∣ a1*c0*3^(M1-M0)-a0*c1*3^(M0-M1) := by
    rw [ConsecutiveRunDeterminant.two_adic_identity h0 h1]
    apply dvd_sub
    · exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) (Nat.min_le_left L0 L1)) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) (Nat.min_le_right L0 L1)) _
  have hl := ConsecutiveRunDeterminant.positive_divisor_le_abs
    (by positivity : (0:ℤ)<2^min L0 L1) (ne_of_gt hD) hd
  rw [abs_of_pos hD] at hl
  have hc : (0:ℤ)<a0*c1*3^(M0-M1) := by positivity
  have hb : a1*c0*3^(M1-M0)≤a1*2^S0*3^(M1-M0) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcb ha1.le) (by positivity)
  have hh : (2:ℤ)^min L0 L1<a1*2^S0*3^(M1-M0) := by linarith
  have har : 0<(a1:ℝ) := by exact_mod_cast ha1
  have hr : (2:ℝ)^min L0 L1<(a1:ℝ)*2^S0*3^(M1-M0) := by exact_mod_cast hh
  have hlog := Real.logb_lt_logb (by norm_num : 1<(2:ℝ)) (by positivity) hr
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (ne_of_gt har) (by positivity)] at hlog
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : 1<(2:ℝ)),mul_one,Nat.cast_min]
    using hlog

/-- Four bits of clock separation imply the elementary endpoint separation. -/
theorem endpoint_separation_of_clock {q1 q2 : ℕ}
    (h : clock q1+4≤clock q2) : 16*(q1+1)≤q2+1 := by
  have hl : Real.logb 2 ((2:ℝ)^4*((q1:ℝ)+1))≤Real.logb 2 ((q2:ℝ)+1) := by
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow]
    norm_num
    simpa [clock,add_comm] using h
  have he := (Real.logb_le_logb (by norm_num : 1<(2:ℝ)) (by positivity)
    (by positivity)).mp hl
  norm_num at he
  exact_mod_cast he

theorem clock_separation_of_normalized {q1 q2 : ℕ} {H Hmin : ℝ}
    (hh : 0<Hmin) (hH : Hmin≤H)
    (h : 4/Hmin≤clock q2/H-clock q1/H) : clock q1+4≤clock q2 := by
  rw [←sub_div] at h
  have hc := (div_le_div_iff₀ hh (lt_of_lt_of_le hh hH)).mp h
  nlinarith

/-- Complete physical input: both offsets and the determinant bound are derived
from actual descending steps and the usual source/target cofactor identities.
No determinant nonvanishing, oddness or unequal-exponent premise is supplied. -/
theorem actual_fast_pair (x0 e0 x1 e1 : ℕ → ℕ) (n0 n1 u0 u1 u2 a0 a1 a2 : ℕ)
    (h0 : Descends x0 e0 n0) (h1 : Descends x1 e1 n1)
    (hn0 : 0<n0) (hn1 : 0<n1) (hQ0 : 2≤x0 n0) (hQ1 : 2≤x1 n1)
    (hp0 : x0 0+1=2*3^u0*a0) (hy0 : x0 n0+1=2^(u1+1)*a1)
    (hp1 : x1 0+1=2*3^u1*a1) (hy1 : x1 n1+1=2^(u2+1)*a2)
    (hsep : clock (x0 n0)+4≤clock (x1 n1)) :
    ∃ c0 c1 : ℕ, 0<c0 ∧ c0<2^valuationSum e0 n0 ∧
      0<c1 ∧ c1<2^valuationSum e1 n1 ∧
      a0*3^(u0+n0)+c0=a1*2^(u1+valuationSum e0 n0) ∧
      a1*3^(u1+n1)+c1=a2*2^(u2+valuationSum e1 n1) ∧
      (0:ℤ)<(a1:ℤ)*c0*3^((u1+n1)-(u0+n0))-
        (a0:ℤ)*c1*3^((u0+n0)-(u1+n1)) ∧
      (min (u1+valuationSum e0 n0) (u2+valuationSum e1 n1):ℝ)<
        Real.logb 2 (a1:ℝ)+(valuationSum e0 n0:ℝ)+
          ((u1+n1)-(u0+n0):ℕ)*Real.logb 2 3 := by
  obtain ⟨c0,hc0,hb0,hm0⟩ := cofactor_master x0 e0 n0 h0 hn0 u0 u1 a0 a1 hp0 hy0
  obtain ⟨c1,hc1,hb1,hm1⟩ := cofactor_master x1 e1 n1 h1 hn1 u1 u2 a1 a2 hp1 hy1
  have pa0 : 0<a0 := by
    by_contra hz
    have he : a0=0 := by omega
    simp [he] at hp0
  have pa1 : 0<a1 := by
    by_contra hz
    have he : a1=0 := by omega
    simp [he] at hp1
  have pa0r : 0<(a0:ℝ) := by exact_mod_cast pa0
  have pa1r : 0<(a1:ℝ) := by exact_mod_cast pa1
  have hr0 : descentRatio x0 e0 n0=1+(c0:ℝ)/((a0:ℝ)*3^(u0+n0)) := by
    rw [ratio_eq_master x0 e0 n0 u0 u1 a0 a1 hp0 hy0]
    have hm : (a1:ℝ)*2^(u1+valuationSum e0 n0)=(a0:ℝ)*3^(u0+n0)+c0 := by
      exact_mod_cast hm0.symm
    rw [hm,add_div,div_self (by positivity)]
  have hr1 : descentRatio x1 e1 n1=1+(c1:ℝ)/((a1:ℝ)*3^(u1+n1)) := by
    rw [ratio_eq_master x1 e1 n1 u1 u2 a1 a2 hp1 hy1]
    have hm : (a2:ℝ)*2^(u2+valuationSum e1 n1)=(a1:ℝ)*3^(u1+n1)+c1 := by
      exact_mod_cast hm1.symm
    rw [hm,add_div,div_self (by positivity)]
  have hr := actual_ratios_separated x0 e0 x1 e1 n0 n1 h0 h1 hn0 hn1 hQ0 hQ1
    (endpoint_separation_of_clock hsep)
  rw [hr0,hr1] at hr
  have hD := aligned_determinant_positive
    (a0:=(a0:ℤ)) (a1:=(a1:ℤ)) (c0:=(c0:ℤ)) (c1:=(c1:ℤ))
    (M0:=u0+n0) (M1:=u1+n1)
    (by exact_mod_cast pa0 : (0:ℤ)<a0) (by exact_mod_cast pa1 : (0:ℤ)<a1)
    (show (c1:ℝ)/((a1:ℝ)*3^(u1+n1))<(c0:ℝ)/((a0:ℝ)*3^(u0+n0)) by linarith)
  refine ⟨c0,c1,hc0,hb0,hc1,hb1,hm0,hm1,hD,?_⟩
  simpa only [Nat.cast_add,Int.cast_natCast] using
    (positive_two_adic_log (a0:=(a0:ℤ)) (a1:=(a1:ℤ)) (a2:=(a2:ℤ))
    (c0:=(c0:ℤ)) (c1:=(c1:ℤ)) (M0:=u0+n0) (M1:=u1+n1)
    (L0:=u1+valuationSum e0 n0) (L1:=u2+valuationSum e1 n1) (S0:=valuationSum e0 n0)
    (by exact_mod_cast hm0.symm) (by exact_mod_cast hm1.symm)
    (by exact_mod_cast pa0) (by exact_mod_cast pa1) (by exact_mod_cast hc1)
    (by exact_mod_cast hb0.le) hD)

/-- The original equal-L zero is an actual integer path. Both descent ratios
are 64/63, so endpoint separation really is needed for the new positivity. -/
theorem equal_ratio_actual_control :
    Descends (fun k => if k=0 then 293 else 55) (fun _ => 4) 1 ∧
    Descends (fun k => if k=0 then 125 else 47) (fun _ => 3) 1 ∧
    descentRatio (fun k => if k=0 then 293 else 55) (fun _ => 4) 1=64/63 ∧
    descentRatio (fun k => if k=0 then 125 else 47) (fun _ => 3) 1=64/63 ∧
    ¬16*(55+1)≤(47+1:ℕ) ∧
    (7:ℤ)*7*3^(3-2)-49*3*3^(2-3)=0 := by
  constructor
  · intro k hk
    have hk0 : k=0 := by omega
    subst k
    norm_num
  constructor
  · intro k hk
    have hk0 : k=0 := by omega
    subst k
    norm_num
  norm_num [descentRatio,valuationSum]

#print axioms actual_ratio_offset_bounds
#print axioms actual_ratios_separated
#print axioms aligned_determinant_positive
#print axioms positive_two_adic_log
#print axioms actual_fast_pair
#print axioms equal_ratio_actual_control

end
end CollatzConjecture.FastEndpointDeterminant

end
-- END Collatz.Community.Ledger.FastEndpointDeterminant
