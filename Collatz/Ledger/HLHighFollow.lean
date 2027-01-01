import Collatz.Ledger.HLForcedReset

/-!
# An orientation at unbounded pauses

Prefer escapes with arbitrarily high pauses immediately followed by
a gap larger than 1. A bounded affine path at r=0 with a−b of exact
order one forces the source to fail this test and the visitor to pass.
No arithmetic or spacing restriction is imposed on the high pauses.
-/

namespace CollatzConjecture.HLHighFollow

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLAlign HLForcedReset HLRestartAffine

variable {x y e f s g m : Seq} {D : ℕ → ℤ} {a b C i z : ℕ}
variable {L : List Test}

def Follow (e : Seq) : Prop := ∀ B, ∃ i, B<e i ∧ 1<e (i+1)

theorem Follow.tail (h : Follow e) (k : ℕ) : Follow (drop e k) := by
  intro B
  let M := (Finset.range k).sup e
  obtain ⟨i,p,q⟩ := h (max M B)
  have le : k ≤ i := by
    by_contra! r
    have t : e i ≤ M := Finset.le_sup (f:=e) (Finset.mem_range.mpr r)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨j,by rw [drop]; omega,by rw [drop,←Nat.add_assoc]; exact q⟩

theorem Follow.pre (h : Follow e) (k : ℕ) : Follow (cons k e) := by
  intro B
  obtain ⟨i,p,q⟩ := h B
  exact ⟨i+1,p,q⟩

def test := HLUnboundedGaps.test Follow (fun p i => p.tail i)

theorem stable : Prefix test := HLUnboundedGaps.stable _ _ (fun p j => p.pre j)
theorem accepts : Accepts test := HLUnboundedGaps.accepts _ _

theorem next_one (h : Path e f s D a b 0 C) (p : 0<e i)
    (eq : D i=0) (r : s i=0) (w : ¬(4:ℤ) ∣ (b:ℤ)-a) : e i=1 := by
  have t := h.step i
  rw [eq,r,mul_zero,zero_add,pow_zero,mul_one,mul_one] at t
  by_contra v
  apply w
  rw [← t]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) (show 2 ≤ e i by omega)) _

theorem switch (h : Path e f s D a b 0 C)
    (hx : Marks x e) (hy : Marks y f)
    (t : At (node a b 0 s D i) (x i) (y i))
    (v : D i=0) (w : ¬(4:ℤ) ∣ (b:ℤ)-a) : e i=1 ∧ 1<f i := by
  obtain ⟨r,l⟩ := h.reset hx hy t v
  have k := next_one h (hx.pos _) v r w
  refine ⟨k,?_⟩
  have p := h.out i
  by_contra! u
  have m := hx.step i
  have n := hy.step i
  rw [k,pow_one] at m
  rw [show f i=1 by omega,pow_one] at n
  have g : 2*(b*y (i+1))+a=2*(a*x (i+1))+b := by
    nlinarith [congrArg (a*·) m,congrArg (b*·) n]
  obtain ⟨c,q⟩ := h.ob.mul (odd_mark hy (i+1))
  obtain ⟨d,j⟩ := h.oa.mul (odd_mark hx (i+1))
  exact w ⟨(c:ℤ)-d,by omega⟩

#print axioms stable
#print axioms accepts
#print axioms switch

theorem split (h : Path e f s D a b 0 C)
    (hx : Marks x e) (hy : Marks y f)
    (t : ∀ i, At (node a b 0 s D i) (x i) (y i))
    (w : ¬(4:ℤ) ∣ (b:ℤ)-a) (un : ¬Bounded e) : ¬test.holds e ∧ Follow f := by
  let M := 3*C+b*2^C+a*2^0
  have v (i : ℕ) (p : M<e i) : e (i+1)=1 ∧ 1<f (i+1) :=
    switch h hx hy (t (i+1)) (h.zero (p.trans (Nat.lt_two_pow_self (n:=e i)))) w
  constructor
  · intro k
    obtain ⟨i,u,q⟩ := (Or.resolve_left k un) M
    exact (v i u).1.not_gt q
  intro B
  obtain ⟨E,l⟩ := h.dom B
  obtain ⟨i,r⟩ : ∃ i, max M E<e i := by by_contra! u; exact un ⟨_,u⟩
  exact ⟨i,l i (by omega),(v i (by omega)).2⟩

theorem no_kept (a₀ : Preferred test L m g) (mem : test ∈ L)
    (k : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded e) (w : ¬(4:ℤ) ∣ (b:ℤ)-a)
    (h : Path e f s D a b 0 C) (start : At (node a b 0 s D 0) (x 0) z) : False := by
  obtain ⟨y,hy,r,_,t⟩ := h.visitor hx u start
  obtain ⟨p,q⟩ := split h hx hy t w un
  exact a₀.impossible mem k p ⟨y,f,hy,r,Or.inr q⟩

theorem no_tail (a₀ : Preferred test L x e) (mem : test ∈ L) (i : ℕ)
    (un : ¬Bounded (drop e i)) (w : ¬(4:ℤ) ∣ (b:ℤ)-a)
    (h : Path (drop e i) f s D a b 0 C)
    (start : At (node a b 0 s D 0) (x i) z) : False :=
  no_kept a₀ mem (keep_tail _ _ i) (HLScopeCommon.shift a₀.min.marks i)
    (HLScopeCommon.unb_shift a₀.min.marks a₀.min.escapes i) un w h start

#print axioms split
#print axioms no_kept
#print axioms no_tail

end CollatzConjecture.HLHighFollow
