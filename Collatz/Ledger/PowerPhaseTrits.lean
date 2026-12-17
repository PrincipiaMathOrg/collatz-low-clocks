import Collatz.Ledger.PowerPhaseRoutes

/-!
# Three disjoint paths to the positive comparison

Generated with collatz/code/h1_phase_paths.py. Every row is recomputed
by the kernel, including both affine coefficients and the caller's price.
-/

namespace CollatzConjecture.PowerPhaseTrits
open PowerPhaseRoutes (Path Check Source Calls decode)
open PowerCofactorJoins (left)
open PowerLeftAdjacent (ask Near identity)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 3500000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

def rate (q : ℕ) : ℕ :=
  if q=4092 then 2^279*3^1 else
  if q=5877 then 2^271*3^6 else
  if q=3021 then 2^267*3^3 else
  if q=465 then 2^261*3^11 else
  if q=1159 then 2^271*3^5 else
  if q=1957 then 2^271*3^6 else
  if q=2318 then 2^272*3^5 else
  if q=2783 then 2^277*3^1 else
  if q=1631 then 2^274*3^4 else
  0

private theorem row4092 :
    Path rate 0 (2,3^170) (1,3^169) :=
  .step (q:=4092) (h:=279) (j:=1) (by decide +kernel)

private theorem row5877 :
    Path rate 0 (1,3^163) (1,3^169) :=
  .step (q:=5877) (h:=271) (j:=6) (by decide +kernel)

private theorem row3021 :
    Path rate 0 (1,3^164) (1,3^163) :=
  .step (q:=3021) (h:=267) (j:=3) (by decide +kernel)

private theorem row465 :
    Path rate 0 (1,3^164) (1,3^170) :=
  .step (q:=465) (h:=261) (j:=11) (by decide +kernel)

private theorem row1159 :
    Path rate 1 (2,3^169) (2,3^170) :=
  .step (q:=1159) (h:=271) (j:=5) (by decide +kernel)

private theorem row1957 :
    Path rate 1 (2,3^169) (1,3^170) :=
  .step (q:=1957) (h:=271) (j:=6) (by decide +kernel)

private theorem row2318 :
    Path rate 2 (2,3^169) (2,3^170) :=
  .step (q:=2318) (h:=272) (j:=5) (by decide +kernel)

private theorem row2783 :
    Path rate 2 (1,3^165) (2,3^169) :=
  .step (q:=2783) (h:=277) (j:=1) (by decide +kernel)

private theorem row1631 :
    Path rate 2 (1,3^170) (1,3^165) :=
  .step (q:=1631) (h:=274) (j:=4) (by decide +kernel)

theorem zero : Path rate 0 (2,3^170) (1,3^170) :=
  row4092.trans (row5877.symm.trans (row3021.symm.trans row465))

theorem one : Path rate 1 (2,3^170) (1,3^170) :=
  row1159.symm.trans row1957

theorem two : Path rate 2 (2,3^170) (1,3^170) :=
  row2318.symm.trans (row2783.symm.trans row1631.symm)

variable {P : ℕ → Prop} {r w : ℕ}

theorem every (b : r<3) : Path rate r (2,3^170) (1,3^170) := by
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · exact zero
  · exact one
  exact two

theorem paid (i : Inv P) (a : 0<w) (b : r<3) (l : Calls rate P r w) :
    Q P (left (ask w)) :=
  (identity i w).mpr ((every b).sound i a l).symm

theorem near (i : Inv P) (a : 0<w) (b : r<3) (l : Calls rate P r w) : Near P w :=
  ((every b).sound i a l).symm

theorem split_failure (i : Inv P) (a : 0<w) (e : ¬Near P w) (r : ℕ) (b : r<3) :
    ∃ u, Source rate r w u ∧ ¬Q P (left u) :=
  (every b).failure i a (fun f => e f.symm)

theorem packing (i : Inv P) :
    ∃ f : {w : ℕ // 0<w ∧ ¬Near P w} × Fin 3 → ℕ,
      Function.Injective f ∧ ∀ a, Source rate a.2.val a.1.val (f a) ∧ ¬Q P (left (f a)) := by
  let T:={w : ℕ // 0<w ∧ ¬Near P w} × Fin 3
  have a (v : T) := split_failure i v.1.property.1 v.1.property.2 v.2.val v.2.isLt
  choose f hf using a
  refine ⟨f,?_,hf⟩
  intro x y h
  have p:=(hf x).1
  rw [h] at p
  obtain ⟨r,g⟩:=decode p (hf y).1
  exact Prod.ext (Subtype.ext g) (Fin.ext r)

#print axioms zero
#print axioms one
#print axioms two
#print axioms every
#print axioms paid
#print axioms near
#print axioms split_failure
#print axioms packing
end CollatzConjecture.PowerPhaseTrits
