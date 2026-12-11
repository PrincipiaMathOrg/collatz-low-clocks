import Collatz.Community.Ledger.OriginalSinglePairReduction
import Collatz.Community.Ledger.OriginalPairSparseInheritance

/-!
# Two original pairs reduce to the same ordinary pair at distance two

For z = 31 + 256t the parent 8z+2 and the smaller parent z have the same
two ordinary endpoints. This applies on the whole row-262 source class
encountered after the straight row-12210 return, including at inputs where
the two previously available forward-return words have stopped.
-/
namespace CollatzConjecture.OriginalSparseSourcePair

open Function OriginalParentReturnWords
open OriginalSinglePairReduction (Coupled upper)
open OriginalPairSparseInheritance (B C Z coordinates return_path)
open private advance from Collatz.Community.Ledger.OriginalParentReturnWords

private theorem endpoint (d x a h s t : ℕ) (atBase : shortcutStep^[d] x=a)
    (slope : shortcutSlope d x=s) :
    shortcutStep^[d] (x+2^d*(h*t))=a+s*h*t := by
  rw [shortcutIterate_add_pow,atBase,slope,Nat.mul_assoc]

/-- Both entries give the same two ordinary endpoints at independent
parent clocks, uniformly in the remaining integer parameter. -/
theorem shared_gap (t : ℕ) : let z:=31+256*t; let c:=8*z+2
    (shortcutStep^[11] c,shortcutStep^[11] (upper c))=(91+729*t,89+729*t) ∧
    (shortcutStep^[8] z,shortcutStep^[8] (upper z))=(91+729*t,89+729*t) := by
  dsimp only
  have cl := endpoint 11 250 91 1 729 t (by decide +kernel) (by decide +kernel)
  have ch := endpoint 11 2249 89 9 81 t (by decide +kernel) (by decide +kernel)
  have zl := endpoint 8 31 91 1 729 t (by decide +kernel) (by decide +kernel)
  have zh := endpoint 8 278 89 9 81 t (by decide +kernel) (by decide +kernel)
  simp only [show (2:ℕ)^11=2048 by decide,show (2:ℕ)^8=256 by decide,
    show (81:ℕ)*9=729 by decide,Nat.one_mul] at cl ch zl zh
  have a : 8*(31+256*t)+2=250+2048*t := by omega
  have b : upper (8*(31+256*t)+2)=2249+2048*(9*t) := by unfold upper;omega
  have f : upper (31+256*t)=278+256*(9*t) := by unfold upper;omega
  simp only [Prod.mk.injEq]
  rw [b,f,a]
  exact ⟨⟨cl,ch⟩,zl,zh⟩

theorem source_coupled {z : ℕ} (res : z%256=31) : Coupled (8*z+2) z := by
  have e : z=31+256*(z/256) := by omega
  obtain ⟨c,s⟩ := shared_gap (z/256)
  simp only [Prod.mk.injEq] at c s
  refine Or.inl ⟨⟨11,8,?_⟩,⟨11,8,?_⟩⟩
  · exact e ▸ c.1.trans s.1.symm
  · exact e ▸ c.2.trans s.2.symm

/-- The paper source is a strictly smaller admitted original pair, even
when this particular source falls during its own sparse survival test. -/
theorem stopped_child (u : ℕ) : Z u<C u ∧ Z u%9=1 ∧
    Coupled (C u) (Z u) ∧ Coupled (B u) (Z u) ∧
    (Meet (B u) (upper (B u)) ↔ Meet (Z u) (upper (Z u))) := by
  have z := (coordinates u).2.2.2
  have c := (coordinates u).2.1
  have form : C u=8*Z u+2 := by omega
  have fold : Coupled (C u) (Z u) := form ▸ source_coupled (by omega : Z u%256=31)
  have r := return_path u
  have prev : Coupled (B u) (C u) := .inl ⟨⟨15,0,r.1⟩,⟨15,0,r.2.1⟩⟩
  exact ⟨by omega,by omega,fold,prev.trans fold,(prev.trans fold).meeting⟩

/-- An exact distance-two meeting problem for the original physical parent.
Both clocks on B and 9B-1 are literally 26 at the displayed endpoints. -/
theorem original_gap (u : ℕ) : let t:=908444868+1033121304*u
    (shortcutStep^[26] (B u),shortcutStep^[26] (upper (B u)))=(91+729*t,89+729*t) ∧
    (Meet (B u) (upper (B u)) ↔ Meet (91+729*t) (89+729*t)) := by
  let t:=908444868+1033121304*u
  have c : C u=8*(31+256*t)+2 := by rw [(coordinates u).2.1];dsimp [t];omega
  have e := (shared_gap t).1
  simp only [Prod.mk.injEq] at e
  have r := return_path u
  have lo : shortcutStep^[26] (B u)=91+729*t := by
    rw [show 26=11+15 by decide,iterate_add_apply,r.1,c];exact e.1
  have hi : shortcutStep^[26] (upper (B u))=89+729*t := by
    change shortcutStep^[11+15] (9*B u-1)=_
    rw [iterate_add_apply,r.2.1,c];exact e.2
  change (_,_)=(_,_) ∧ _
  simp only [Prod.mk.injEq]
  exact ⟨⟨lo,hi⟩,(advance 26 (B u) (upper (B u))).trans (by rw [lo,hi])⟩

#print axioms shared_gap
#print axioms stopped_child
#print axioms original_gap
end CollatzConjecture.OriginalSparseSourcePair
