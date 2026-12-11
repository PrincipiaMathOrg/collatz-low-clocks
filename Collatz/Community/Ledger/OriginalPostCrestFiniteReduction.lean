import Collatz.Community.Ledger.OriginalPostCrestCompleteness
import Collatz.Community.Ledger.OriginalPostCrestBinaryPhase

/-! # A complete bounded test after an arbitrarily long odd run

For any fixed observation depth r and allowed excess d, a paid visit
to the post-crest target is equivalent to one of r+1 finite comparisons.
Every remaining incoming search has a clock bounded in r and d alone.
The suffix comparison depends only on a binary residue of the cofactor.
-/
namespace CollatzConjecture.OriginalPostCrestFiniteReduction

open Function
open OriginalSharpTowerExitFork (Reach)
open OriginalPostCrestBinaryPhase (top Compatible representative)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 165000

abbrev cutoff (r d : ℕ) := 2*(r+d)+1

theorem paid_iff {h r d w cash : ℕ} (wp : 0<w) (budget : cash+1≤2^h*w)
    (tall : 3*d+15*r<h) :
    let z:=3^(h-r)*w
    let b:=representative r z
    let p:=shortcutOddCount r (top r b)
    let c:=cutoff r d
    Reach cash (h+r+d) (T^[r] (3^h*w-1)) ↔
      ∃ q≤r, Compatible r b p q ∧
        Reach cash (c+d+q-p) (3^c*((2^h*w)/2^(c+q-p))-1) := by
  let z:=3^(h-r)*w
  let b:=representative r z
  let p:=shortcutOddCount r (top r b)
  let c:=cutoff r d
  have zp : 0<z := by dsimp only [z];positivity
  have actual : top r z=3^h*w-1 := by
    dsimp only [top,z];rw [←Nat.mul_assoc,←pow_add,show r+(h-r)=h by omega]
  have phase : shortcutOddCount r (3^h*w-1)=p := by
    rw [←actual];exact OriginalPostCrestBinaryPhase.count r r zp
  have smallP : p≤r := shortcutOddCount_le r _
  have alternate {q : ℕ} (qr : q≤r) : top (r+p-q) z=3^(h+p-q)*w-1 := by
    dsimp only [top,z];rw [←Nat.mul_assoc,←pow_add,show (r+p-q)+(h-r)=h+p-q by omega]
  have finite {q : ℕ} (qr : q≤r) := OriginalPostCrestWalletRollback.neighbour
    (c:=c) (d:=d) (h:=h) wp budget smallP qr
    (by dsimp only [c,cutoff];omega) (by dsimp only [c,cutoff];omega)
    (by dsimp only [c,cutoff];omega) (by dsimp only [c,cutoff];omega)
  constructor
  · rintro ⟨y,yp,j,room,fee,hit⟩
    have wallet : y+1≤2^h*w := (Nat.add_le_add_right fee 1).trans budget
    obtain ⟨start,crest⟩:=OriginalPostCrestCompleteness.crest_only wp wallet tall room hit
    let q:=shortcutOddCount r (T^[j-r] y)
    have qr : q≤r := shortcutOddCount_le .. 
    rw [phase] at crest
    change T^[j-r] y+1=3^(h+p-q)*w at crest
    have spot : T^[j-r] y=3^(h+p-q)*w-1 := by omega
    have begun : T^[j-r] y=top (r+p-q) z := spot.trans (alternate qr).symm
    have original : T^[r] (top (r+p-q) z)=T^[r] (top r z) := by
      rw [actual,←begun,←iterate_add_apply,Nat.add_sub_of_le start];exact hit
    have good : Compatible r z p q := ⟨actual ▸ phase,by rw [←begun],original⟩
    exact ⟨q,qr,(OriginalPostCrestBinaryPhase.compatible_iff zp qr).mp good,
      (finite qr).mp ⟨y,yp,j-r,by omega,fee,spot⟩⟩
  · rintro ⟨q,qr,good,tests⟩
    obtain ⟨y,yp,j,room,fee,crest⟩:=(finite qr).mpr tests
    have same:=((OriginalPostCrestBinaryPhase.compatible_iff zp qr).mpr good).2.2
    rw [actual,alternate qr] at same
    exact ⟨y,yp,r+j,by omega,fee,(iterate_add_apply T r j y).trans ((congrArg (T^[r]) crest).trans same)⟩

#print axioms paid_iff
end CollatzConjecture.OriginalPostCrestFiniteReduction
