import Collatz.Community.Ledger.OriginalSignedWallNestedChild
import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection
import Collatz.Community.Ledger.TriplingForwardBandResidual

/-! # Historical acceptance on refinements of the nested signed-wall family

At each fixed binary grade and inside every compatible ternary cofactor
class, arbitrarily large genuine two-step chains already pass the historical
full inverse search. The two ordinary donor words can be fixed before the
size cutoff is given.
-/
namespace CollatzConjecture.OriginalSignedWallResidualRefinement

open TriplingMersenneSupport (S)
open OriginalSignedWallJointRank (Step)
open OriginalSignedWallNestedChild (Next)
open TriplingPhysicalBitHorizonWords (Route itinerary)
open TriplingFullHorizonResidual (Residual4 fullPair test4)
open TriplingShortAncestorResidual (search search_iff)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

private theorem row {B : ℕ} (mem : S B) : B=10+144*(B/144) := by
  have e:=Nat.mod_add_div B 144
  rw [TriplingOneFamilySparseRequests.sparse_profile mem] at e
  exact e.symm

/-- Two affordable ordinary donors inside the full bit horizon are accepted
by the actual fourth test. -/
private theorem accepted {B k : ℕ} {l u : List Bool} (form : B=10+144*k)
    (room : 2^(l.length+u.length)≤B)
    (lo : ∃ y, 0<y ∧ 196609*y<B ∧ Route l y B)
    (hi : ∃ z, 0<z ∧ 196609*z<B ∧ Route u z (9*B-1)) : ¬Residual4 B := by
  have cap : l.length+u.length≤B.log2 := (Nat.le_log2 (by omega : B≠0)).mpr room
  obtain ⟨y,yp,yf,ly⟩:=lo
  obtain ⟨z,zp,zf,uz⟩:=hi
  have good : fullPair k=true := by
    unfold fullPair
    rw [←form]
    exact Bool.and_eq_true_iff.mpr ⟨(search_iff ..).mpr ⟨y,l.length,yp,yf.le,by omega,(itinerary ly).1⟩,
      (search_iff ..).mpr ⟨z,u.length,zp,zf.le,by omega,(itinerary uz).1⟩⟩
  unfold Residual4 test4
  rw [show B/144=k by omega,good]
  simp

private theorem scale {B d w : ℕ} (mass : B+6=2^d*w) (mem : S B) :
    2^d*w=16+144*(B/144) := by
  have r:=row mem
  omega

private theorem index_of_mass {k r P : ℕ}
    (same : 16+144*k≡16+144*r [MOD 3^(P+2)]) : k≡r [MOD 3^P] := by
  have raw:=Nat.ModEq.add_left_cancel' 16 same
  have wide : 16*(9*k)≡16*(9*r) [MOD 3^(P+2)] := by
    simpa only [←Nat.mul_assoc,show 16*9=144 by decide] using raw
  have nine:=Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 16).pow_left _) wide
  apply Nat.ModEq.mul_left_cancel' (by decide : (9:ℕ)≠0)
  rwa [show 9*3^P=3^(P+2) by rw [pow_add];ring]

/-- The original ternary cofactor precision and binary grade are retained.
The same two historical donor words serve all requested size thresholds. -/
theorem cofinal_accepted {d s a : ℕ} (deep : 244≤d)
    (allow : 2^d*a≡174316605257619614807752417 [MOD 3^56]) :
    ∃ l u : List Bool, ∀ N, ∃ w>N, Odd w ∧ w≡a [MOD 3^s] ∧ ∃ B C D,
      B+6=2^d*w ∧ Step B C ∧ Next C D ∧ ¬Residual4 B ∧
      (∃ y, 0<y ∧ 196609*y<B ∧ Route l y B) ∧
      (∃ z, 0<z ∧ 196609*z<B ∧ Route u z (9*B-1)) := by
  let h:=max 56 s
  let p:=36*h+332
  have hp : h≤p+2 := by dsimp only [p];omega
  obtain ⟨w₀,_,_,mod₀,B₀,_,_,mass₀,first₀,_⟩:=OriginalSignedWallNestedChild.cofinal (s:=h) deep allow 0
  have root:=scale mass₀ first₀.parent_sparse
  obtain ⟨r,l,u,base,_,_,words⟩:=TriplingUniformOriginalArms.uniform_joint h (B₀/144)
  obtain ⟨b,_,choice⟩:=linear_class (p:=3^(p+2)) (a:=2^d) (b:=0) (t:=16+144*r)
    (by positivity) ((by decide : Nat.Coprime 3 2).pow _ _)
  have addr : 2^d*b≡16+144*r [MOD 3^(p+2)] := by simpa only [Nat.zero_add] using (choice b).mpr (Nat.ModEq.refl _)
  have back : b≡w₀ [MOD 3^h] := by
    apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow h d)
    rw [root]
    exact (addr.of_dvd (pow_dvd_pow 3 hp)).trans ((base.mul_left 144).add_left 16)
  have compatible:=back.trans mod₀
  have original : 2^d*b≡174316605257619614807752417 [MOD 3^56] :=
    ((compatible.of_dvd (pow_dvd_pow 3 (le_max_left 56 s))).mul_left _).trans allow
  refine ⟨l,u,fun N => ?_⟩
  obtain ⟨w,large,odd,sub,B,C,D,mass,first,second⟩:=OriginalSignedWallNestedChild.cofinal
    (s:=p+2) deep original (N+2^(l.length+u.length))
  have rowB:=row first.parent_sparse
  have inClass : B/144≡r [MOD 3^p] := by
    apply index_of_mass
    rw [←scale mass first.parent_sparse]
    exact (sub.mul_left (2^d)).trans addr
  obtain ⟨lo,hi⟩:=words (B/144) inClass
  rw [←rowB] at lo hi
  have gain : 8*w≤B+6 := (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show 3≤d by omega))).trans_eq mass.symm
  have wp:=odd.pos
  have room : 2^(l.length+u.length)≤B := by omega
  have keep : w≡a [MOD 3^s] :=
    ((sub.of_dvd (pow_dvd_pow 3 hp)).trans compatible).of_dvd (pow_dvd_pow 3 (le_max_right 56 s))
  exact ⟨w,(Nat.le_add_right N _).trans_lt large,odd,keep,B,C,D,mass,first,second,accepted rowB room lo hi,lo,hi⟩

#print axioms cofinal_accepted
end CollatzConjecture.OriginalSignedWallResidualRefinement
