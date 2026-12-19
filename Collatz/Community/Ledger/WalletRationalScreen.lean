import Collatz.Community.Ledger.WalletRationalGerm
import Collatz.Community.Ledger.WalletCutBuyer
namespace CollatzConjecture.WalletRationalScreen
open WalletRationalGerm (T atQ Jet)
open WalletGermComponents (Matches Known)
open RayComponentCore
open WalletPersistentCut (Path All Joined)

theorem verify {P : Jet→Prop} {den z : ℤ} (odd : den%2=1) (inv : ∀ q,P q ↔ P (T den q))
    {fuel k : ℕ} {goal : Edge} {es : List Edge} (ok : RayComponentCore.verify fuel goal es=true)
    (paid : Known (fun x=>P (atQ den z k x)) es) : Matches (fun x=>P (atQ den z k x)) goal :=by
  induction fuel generalizing goal es z k with
  | zero=>
    rw [RayComponentCore.verify] at ok;split at ok
    · rename_i hit;exact (paid.merge_sound.find_sound goal.1 128).trans
        (by rw [eq_of_beq hit];exact (paid.merge_sound.find_sound goal.2 128).symm)
    · contradiction
  | succ n ih=>
    rw [RayComponentCore.verify] at ok;dsimp only at ok;split at ok
    · rename_i hit;exact (paid.merge_sound.find_sound goal.1 128).trans
        (by rw [eq_of_beq hit];exact (paid.merge_sound.find_sound goal.2 128).symm)
    · obtain ⟨ev,od⟩:=Bool.and_eq_true_iff.mp ok
      have go (r : ℕ) (q : ℤ) (eq:z=den*r+2*q)
          (passage : RayComponentCore.verify n (lower r goal) ((merge es).toList.map (lower r))=true) :
          Matches (fun x=>P (atQ den z k x)) goal :=by
        subst z
        have same (e : Edge) : Matches (fun x=>P (atQ den q (k+1) x)) (lower r e) ↔
              Matches (fun x=>P (atQ den (den*r+2*q) k x)) e :=
          iff_congr (WalletRationalGerm.child_color odd inv q k r e.1) (WalletRationalGerm.child_color odd inv q k r e.2)
        apply (same goal).mp
        apply ih passage
        intro f mem;obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem
        exact (same e).mpr (paid.merge_sound.compress _ he)
      by_cases even:z%2=0
      · exact go 0 (z/2) (by simp;omega) ev
      · exact go 1 ((z-den)/2) (by simp;omega) od

theorem ideal {V : Type} (st : V→Label) (a b : V) (P0 : V→V→Prop) {n : ℕ}
    (closed : All WalletCutBuyer.step (Joined P0 id a b) n st)
    {P : Jet→Prop} {den : ℤ} (odd : den%2=1) (inv : ∀ q,P q ↔ P (T den q))
    (z : ℤ) (k : ℕ) (paid : ∀ i j,P0 i j →
      (P (atQ den z k (st i)) ↔ P (atQ den z k (st j)))) :
    P (atQ den z k (st a)) ↔ P (atQ den z k (st b)) :=by
  induction n generalizing z k st with
  | zero=>
    change Path P0 (fun i j=>st i=st j) a b at closed
    induction closed with
    | rel i j e=>rcases e with e|e;exact paid _ _ e;rw [e]
    | refl i=>rfl
    | symm i j _ ih=>exact ih.symm
    | trans i j k _ _ ih jh=>exact ih.trans jh
  | succ n ih=>
    let bit:=decide (z%2=1)
    let q:=(z-den*bit.toNat)/2
    have eq : z=den*bit.toNat+2*q :=by
      dsimp [q,bit];by_cases h:z%2=1 <;> simp [h,Bool.toNat] <;> omega
    have pull (i : V) : P (atQ den q (k+1) (WalletCutBuyer.step bit st i)) ↔ P (atQ den z k (st i)) :=by
      exact (WalletRationalGerm.child_color odd inv q k bit.toNat (st i)).trans (Iff.of_eq (congrArg (fun w=>P (atQ den w k (st i))) eq.symm))
    exact (pull a).symm.trans ((ih _ (closed bit) q (k+1) (fun i j e=>(pull i).trans ((paid i j e).trans (pull j).symm))).trans (pull b))

#print axioms verify
#print axioms ideal
end CollatzConjecture.WalletRationalScreen
