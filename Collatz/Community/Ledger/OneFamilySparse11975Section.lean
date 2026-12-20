import Collatz.Community.Ledger.OneFamilySparseSingleSurvivor
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

namespace CollatzConjecture.OneFamilySparse11975Section
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open OneFamilySparseDeadCylinder
open private resolve_cofactor along outside from Collatz.Community.Ledger.OneFamilySparseSingleSurvivor
open private row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

def ray : RequestRay := ⟨830463,497664,383109850,229582512⟩
def rawBuyer (v : ℕ) := 1459594+2359296*v
def actual (j : ℕ) := 926289380746+3761479876608*j
def issuer (j : ℕ) := 2007909375+8153726976*j
def lower (j : ℕ) := 7727794174+31381059609*j
def upper (j : ℕ) := 208650442673+847288609443*j
def checkRow (r : RequestRay) := decide (r=ray) || rawCheck 1459594 2359296 r

theorem retained_iff_owner (table : paperRequests.all checkRow=true) (v : ℕ)
    (live : S (rawBuyer v)) : ∃ j, rawBuyer v=actual j ∧
      drops (issuer j) (Nat.size (issuer j)) (issuer j)=false := by
  obtain ⟨r,mem,t,_,filed,_,guard⟩ := sparse_iff.mp live
  have ok := List.all_eq_true.mp table r mem
  simp only [checkRow,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · have eq : parent ray t = 1459594+2359296*v := filed
    obtain ⟨j,hj⟩ := resolve_cofactor (g:=144) (m:=16384) (v:=15451) (u:=4033)
      eq (by decide) (by decide) (by decide) (by decide) (by decide)
    subst t
    have x : source ray (4033+16384*j)=issuer j := by dsimp [source,ray,issuer];omega
    have y : parent ray (4033+16384*j)=actual j := by dsimp [parent,ray,actual];omega
    exact ⟨j,filed.symm.trans y,by simpa only [x] using guard⟩
  · have hit : parent r t = 1459594+2359296*v := filed
    have drop := OneFamilySparseDeadCylinder.sound dead hit
    exact False.elim (Bool.noConfusion (drop.symm.trans guard))

theorem physical {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    Q P (actual j) ↔ (P (lower j) ↔ P (upper j)) := by
  have a := row 926289380746 3761479876608 18 7727794174 31381059609 j (by decide) (by decide +kernel)
  have b := row 8336604426713 33853318889472 18 208650442673 847288609443 j (by decide) (by decide +kernel)
  have la : P (actual j) ↔ P (lower j) := (along inv 18 (actual j)).trans (Iff.of_eq (congrArg P a))
  have ub : P (9*actual j-1) ↔ P (upper j) := by
    rw [show 9*actual j-1=8336604426713+33853318889472*j by dsimp [actual];omega]
    exact (along inv 18 _).trans (Iff.of_eq (congrArg P b))
  change (P (actual j) ↔ P (9*actual j-1)) ↔ _
  exact ⟨fun q => la.symm.trans (q.trans ub), fun q => la.trans (q.trans ub.symm)⟩

theorem reduce_original (table : paperRequests.all checkRow=true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (settle : ∀ j, drops (issuer j) (Nat.size (issuer j)) (issuer j)=false →
      TriplingAgreementBelowWith V P (actual j) → (P (lower j) ↔ P (upper j)))
    (v : ℕ) (below : TriplingAgreementBelowWith V P (rawBuyer v)) : Q P (rawBuyer v) := by
  by_cases live : S (rawBuyer v)
  · obtain ⟨j,same,guard⟩ := retained_iff_owner table v live
    rw [same] at below ⊢
    exact (physical inv j).mpr (settle j guard below)
  · exact outside (by dsimp [rawBuyer];omega) inv below live

#print axioms retained_iff_owner
#print axioms physical
#print axioms reduce_original
end CollatzConjecture.OneFamilySparse11975Section
