import Collatz.Community.Ledger.OneFamilySparse12206RawCensus
import Collatz.Community.Ledger.OneFamilySparse12206OddWallet
import Collatz.Community.Ledger.OneFamilySparse12206OppositeSigns

import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse12206OddOriginal
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparse12206OddWallet
open OneFamilySparse12206RawCensus OneFamilySparse12206OddPaths

theorem clear_reduction {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (clear : t%1024 ≠ 764) (below : TriplingAgreementBelowWith V P (B t)) :
    Q P (B t) ↔ (P (9*X t+1) ↔ P (X t)) := by
  obtain ⟨f,d,e⟩ := comparisons_of_table catalogue t clear below
  obtain ⟨l,u⟩ := reduced_ports inv t f d e
  exact ⟨fun h => l.symm.trans (h.trans u),fun h => l.trans (h.trans u.symm)⟩

def adjacent (j : ℕ) := 5281810+4782969*j
def smaller (j : ℕ) := 963442+1594323*j
private theorem two_affine (x d j : ℕ) :
    shortcutStep^[2] (x+4*d*j)=shortcutStep^[2] x+shortcutSlope 2 x*(d*j) := by
  rw [Nat.mul_assoc 4 d j];exact shortcutIterate_add_pow _ _ _

theorem adjacent_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (B (3+4*j))) :
    Q P (B (3+4*j)) ↔ (P (adjacent j) ↔ P (adjacent j+1)) := by
  have reduction := clear_reduction inv (3+4*j) (by omega) below
  have a := OneFamilySparse12206OppositeSigns.label_iterate inv 2 (9*X (3+4*j)+1)
  rw [show (9*X (3+4*j)+1)=21127240+4*4782969*j by unfold X;omega,two_affine,
    show shortcutStep^[2] 21127240=5281810 by decide +kernel,
    show shortcutSlope 2 21127240=1 by decide +kernel] at a
  have aeq : 5281810+1*(4782969*j)=adjacent j := by unfold adjacent;omega
  rw [aeq] at a
  have b := OneFamilySparse12206OppositeSigns.label_iterate inv 2 (X (3+4*j))
  rw [show (X (3+4*j))=2347471+4*531441*j by unfold X;omega,two_affine,
    show shortcutStep^[2] 2347471=5281811 by decide +kernel,
    show shortcutSlope 2 2347471=9 by decide +kernel] at b
  have beq : 5281811+9*(531441*j)=adjacent j+1 := by unfold adjacent;omega
  rw [beq] at b
  rw [show 21127240+4*4782969*j=9*X (3+4*j)+1 by unfold X;omega] at a
  rw [show 2347471+4*531441*j=X (3+4*j) by unfold X;omega] at b
  exact reduction.trans ⟨fun h => a.symm.trans (h.trans b),fun h => a.trans (h.trans b.symm)⟩

theorem smaller_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (B (1+4*j))) :
    Q P (B (1+4*j)) ↔ Q P (smaller j) := by
  have reduction := clear_reduction inv (1+4*j) (by omega) below
  have a := OneFamilySparse12206OppositeSigns.label_iterate inv 2 (9*X (1+4*j)+1)
  rw [show (9*X (1+4*j)+1)=11561302+4*4782969*j by unfold X;omega,two_affine,
    show shortcutStep^[2] 11561302=8670977 by decide +kernel,
    show shortcutSlope 2 11561302=3 by decide +kernel] at a
  have aeq : 8670977+3*(4782969*j)=9*smaller j-1 := by unfold smaller;omega
  rw [aeq] at a
  have b := OneFamilySparse12206OppositeSigns.label_iterate inv 2 (X (1+4*j))
  rw [show (X (1+4*j))=1284589+4*531441*j by unfold X;omega,two_affine,
    show shortcutStep^[2] 1284589=963442 by decide +kernel,
    show shortcutSlope 2 1284589=3 by decide +kernel] at b
  have beq : 963442+3*(531441*j)=smaller j := by unfold smaller;omega
  rw [beq] at b
  rw [show 11561302+4*4782969*j=9*X (1+4*j)+1 by unfold X;omega] at a
  rw [show 1284589+4*531441*j=X (1+4*j) by unfold X;omega] at b
  exact reduction.trans ⟨fun h => (a.symm.trans (h.trans b)).symm,fun h => a.trans (h.symm.trans b.symm)⟩

theorem smaller_over_budget (j : ℕ) (outside : j%16≠8) (live : S (B (1+4*j))) :
    V (B (1+4*j)) < V (smaller j) := by
  have off : ¬ S (smaller j) := by
    intro sp
    have pf := sparse_profile sp
    unfold smaller at pf;omega
  change ¬ sparse Nat.size paperRequests (smaller j)=true at off
  have price : V (smaller j)=9*196609*(smaller j) := by simp [V,rank,off]
  have sourcePrice : V (B (1+4*j)) = B (1+4*j) := rank_at_sparse live
  rw [price,sourcePrice]
  unfold B smaller;omega

#print axioms adjacent_iff
#print axioms smaller_iff
#print axioms smaller_over_budget
theorem original_five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (B (19+64*j))) : Q P (B (19+64*j)) := by
  obtain ⟨_,d,_⟩ := comparisons_of_table catalogue (19+64*j) (by omega) below
  exact valuation_five inv j d

theorem original_sign {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t a m : ℕ)
    (pos : 0 < m) (shell : X t+1=2^(a+4)*m) (sign : (3^(a+2)*m)%4=1)
    (below : TriplingAgreementBelowWith V P (B t)) : Q P (B t) := by
  have base : X t+1=16*(2^a*m) := by simpa [pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using shell
  have clear : t%1024 ≠764 := by unfold X at base;omega
  obtain ⟨f,d,e⟩ := comparisons_of_table catalogue t clear below
  exact all_valuation_sign inv t a m pos shell sign f d e

theorem original_returns {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (route : OneFamilySparse12206OppositeSigns.Route (X t))
    (below : TriplingAgreementBelowWith V P (B t)) : Q P (B t) := by
  obtain ⟨u,hu⟩ := OneFamilySparse12206OppositeSigns.route_divides route
  have clear : t%1024≠764 := by unfold X at hu;omega
  exact (clear_reduction inv t clear below).mpr (OneFamilySparse12206OppositeSigns.route_sound inv route)

#print axioms original_returns
theorem original_opposite {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t a m k : ℕ)
    (pos : 0 < m) (shell : X t+1=2^(a+4)*m) (phase : 3^(a+2)*m=3+4*k)
    (licence : OneFamilySparse12206OppositeSigns.licensed k)
    (below : TriplingAgreementBelowWith V P (B t)) : Q P (B t) := by
  have base : X t+1=16*(2^a*m) := by simpa [pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using shell
  have clear : t%1024 ≠764 := by unfold X at base;omega
  obtain ⟨f,d,e⟩ := comparisons_of_table catalogue t clear below
  obtain ⟨h1,h2⟩ := opposite_ports inv t a m k pos shell phase f d e
  exact h1.trans ((OneFamilySparse12206OppositeSigns.labels inv k licence).trans h2.symm)

#print axioms original_opposite

private theorem odd_forward (n : ℕ) : shortcutStep (2*n+1)=3*n+2 := by
  have h : ¬Even (2*n+1) := by rintro ⟨j,eqn⟩;omega
  simp [shortcutStep,h];omega

/-- The odd exit is a tripling comparison at the exact smaller positive input. -/
theorem odd_exit_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t a m j : ℕ)
    (pos : 0 < m) (shell : X t+1=2^(a+4)*m) (phase : 3^(a+2)*m=7+8*j)
    (below : TriplingAgreementBelowWith V P (B t)) : Q P (B t) ↔ Q P (8+9*j) := by
  have base : X t+1=16*(2^a*m) := by simpa [pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using shell
  have clear : t%1024≠764 := by unfold X at base;omega
  obtain ⟨f,d,e⟩ := comparisons_of_table catalogue t clear below
  have hyp : 3^(a+2)*m=3+4*(1+2*j) := by omega
  obtain ⟨l,u⟩ := opposite_ports inv t a m (1+2*j) pos shell hyp f d e
  have lo := inv (2*(2+3*j)+1);rw [odd_forward] at lo
  have hi := inv (2*(23+27*j)+1);rw [odd_forward] at hi
  rw [show 2*(2+3*j)+1=2+3*(1+2*j) by omega,
      show 3*(2+3*j)+2=8+9*j by omega] at lo
  rw [show 2*(23+27*j)+1=20+27*(1+2*j) by omega,
      show 3*(23+27*j)+2=9*(8+9*j)-1 by omega] at hi
  exact ⟨fun h => lo.symm.trans (l.symm.trans (h.trans (u.trans hi))),
         fun h => l.trans (lo.trans (h.trans (hi.symm.trans u.symm)))⟩

theorem odd_exit_over_budget (t a m j : ℕ) (shell : X t+1=2^(a+4)*m)
    (phase : 3^(a+2)*m=7+8*j) (live : S (B t)) : V (B t) < V (8+9*j) := by
  have off : ¬S (8+9*j) := by
    intro sp
    have pf := sparse_profile sp
    omega
  change ¬sparse Nat.size paperRequests (8+9*j)=true at off
  have price : V (8+9*j)=9*196609*(8+9*j) := by simp [V,rank,off]
  have mult := Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (a+2))
  have size : X t+1=4*(2^(a+2)*m) := by
    rw [shell,show a+4=a+2+2 by omega,pow_add];ring
  have sourcePrice : V (B t) = B t := rank_at_sparse live
  rw [price,sourcePrice]
  unfold X at size
  unfold B
  omega

#print axioms odd_exit_iff
#print axioms odd_exit_over_budget

/-- The published Jacobi residue reader selects the entire valuation-five purchase. -/
theorem literal_five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 31214269594 (2^27*3^6))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨j,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 27 6).mp hit
  have eqn : 31214269594+(2^27*3^6)*j = B (19+64*j) := by unfold B;omega
  rw [eqn] at below ⊢
  exact original_five inv j below

#print axioms literal_five
#print axioms clear_reduction
#print axioms original_five
#print axioms original_sign
end CollatzConjecture.OneFamilySparse12206OddOriginal
