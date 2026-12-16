import Collatz.Community.Ledger.WalletOptimal379
import Collatz.Community.Ledger.WalletAffineTrail
namespace CollatzConjecture.WalletOptimal379Cert
open AffineMergeChecker WalletOptimal379 WalletAffineTrail
def d (i : ℕ) : Aff :=⟨1,slope i⟩
def helpers : List Aff :=(List.range 13).map d

set_option maxRecDepth 10000 in
private theorem leaves : Aff.step^[369] root=d 0 ∧ Aff.step^[408] root.nine=d 13 :=
  by decide +kernel

private theorem costs : ∀ i : Fin 13,
  (d i).nine.s%8=0 ∧ Aff.step^[3] (d i).nine=d (i+1) ∧ helpers.getD i z0=d i :=by decide +kernel

theorem chain (i : ℕ) (bound : i≤13) : Trail helpers (d 0) (d i) :=by
  induction i with
  | zero=>exact .refl _
  | succ i ih=>
    have hi : i<13 :=by omega
    obtain ⟨modulo,tip,idx⟩:=costs ⟨i,hi⟩
    apply append (ih (by omega))
    apply Trail.pay i (by simp [helpers];exact hi) idx.symm (by change 1≤1;decide)
    rw [←tip]
    apply steps;exact Nat.dvd_of_mod_eq_zero modulo

theorem accepted : ∃ cert,checkRoot helpers root cert=true :=by
  apply exists_cert (g:=d 13)
  · apply append _ (chain 13 (by decide))
    rw [←leaves.1]
    apply steps;decide +kernel
  · rw [←leaves.2]
    apply steps;decide +kernel

theorem sharp : helpers.length=13 ∧ (∃ cert,checkRoot helpers root cert=true) ∧
    ∀ H : List Aff,(∀ f∈H,0<f.s ∧ f.a=1) → (∃ cert,checkRoot H root cert=true) → 13≤H.length :=by
  refine ⟨by simp [helpers],accepted,?_⟩
  rintro H h ⟨cert,c⟩
  exact minimum cert c h

#print axioms accepted
#print axioms sharp
end CollatzConjecture.WalletOptimal379Cert
