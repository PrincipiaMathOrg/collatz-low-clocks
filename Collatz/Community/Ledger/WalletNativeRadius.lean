import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.WalletMonotoneBatch00
import Collatz.Community.Ledger.WalletMonotoneBatch05
import Collatz.Community.Ledger.WalletMonotoneBatch10
import Collatz.Community.Ledger.WalletMonotoneBatch15
import Collatz.Community.Ledger.WalletMonotoneBatch20
namespace CollatzConjecture.WalletMonotoneBatches
open WalletRawOwnerShapes (Checks join)
theorem audit : Checks Row314CompFiveGraph.book :=
  (join (join (join (join safe0 (join safe1 safe2)) (join safe3 (join safe4 safe5))) (join (join safe6 (join safe7 safe8)) (join (join safe9 safe10) (join safe11 safe12)))) (join (join (join safe13 (join safe14 safe15)) (join safe16 (join safe17 safe18))) (join (join safe19 (join safe20 safe21)) (join (join safe22 safe23) (join safe24 safe25)))))
#print axioms audit
end CollatzConjecture.WalletMonotoneBatches

namespace CollatzConjecture.WalletMonotoneBatches
open Row314CommonRank (parent)
open ThreeHeightSixGateCertificates (value)
theorem actual {h c : ℕ} (used : Row314CostedPointed.terminal h c) (five : h%8=7) :
    2*parent h≤9*c+2 :=by
  obtain ⟨z,pick,atGate,_⟩:=used
  obtain ⟨w,kw,hd,form,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
  obtain rfl : z=w := Option.some.inj (pick.symm.trans kw)
  have x:=WalletMonotoneTerminal.bound (WalletNestedGrowth.base (WalletRawOwnerShapes.base audit)) atGate z.claim hd
  rw [form] at x
  unfold parent;omega

theorem direct_or_growth {h c : ℕ} (used : Row314CostedPointed.terminal h c) (five : h%8=7) :
    (∃ z,Row314CompFiveLocate.pick (h/8)=some z ∧ WalletNestedGrowth.Direct Row314CompFiveGraph.book z.index z.parameter c)
    ∨ 1024*parent h≤27*c :=by
  obtain ⟨z,pick,use,_⟩:=used
  obtain ⟨w,kw,hd,form,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
  obtain rfl : z=w := Option.some.inj (pick.symm.trans kw)
  rcases (WalletNestedGrowth.statement (WalletRawOwnerShapes.base audit) use z.claim hd).2 with direct|growth
  · exact Or.inl ⟨z,pick,direct⟩
  · right
    rw [form] at growth
    unfold parent;omega

theorem raw_shape {h c : ℕ} (used : Row314CostedPointed.terminal h c) (five : h%8=7)
    (cost : 64*c+18≤81*parent h) :
    ∃ z w, Row314CompFiveLocate.pick (h/8)=some z ∧ w∈WalletRawOwnerShapes.shapes ∧
      w.index=z.index ∧ parent h=w.a+w.s*z.parameter ∧ c=w.b+w.m*z.parameter :=by
  rcases direct_or_growth used five with ⟨z,pick,direct⟩|growth
  · obtain ⟨w,kw,hd,form,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
    obtain rfl : z=w := Option.some.inj (pick.symm.trans kw)
    have own : value z.claim.form z.parameter=parent h :=by rw [form];unfold parent;omega
    obtain ⟨l,hit,idx,owner,term⟩:=WalletRawOwnerShapes.classify audit hd direct
      (by rw [own];unfold parent;omega) (by rwa [own])
    exact ⟨z,l,pick,hit,idx,own.symm.trans owner,term⟩
  · have pos : 0<parent h :=by unfold parent;omega
    omega
#print axioms raw_shape

#print axioms direct_or_growth

#print axioms actual
end CollatzConjecture.WalletMonotoneBatches
