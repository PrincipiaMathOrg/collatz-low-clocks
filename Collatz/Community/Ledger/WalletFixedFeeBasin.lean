import Collatz.Community.Ledger.Row314CostedPointed
namespace CollatzConjecture.WalletFixedFeeBasin
open Row314CommonRank (parent Guard Paid)
open Row314CostedPointed (oldWeight Discounted cap)
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

def One (n : ℕ) : Prop := ∃ j : ℕ,shortcutStep^[j] n=1

theorem meet {a b : ℕ} (ha : One a) (hb : One b) : Row314SmallerTransfers.Meets a b :=by
  obtain ⟨i,ia⟩:=ha
  obtain ⟨j,jb⟩:=hb
  exact ⟨i,j,ia.trans jb.symm⟩

theorem donor {W : ℕ → ℕ} {d h : ℕ} (dp : 0<d) (unit : d%9=1)
    (ld : One d) (ud : One (9*d-1)) (cheap : W d<W (parent h))
    (lo : One (parent h)) (hi : One (9*parent h-1)) : Paid W h :=
  Or.inr (Or.inr (Or.inl ⟨d,dp,unit,cheap,meet lo ld,meet hi ud⟩))

theorem floor {s : ℕ} {f : ℕ → ℕ} {h : ℕ} (guard : Guard h) (pos : 0<f (parent h)) :
    parent h ≤ oldWeight s f (parent h) :=by
  change _ ≤ ThreeRow314Price.weight _ _ _ _
  rw [ThreeRow314Price.at_open314 (live_of_guard guard) (by unfold parent;omega)]
  exact Nat.le_mul_of_pos_left _ pos

theorem terminal_cap {c h : ℕ} (used : Row314CostedPointed.terminal h c) : c ≤ cap*parent h :=by
  obtain ⟨z,hz,_,cost⟩:=used
  obtain ⟨z',hz',_,_,bound⟩:=Row314CompFiveLocate.pick_spec (h/8)
  obtain rfl:=Option.some.inj (hz.symm.trans hz')
  exact cost.trans (Nat.mul_le_mul_right _ bound)

theorem marked {s d c : ℕ} {fee : ℕ → ℕ} {F Keep Extra : ℕ → Prop}
    (fees : ∀ h,0<fee (parent h)) (dp : 0<d) (unit : d%9=1)
    (ld : One d) (ud : One (9*d-1)) (hit : Discounted s fee F Keep Extra c) :
    c≤cap*oldWeight s fee d ∨ ∃ h,Row314CostedPointed.terminal h c ∧
      (¬One (parent h) ∨ ¬One (9*parent h-1)) :=by
  classical
  obtain ⟨_,h,guard,res,_,used,_⟩:=hit
  by_cases affordable : oldWeight s fee d<parent h
  · right
    refine ⟨h,used,?_⟩
    by_contra! both
    exact res.2.2.2.1 (donor dp unit ld ud (affordable.trans_le (floor guard (fees h))) both.1 both.2)
  · left
    exact (terminal_cap used).trans (Nat.mul_le_mul_left _ (Nat.le_of_not_gt affordable))

private theorem zero_guard : Guard 0 :=by
  rintro (a|b|⟨i,w,eq,_⟩)
  · norm_num at a
  · norm_num at b
  · change 3*82=278+4^(i+11)*w at eq;omega

theorem at82 (s : ℕ) (f : ℕ → ℕ) : oldWeight s f 82=f 82*82 :=by
  exact ThreeRow314Price.at_open314 (live_of_guard zero_guard) (by decide)

theorem local_counterexample {s c : ℕ} {fee : ℕ → ℕ} {F Keep Extra : ℕ → Prop}
    (fees : ∀ h,0<fee (parent h)) (hit : Discounted s fee F Keep Extra c)
    (far : cap*(fee 82*82)<c) :
    ∃ h,Row314CostedPointed.terminal h c ∧ (¬One (parent h) ∨ ¬One (9*parent h-1)) :=by
  have divide:=marked fees (d:=82) (by decide) (by decide) ⟨70,by decide +kernel⟩
    ⟨89,by decide +kernel⟩ hit
  rw [at82] at divide
  exact divide.resolve_left (Nat.not_le_of_lt far)

theorem uniform_scale {s c : ℕ} {fee : ℕ → ℕ} {F Keep Extra : ℕ → Prop}
    (tariff : Row314TariffBottom.Protected s fee) (fees : ∀ h,0<fee (parent h))
    (hit : Discounted s fee F Keep Extra c) (far : cap*(s*Row314CompSixRank.price 82*82)<c) :
    ∃ n,0<n ∧ ¬One n :=by
  have ub:=Nat.mul_le_mul_left cap (Nat.mul_le_mul_right 82 (tariff.dominated 82))
  obtain ⟨h,_,bad|bad⟩:=local_counterexample fees hit (ub.trans_lt far)
  · exact ⟨_,by unfold parent;omega,bad⟩
  · exact ⟨_,by unfold parent;omega,bad⟩

#print axioms donor
#print axioms marked
#print axioms local_counterexample
#print axioms uniform_scale
end CollatzConjecture.WalletFixedFeeBasin
