import Collatz.Community.Ledger.HeightOneUnequalClocks
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

namespace CollatzConjecture.HeightOneCarrierWallet
open Function TriplingOneFamilySparseRequests OneFamilyChainEndToEnd

/-- Both physical ports land on the same positive carrier. The port clocks
coincide; the carrier is allowed its own clock. -/
theorem paired (a l u t d z : ℕ) (pos : 0 < a) :
    ∃ r e h k : ℕ, ∀ j : ℕ, let i := t+2^d*3^z*(r+2^e*j)
      let B := a+2^l*3^u*i
      shortcutStep^[h] B=shortcutStep^[k] (i+1) ∧
      shortcutStep^[h] (9*B-1)=shortcutStep^[k] (i+1) := by
  obtain ⟨q,f,h,first⟩ := HeightOneRelativeWords.mixed a (9*a-1) 1 l u (u+2) t d z (by decide)
  obtain ⟨r,e,k,c,second⟩ := HeightOneUnequalClocks.carrier (d+f) z (t+2^d*3^z*q) l u a
  refine ⟨q+2^f*r,f+e,h+k,h+c,?_⟩;intro j;dsimp only
  let i := t+2^d*3^z*(q+2^f*r+2^(f+e)*j)
  have ix : i=t+2^d*3^z*(q+2^f*(r+2^e*j)) := by dsimp[i];rw [pow_add];ring
  have iy : i=t+2^d*3^z*q+2^(d+f)*3^z*(r+2^e*j) := by dsimp[i];rw [pow_add,pow_add];ring
  let B := a+2^l*3^u*i
  have meet : shortcutStep^[h] B=shortcutStep^[h] (9*B-1) := by
    have one:=first (r+2^e*j);dsimp only at one
    rw [←ix] at one
    have id : (9*a-1)+2^l*3^(u+2)*i=9*B-1 := by
      dsimp[B];rw [pow_add]
      have rearr : 2^l*(3^u*3^2)*i=9*(2^l*3^u*i) := by ring
      rw [rearr,Nat.mul_add];omega
    simpa only [mul_one,id] using one
  have toCarrier : shortcutStep^[k] B=shortcutStep^[c] (i+1) := by
    dsimp [B];rw [iy];exact second j
  change shortcutStep^[h+k] B=shortcutStep^[h+c] (i+1) ∧
    shortcutStep^[h+k] (9*B-1)=shortcutStep^[h+c] (i+1)
  constructor
  · simp only [iterate_add_apply,toCarrier]
  · rw [Nat.add_comm h k,iterate_add_apply,←meet,←iterate_add_apply,Nat.add_comm k h,
        iterate_add_apply,iterate_add_apply,toCarrier]

private theorem iter_labels (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => exact Iff.rfl
  | succ k ih => rw [iterate_succ_apply];exact (inv n).trans (ih _)

/-- The original Sparse interval at the actual buyer pays the carrier. -/
theorem purchased {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B i h k : ℕ} (below : TriplingAgreementBelowWith V P B)
    (cash : 196609*(i+1) ≤ B)
    (lo : shortcutStep^[h] B=shortcutStep^[k] (i+1))
    (hi : shortcutStep^[h] (9*B-1)=shortcutStep^[k] (i+1)) :
    (P B ↔ P 1) ∧ (P (9*B-1) ↔ P 1) := by
  have floor : B ≤ V B := by unfold V rank;split <;> omega
  have wallet := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (Nat.succ_pos i) (cash.trans floor)
  have onCarrier := (iter_labels P inv k (i+1)).symm.trans wallet
  constructor
  · exact (iter_labels P inv h B).trans (lo ▸ onCarrier)
  · exact (iter_labels P inv h (9*B-1)).trans (hi ▸ onCarrier)

#print axioms paired
#print axioms purchased
end CollatzConjecture.HeightOneCarrierWallet
