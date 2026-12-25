import Collatz.Community.Ledger.WalletProfileSlopes
namespace CollatzConjecture.WalletOptimalPruning
open WalletWholeH1 (b low high)
open WalletWholePairBook (start coeff)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option cbv.maxSteps 1800000
def Slot (q C : ℕ) :=shortcutSlope 16 (low q)=81 ∧ shortcutSlope 16 (high q)=9 ∧
    shortcutStep^[16] (low q)=shortcutStep^[16] (high q) ∧ 65536*shortcutStep^[16] (low q)=81*low q+C
instance (q C : ℕ) : Decidable (Slot q C):=by unfold Slot;infer_instance
def Excess (k q : ℕ) :=243 ≤ shortcutSlope k (low q) ∨ 27 ≤ shortcutSlope k (high q)
instance (k q : ℕ) : Decidable (Excess k q):=by unfold Excess;infer_instance
def classification (q : ℕ) :=(∃ k≤16,Excess k q) ∨ Slot q 266 ∨ Slot q 356 ∨ Slot q 820
private theorem shift_slot {r C : ℕ} (pick : Slot r C) (n : ℕ) : Slot (r+2^16*n) C:=by
  obtain ⟨sl,sh,match_,eq⟩:=pick
  obtain ⟨wl,ll⟩:=WalletProfileSlopes.profile false r 16 n
  obtain ⟨wh,lh⟩:=WalletProfileSlopes.profile true r 16 n
  change shortcutStep^[16] (low (r+2^16*n))=shortcutStep^[16] (low r)+shortcutSlope 16 (low r)*(729*n) at wl
  change shortcutStep^[16] (high (r+2^16*n))=shortcutStep^[16] (high r)+shortcutSlope 16 (high r)*(6561*n) at wh
  have line : low (r+2^16*n)=low r+2^16*(729*n):=WalletProfileSlopes.line false r 16 n
  refine ⟨ll.trans sl,lh.trans sh,?_,?_⟩
  · rw [wl,wh,sl,sh,match_];ring
  · rw [wl,sl,line,Nat.mul_add 65536,eq];ring
private theorem shift_early {r k : ℕ} (h : Excess k r) (n : ℕ) : Excess k (r+2^k*n) :=by
  rcases h with lo|hi
  · left;exact ((WalletProfileSlopes.profile false r k n).2.symm ▸ lo)
  · right;exact ((WalletProfileSlopes.profile true r k n).2.symm ▸ hi)
def test (j r : ℕ) : ℕ→Bool
  | 0 =>decide (Excess j r ∨ Slot r 266 ∨ Slot r 356 ∨ Slot r 820)
  | n+1 =>if Excess j r then true else test (j+1) r n && test (j+1) (r+2^j) n
private theorem sound (n r j : ℕ) (depth : j+n=16) (hit : test j r n=true) (p : ℕ) : classification (r+2^j*p) :=by
  induction n generalizing r j p with
  | zero=>
    have je : j=16:=by omega
    subst j
    have ok:=of_decide_eq_true hit
    rcases ok with ex|a|b|c
    · exact Or.inl ⟨16,le_rfl,shift_early ex p⟩
    · exact Or.inr (Or.inl (shift_slot a p))
    · exact Or.inr (Or.inr (Or.inl (shift_slot b p)))
    · exact Or.inr (Or.inr (Or.inr (shift_slot c p)))
  | succ n ih=>
    by_cases ex : Excess j r
    · exact Or.inl ⟨j,by omega,shift_early ex p⟩
    simp only [test,if_neg ex,Bool.and_eq_true] at hit
    rcases Nat.even_or_odd p with even|odd
    · obtain ⟨w,hw⟩:=even
      have sub:=ih r (j+1) (by omega) hit.1 w
      rw [show r+2^j*p=r+2^(j+1)*w by rw [hw,pow_succ];ring];exact sub
    · obtain ⟨w,hw⟩:=odd
      have sub:=ih (r+2^j) (j+1) (by omega) hit.2 w
      rw [show r+2^j*p=(r+2^j)+2^(j+1)*w by rw [hw,pow_succ];ring];exact sub
theorem certified : test 0 0 16=true :=by decide_cbv
theorem classify (q : ℕ) : classification q:=by simpa using sound 16 0 0 rfl certified q
#print axioms classify
end CollatzConjecture.WalletOptimalPruning
