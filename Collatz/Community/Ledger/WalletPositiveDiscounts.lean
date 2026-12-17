import Collatz.Community.Ledger.WalletOwnerSearchWindow
import Collatz.Community.Ledger.WalletProtectedSequence
namespace CollatzConjecture.WalletPositiveDiscounts
open WalletOriginalDiscountIdeal (AnyDiscount)
open WalletOwnerSearchWindow (Eligible)
open Row314CostedPointed (Discounted oldWeight)
open Row314CommonRank (parent)
open OriginalPaidRayResidual (Merged)
open WalletProtectedSequence (fee scale)
abbrev test (n : ℕ) := Discounted (scale n) (fee n) (fun _=>True) (fun _=>True) (fun _=>False)

theorem sound {n c : ℕ} (hit : test n c) : AnyDiscount c :=
  ⟨scale n,fee n,fun _=>True,fun _=>True,fun _=>False,hit⟩

theorem witness {h c n : ℕ} (eligible : Eligible c h) (miss : ¬Merged (parent h)) (within : parent h ≤ n) :
    test n c :=by
  obtain ⟨one,guard,branch,skip,six,used⟩ :=eligible
  have pos : 0<c :=by have := one.1;omega
  have scale_pos : 0<ThreeRow224Closed.scale := by decide
  refine ⟨one,h,guard,⟨Or.inr ⟨branch,True.intro⟩,skip,six,?_,by simp⟩,branch,used,?_⟩
  · exact fun paid=>miss ((WalletProtectedSequence.paid_iff scale_pos guard branch skip within).mp paid)
  · change Row314TariffBottom.weight _ _ _ (parent h) ≤ _
    rw [WalletProtectedSequence.at_owner _ guard branch skip within]
    exact WalletProtectedSequence.minimum n scale_pos pos

theorem pointwise (c : ℕ) : ∃ N,∀ n,N≤n → (AnyDiscount c ↔ test n c) :=by
  classical
  by_cases mark : AnyDiscount c
  · obtain ⟨h,eligible,miss⟩ := (WalletOwnerSearchWindow.characterized c).mp mark
    exact ⟨parent h,fun n hn=>⟨fun _=>witness eligible miss hn,sound⟩⟩
  · exact ⟨0,fun _ _=>⟨fun h=>False.elim (mark h),sound⟩⟩

theorem finite (R : ℕ) : ∃ N,∀ n,N≤n → ∀ c,c≤R → (AnyDiscount c ↔ test n c) :=by
  induction R with
  | zero =>
    obtain ⟨N,hit⟩:=pointwise 0
    refine ⟨N,?_⟩
    intro n hn c hc
    have eq : c=0 := Nat.eq_zero_of_le_zero hc
    rw [eq];exact hit n hn
  | succ R ih =>
    obtain ⟨A,prev⟩ :=ih
    obtain ⟨B,fresh⟩ :=pointwise (R+1)
    refine ⟨max A B,?_⟩
    intro n big c bound
    rcases Nat.lt_or_eq_of_le bound with earlier|rfl
    · exact prev n ((Nat.le_max_left ..).trans big) c (by omega)
    · exact fresh n ((Nat.le_max_right ..).trans big)

theorem positive_tariff (c : ℕ) : AnyDiscount c ↔
    ∃ s f, Row314TariffBottom.Protected s f ∧ (∀ b,0<f b) ∧
      Discounted s f (fun _=>True) (fun _=>True) (fun _=>False) c :=by
  constructor
  · intro hit
    obtain ⟨N,run⟩:=pointwise c
    exact ⟨_,_,WalletProtectedSequence.tariff N,WalletProtectedSequence.positive N,(run N le_rfl).mp hit⟩
  · rintro ⟨s,f,_,_,yes⟩
    exact ⟨s,f,_,_,_,yes⟩

#print axioms witness
#print axioms pointwise
#print axioms finite
#print axioms positive_tariff
end CollatzConjecture.WalletPositiveDiscounts
