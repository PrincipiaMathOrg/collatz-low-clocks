import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Common2109ClosingBuyer
open Row314DirectAffineCoupons
open Row314Shared54Coupons (carry_price)
open Row314RunOneSourceOriginalClient (Witness)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
abbrev source (s : ℕ) := 273737926450+990677827584*s
abbrev tube (s : ℕ) := 321148848+1162261467*s
abbrev buyer (s : ℕ) := 82+576*(14923+16384*tube s)

private theorem pay_source {P : ℕ → Prop} (inv : ∀ k, P k ↔ P (shortcutStep k))
    (s : ℕ) (w : Witness (source s)) (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) :
    ThreeLowPairRank.Q P (buyer s) := by
  apply Row314RunOneSourceOriginalClient.consume (tube s) _ inv prior
  intro h v hs phase
  have eqn : v=s := by dsimp [tube] at phase; omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness hs (Row314RunOneSourceOriginalClient.selected_stock _) w

private theorem carry0 (k : ℕ) : stock (43326135050933466873279855934930 + 365083372865730067631050523148288 * k) = 2^30 * (43326135050933466873279855934930 + 365083372865730067631050523148288 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (7711121204133422204741458734514 + 64976996782011039868905232269312 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_713,.breplace729_713,Row314IndependentOwnOne.replace729_713[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(1936829166901117572484008 + 16320498564797493858533376 * k),?_⟩
    change (7711121204133422204741458734514 + 64976996782011039868905232269312 * k) = 7876018 + 3981312 * (1936829166901117572484008 + 16320498564797493858533376 * k)
    omega
  have edge : Row314CarrySix.Edge (7711121204133422204741458734514 + 64976996782011039868905232269312 * k) (43326135050933466873279855934930 + 365083372865730067631050523148288 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b729_494,Row314FootRank.b729_494[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(2295501234845768974795862 + 19342813113834066795298816 * k),?_,?_⟩
    · change (7711121204133422204741458734514 + 64976996782011039868905232269312 * k) = 5636530 + 3359232 * (2295501234845768974795862 + 19342813113834066795298816 * k)
      omega
    · change (43326135050933466873279855934930 + 365083372865730067631050523148288 * k) = 31669714 + 18874368 * (2295501234845768974795862 + 19342813113834066795298816 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b729_494,.of729_494,by decide +kernel,Row314FootRank.b729_494[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (43326135050933466873279855934930 + 365083372865730067631050523148288 * k) % 18874368 = 31669714 % 18874368
    omega
  · exact Or.inr ⟨(7711121204133422204741458734514 + 64976996782011039868905232269312 * k), Or.inl unit, edge⟩


private theorem bought0 (k : ℕ) : Witness (source (5356706897256+45137758519296*k)) := by
  have addr : source (5356706897256+45137758519296*k) = val (5306770751978076908635954,44716976551907349825060864) k := by dsimp [source,val]; omega
  rw [addr]
  apply grant (s:=(5306770751978076908635954,44716976551907349825060864)) (d:=(43326135050933466873279855934930,365083372865730067631050523148288)) (hs:=44) (hd:=105) (fee:=2^30) (cross:=false)
  · intro j
    exact (carry0 j).le
  · decide +kernel

theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (5356706897256+45137758519296*k))) :
    ThreeLowPairRank.Q P (buyer (5356706897256+45137758519296*k)) :=
  pay_source inv _ (bought0 k) prior

#print axioms original
end CollatzConjecture.Row314Common2109ClosingBuyer
