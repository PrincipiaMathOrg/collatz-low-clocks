import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314Earlier40FiveTrits
open Row314DirectAffineCoupons
open Row314Shared54Coupons (carry_price priced)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

inductive Slot where | first | second | third | fourth

abbrev native : Form := (364545938020976434,519400496868360192)
abbrev offset (s : Slot) : ℕ := match s with
  | .first => 5054
  | .second => 6398
  | .third => 6974
  | .fourth => 4926
abbrev bits (_ : Slot) := 6
abbrev width (s : Slot) := 2^(bits s)*243
abbrev w (s : Slot) (k : ℕ) := offset s+width s*k
abbrev sourceIndex (v : ℕ) := 367976+524288*v
abbrev tubeIndex (v : ℕ) := 321148848+1162261467*sourceIndex v
abbrev buyer (v : ℕ) := 82+576*(14923+16384*tubeIndex v)
abbrev base : ℕ := 4036138705162619529490
abbrev degree (v : ℕ) := base+Row314CofactorCharge.stride 39 21*v
private theorem ticket {a m n h f : ℕ} {d : Form} {sw : Bool}
    (wallet : ∀ k, stock (val d k)=f*val d k)
    (physical : valid (cut native a m) d n h f sw = true) (k : ℕ) :
    Bought (val native (a+m*k)) := by
  rw [←val_cut]; exact grant (fun j => (wallet j).le) physical k
private theorem wallet0 (k : ℕ) : stock (3708099447683075303873185974322 + 11408855402054064613470328848384 * k) = (3708099447683075303873185974322 + 11408855402054064613470328848384 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_22194,.b41472_22194Path,Row314JointInterior.b41472_22194[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (3708099447683075303873185974322 + 11408855402054064613470328848384 * k) % 301989888 = 463603762 % 301989888
  omega

private theorem bought0 (k : ℕ) : Bought (val native (w .first k)) := by
  apply ticket (a:=5054) (m:=15552) (d:=(3708099447683075303873185974322,11408855402054064613470328848384)) (n:=49) (h:=100) (f:=1) (sw:=true)
  · intro v
    change stock (3708099447683075303873185974322+11408855402054064613470328848384*v) = 1*(3708099447683075303873185974322+11408855402054064613470328848384*v)
    rw [Nat.one_mul]
    exact wallet0 v
  · decide +kernel
private theorem wallet1 (k : ℕ) : stock (4694049914527253727259510689586 + 11408855402054064613470328848384 * k) = (4694049914527253727259510689586 + 11408855402054064613470328848384 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_37042,.b41472_37042Path,Row314JointInterior.b41472_37042[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (4694049914527253727259510689586 + 11408855402054064613470328848384 * k) % 301989888 = 571723570 % 301989888
  omega

private theorem bought1 (k : ℕ) : Bought (val native (w .second k)) := by
  apply ticket (a:=6398) (m:=15552) (d:=(4694049914527253727259510689586,11408855402054064613470328848384)) (n:=49) (h:=100) (f:=1) (sw:=true)
  · intro v
    change stock (4694049914527253727259510689586+11408855402054064613470328848384*v) = 1*(4694049914527253727259510689586+11408855402054064613470328848384*v)
    rw [Nat.one_mul]
    exact wallet1 v
  · decide +kernel
private theorem wallet2 (k : ℕ) : stock (81865601833653283110807959015986 + 182541686432865033815525261574144 * k) = (81865601833653283110807959015986 + 182541686432865033815525261574144 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (81865601833653283110807959015986 + 182541686432865033815525261574144 * k) % 1207959552 = 1579979314 % 1207959552
  omega

private theorem bought2 (k : ℕ) : Bought (val native (w .third k)) := by
  apply ticket (a:=6974) (m:=15552) (d:=(81865601833653283110807959015986,182541686432865033815525261574144)) (n:=49) (h:=104) (f:=1) (sw:=false)
  · intro v
    change stock (81865601833653283110807959015986+182541686432865033815525261574144*v) = 1*(81865601833653283110807959015986+182541686432865033815525261574144*v)
    rw [Nat.one_mul]
    exact wallet2 v
  · decide +kernel
private theorem carry3 (k : ℕ) : stock (6531993298 + 9663676416 * k) = 2^30 * (6531993298 + 9663676416 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (96879538 + 143327232 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_547,.breplace729_547,Row314IndependentOwnOne.replace729_547[30]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(54 + 81 * k),?_⟩
    change (96879538 + 143327232 * k) = 1328050 + 1769472 * (54 + 81 * k)
    omega
  have edge : Row314CarrySix.Edge (96879538 + 143327232 * k) (6531993298 + 9663676416 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_126,Row314FootRank.b243_126[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(85 + 128 * k),?_,?_⟩
    · change (96879538 + 143327232 * k) = 1701298 + 1119744 * (85 + 128 * k)
      omega
    · change (6531993298 + 9663676416 * k) = 114708178 + 75497472 * (85 + 128 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_126,.of243_126,by decide +kernel,Row314FootRank.b243_126[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (6531993298 + 9663676416 * k) % 75497472 = 114708178 % 75497472
    omega
  · exact Or.inr ⟨(96879538 + 143327232 * k), Or.inl unit, edge⟩

private theorem bought3 (k : ℕ) : Bought (val native (w .fourth k)) := by
  apply ticket (a:=4926) (m:=15552) (d:=(225887462701357811114706357970,713053462628379038341895553024)) (n:=49) (h:=96) (f:=1073741824) (sw:=false)
  · intro v
    change stock (225887462701357811114706357970+713053462628379038341895553024*v) = 2^30*(225887462701357811114706357970+713053462628379038341895553024*v)
    rw [show 225887462701357811114706357970+713053462628379038341895553024*v=6531993298+9663676416*(23374899259598492242+73786976294838206464*v) by omega]
    exact carry3 (23374899259598492242+73786976294838206464*v)
  · decide +kernel
theorem funded (s : Slot) (k : ℕ) : Bought (val native (w s k)) := by
  cases s
  · exact bought0 k
  · exact bought1 k
  · exact bought2 k
  · exact bought3 k

theorem original (s : Slot) (k : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (w s k))) :
    ThreeLowPairRank.Q P (buyer (w s k)) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex (w s k)) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex (w s k) := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex (w s k)=val native (w s k) := by
    dsimp [sourceIndex,val,native]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (funded s k)
  rw [←hs]; exact Row314RunOneSourceOriginalClient.selected_stock _

theorem selected_original (s : Slot) (v : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (read : Row314CofactorCharge.reading base 39 21 (offset s) (bits s) 5 (degree v))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (degree v)) :
    ThreeLowPairRank.Q P (degree v) := by
  obtain ⟨k,rt⟩ := (Row314CofactorCharge.decode base 39 21 v (offset s) (bits s) 5).mp read
  change v=w s k at rt
  subst v
  have h : degree (w s k)=buyer (w s k) := by
    dsimp [degree,base,Row314CofactorCharge.stride,buyer,tubeIndex,sourceIndex]; ring
  rw [h] at prior ⊢
  exact original s k inv prior

#print axioms funded
#print axioms original
#print axioms selected_original
end
end CollatzConjecture.Row314Earlier40FiveTrits
