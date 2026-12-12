import Collatz.Community.Ledger.TwoHelperCatalogCarry
import Collatz.Community.Ledger.TwoHelperBook
import Collatz.Community.Ledger.Row314MiddleRaise

/-! # Row 34 two-helper piece `t = 19537 + 41472 u`: one buyer for both helpers

Source: findings n-96210f4d48 (@mali). On the raw TwoHelperBook row 34 restricted to
`t = 19537 + 41472 u`, the caller `B u` and helpers `D u`, `E u` are
`B u = 755230299236146 + 1603087953297408 u`, `D u = 9451038347794 + 20061226008576 u`,
`E u = 340237380520594 + 722204136308736 u`. Both helpers are LegacyH1 seeds of
`CompanionBook.of729_406` (gates 0 and 1) at parameter `27817 + 59049 u`, carried by the single
edge `Row314CarrySix.Book.b729_406` from `buyer u = 93448987570 + 198359290368 u`.

* `shields`: `R (buyer u) → Shield R (D u) ∧ Shield R (E u)`.
* `receipt29`, `receipt65`, `receipt112`, `receipt1013`: `SixDonor (buyer u)` on
  `u ≡ 29 (mod 32)` (the existing catalogue annulus) and on `u ≡ 65, 112, 1013 (mod 1024)`.
* `buys`: the two-helper purchase at `TwoHelperCatalogCarry.W R A X G L` for every `u` with
  `R (buyer u)` off the Floor.
* `buys_middle`: the same purchase at `Row314MiddleRaise.weight F L` for every promotion set `F`
  (in particular at the Buyer rank, `Row314BuyerFootprints.weight L = Row314MiddleRaise.weight (Allowed L) L`),
  for every `u` with `CheapSix (buyer u)` and `B u` off the `LowDonors` Floor.
-/

namespace CollatzConjecture.Row314TwoHelperRow34
open Row314FootRank Row314IndependentOwnOne Row314JointOwnOne
open Row314TwoFamilyIndependentOne (SixDonor)
set_option maxRecDepth 36000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

def B (u : ℕ) := 755230299236146+1603087953297408*u
def D (u : ℕ) := 9451038347794+20061226008576*u
def E (u : ℕ) := 340237380520594+722204136308736*u
def buyer (u : ℕ) := 93448987570+198359290368*u
def param (u : ℕ) := 27817+59049*u

/-! ## (0) alignment with the raw book row -/

private theorem rb : (TwoHelperBook.row 34).b = 33314678578 := by decide +kernel
private theorem rbs : (TwoHelperBook.row 34).bs = 38654705664 := by decide +kernel
private theorem rd : (TwoHelperBook.row 34).d = 416903698 := by decide +kernel
private theorem rds : (TwoHelperBook.row 34).ds = 483729408 := by decide +kernel
private theorem re : (TwoHelperBook.row 34).e = 15008533138 := by decide +kernel
private theorem res : (TwoHelperBook.row 34).es = 17414258688 := by decide +kernel

theorem align (u : ℕ) :
    TwoHelperBook.B 34 (19537+41472*u) = B u ∧ TwoHelperBook.D 34 (19537+41472*u) = D u ∧
    TwoHelperBook.E 34 (19537+41472*u) = E u := by
  refine ⟨?_, ?_, ?_⟩
  · unfold TwoHelperBook.B B; rw [rb, rbs]; omega
  · unfold TwoHelperBook.D D; rw [rd, rds]; omega
  · unfold TwoHelperBook.E E; rw [re, res]; omega

/-! ## (1) both helpers are in the CarrySix Shield whenever the common buyer is -/

theorem shieldD {R : ℕ→Prop} (u : ℕ) (on : R (buyer u)) :
    Row314CarrySixShield.Shield R (D u) := by
  have g : D u=529043986+339738624*param u := by unfold D param;omega
  have d : buyer u=5231026+3359232*param u := by unfold buyer param;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold D;omega,b729_406,.of729_406,by decide +kernel,
      b729_406[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (D u)%339738624=529043986%339738624
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyer u,on,_,_,Row314CarrySix.Book.b729_406,
      b729_406[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),param u,d,g⟩

theorem shieldE {R : ℕ→Prop} (u : ℕ) (on : R (buyer u)) :
    Row314CarrySixShield.Shield R (E u) := by
  have g : E u=19045583506+12230590464*param u := by unfold E param;omega
  have d : buyer u=5231026+3359232*param u := by unfold buyer param;omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by unfold E;omega,b729_406,.of729_406,by decide +kernel,
      b729_406[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (E u)%12230590464=19045583506%12230590464
    rw [g];simp [Nat.add_mod]
  · refine Or.inr ⟨buyer u,on,_,_,Row314CarrySix.Book.b729_406,
      b729_406[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),param u,d,g⟩

theorem shields {R : ℕ→Prop} (u : ℕ) (on : R (buyer u)) :
    Row314CarrySixShield.Shield R (D u) ∧ Row314CarrySixShield.Shield R (E u) :=
  ⟨shieldD u on, shieldE u on⟩

/-! ## (2) receipts: the common buyer is a SixDonor on four classes of `u` -/

theorem receipt29 (w : ℕ) : SixDonor (buyer (29+32*w)) := by
  refine ⟨by unfold buyer;omega,replace729_92,Row314TwoFamilyIndependentOne.Used.breplace729_92,
    replace729_92[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),1468326+1594323*w,?_⟩
  change buyer (29+32*w)=4484530+3981312*(1468326+1594323*w)
  unfold buyer;omega

theorem receipt65 (w : ℕ) : SixDonor (buyer (65+1024*w)) := by
  refine ⟨by unfold buyer;omega,tickets81_24,Row314TwoFamilyIndependentOne.Used.btickets81_24,
    tickets81_24[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),2752261+43046721*w,?_⟩
  change buyer (65+1024*w)=6124978+4718592*(2752261+43046721*w)
  unfold buyer;omega

theorem receipt112 (w : ℕ) : SixDonor (buyer (112+1024*w)) := by
  refine ⟨by unfold buyer;omega,replace243_129,Row314TwoFamilyIndependentOne.Used.breplace243_129,
    replace243_129[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),4728038+43046721*w,?_⟩
  change buyer (112+1024*w)=7226290+4718592*(4728038+43046721*w)
  unfold buyer;omega

theorem receipt1013 (w : ℕ) : SixDonor (buyer (1013+1024*w)) := by
  refine ⟨by unfold buyer;omega,replace2187_2059,Row314TwoFamilyIndependentOne.Used.breplace2187_2059,
    replace2187_2059[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),4733787+4782969*w,?_⟩
  change buyer (1013+1024*w)=124919218+42467328*(4733787+4782969*w)
  unfold buyer;omega

/-! ## (3) the purchase -/

theorem residues (u : ℕ) :
    B u%2304=2098 ∧ B u%9437184=1419058 ∧ D u%576=82 ∧ E u%576=82 ∧
    0<D u ∧ D u%9=1 ∧ 0<E u ∧ E u%9=1 ∧ D u<B u ∧ E u<B u := by
  unfold B D E; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem ordinary (u : ℕ) : ¬Row314OwnThreeFourFive.Raised (B u) := by
  have h := (residues u).2.1
  unfold Row314OwnThreeFourFive.Raised
  omega

theorem path (u : ℕ) :
    TwoHelperPath.Path (B u) (D u) (E u) (TwoHelperBook.row 34).da (TwoHelperBook.row 34).ea := by
  have c := TwoHelperBook.contacts 34 (19537+41472*u)
  obtain ⟨b,d,e⟩ := align u
  rw [b,d,e] at c
  exact c

/-- The purchase at the catalogue-carry weight, for every `u` whose common buyer is in `R`. -/
theorem buys {R A X : ℕ→Prop} (G : ℕ→ℕ) (L : ℕ) (u : ℕ) (on : R (buyer u))
    {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (off : ¬Row314StratifiedPrice.Floor A (B u))
    (below : TriplingAgreementBelowWith (TwoHelperCatalogCarry.W R A X G L) P (B u)) :
    TwoHelperRankReplay.Q P (B u) := by
  obtain ⟨five,_,d576,e576,dp,d9,ep,e9,dl,el⟩ := residues u
  have wd := TwoHelperCatalogCarry.at_one (R:=R) (A:=A) (X:=X) G L _ d576 (shieldD u on)
  have we := TwoHelperCatalogCarry.at_one (R:=R) (A:=A) (X:=X) G L _ e576 (shieldE u on)
  have wb := TwoHelperCatalogCarry.at_five_off_floor (R:=R) (X:=X) G L _ five (ordinary u) off
  have fund : max (TwoHelperCatalogCarry.W R A X G L (D u)) (TwoHelperCatalogCarry.W R A X G L (E u)) <
      TwoHelperCatalogCarry.W R A X G L (B u) := by
    rw [wd, we]
    refine lt_of_lt_of_le ?_ wb
    rcases le_total (D u) (E u) with h | h
    · rw [max_eq_right (Nat.mul_le_mul_left _ h)]
      calc 2^30*E u < 2^65*E u := (Nat.mul_lt_mul_right ep).2 (by norm_num)
        _ ≤ 2^65*B u := Nat.mul_le_mul_left _ el.le
    · rw [max_eq_left (Nat.mul_le_mul_left _ h)]
      calc 2^30*D u < 2^65*D u := (Nat.mul_lt_mul_right dp).2 (by norm_num)
        _ ≤ 2^65*B u := Nat.mul_le_mul_left _ dl.le
  exact TwoHelperPath.buy inv (path u) dp d9 ep e9 fund below

/-- The same purchase on the four receipt classes, for any `R` containing `SixDonor`. -/
theorem buys_receipt {R A X : ℕ→Prop} (G : ℕ→ℕ) (L : ℕ) (includes : ∀ n, SixDonor n → R n)
    (u : ℕ) (cls : u%32=29 ∨ u%1024=65 ∨ u%1024=112 ∨ u%1024=1013)
    {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (off : ¬Row314StratifiedPrice.Floor A (B u))
    (below : TriplingAgreementBelowWith (TwoHelperCatalogCarry.W R A X G L) P (B u)) :
    TwoHelperRankReplay.Q P (B u) := by
  have on : R (buyer u) := by
    apply includes
    rcases cls with h | h | h | h
    · have e : u = 29+32*(u/32) := by omega
      rw [e]; exact receipt29 _
    · have e : u = 65+1024*(u/1024) := by omega
      rw [e]; exact receipt65 _
    · have e : u = 112+1024*(u/1024) := by omega
      rw [e]; exact receipt112 _
    · have e : u = 1013+1024*(u/1024) := by omega
      rw [e]; exact receipt1013 _
  exact buys G L u on inv off below

/-! ## The purchase at every Middle promotion rank (including the current Buyer rank) -/

private theorem not_promoted {F : ℕ → Prop} {n : ℕ} (one : n%576=82) :
    ¬Row314MiddleRaise.Promoted F n := fun h => by have := h.1; omega

/-- At `Row314MiddleRaise.weight F L` for every `F` (the Buyer rank is `F = Allowed L`): for every
`u` whose common buyer is in `CheapSix` and whose caller is off the `LowDonors` Floor, agreement
below `B u` buys `B u`. -/
theorem buys_middle (F : ℕ → Prop) (L u : ℕ) (on : Row314TwoFamilyIndependentFootprints.CheapSix (buyer u))
    {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (off : ¬Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (B u))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight F L) P (B u)) :
    TwoHelperRankReplay.Q P (B u) := by
  obtain ⟨five,_,d576,e576,dp,d9,ep,e9,dl,el⟩ := residues u
  have wd : Row314MiddleRaise.weight F L (D u) = 2^30*D u :=
    (Row314MiddleRaise.weight_eq (not_promoted d576) L).trans
      (TwoHelperCatalogCarry.at_one (R:=Row314TwoFamilyIndependentFootprints.CheapSix)
        (A:=Row314LocalizedFootprints.LowDonors) (X:=Row314TwoFamilyIndependentFootprints.Donors)
        Row314OwnOneFullGradeTable.grade L _ d576 (shieldD u on))
  have we : Row314MiddleRaise.weight F L (E u) = 2^30*E u :=
    (Row314MiddleRaise.weight_eq (not_promoted e576) L).trans
      (TwoHelperCatalogCarry.at_one (R:=Row314TwoFamilyIndependentFootprints.CheapSix)
        (A:=Row314LocalizedFootprints.LowDonors) (X:=Row314TwoFamilyIndependentFootprints.Donors)
        Row314OwnOneFullGradeTable.grade L _ e576 (shieldE u on))
  have wb : 2^65*B u ≤ Row314MiddleRaise.weight F L (B u) :=
    (TwoHelperCatalogCarry.at_five_off_floor (R:=Row314TwoFamilyIndependentFootprints.CheapSix)
      (X:=Row314TwoFamilyIndependentFootprints.Donors) Row314OwnOneFullGradeTable.grade L _ five
      (ordinary u) off).trans (Row314MiddleRaise.weight_le _ L _)
  have fund : max (Row314MiddleRaise.weight F L (D u)) (Row314MiddleRaise.weight F L (E u)) <
      Row314MiddleRaise.weight F L (B u) := by
    rw [wd, we]
    refine lt_of_lt_of_le ?_ wb
    rcases le_total (D u) (E u) with h | h
    · rw [max_eq_right (Nat.mul_le_mul_left _ h)]
      calc 2^30*E u < 2^65*E u := (Nat.mul_lt_mul_right ep).2 (by norm_num)
        _ ≤ 2^65*B u := Nat.mul_le_mul_left _ el.le
    · rw [max_eq_left (Nat.mul_le_mul_left _ h)]
      calc 2^30*D u < 2^65*D u := (Nat.mul_lt_mul_right dp).2 (by norm_num)
        _ ≤ 2^65*B u := Nat.mul_le_mul_left _ dl.le
  exact TwoHelperPath.buy inv (path u) dp d9 ep e9 fund below

#print axioms align
#print axioms shields
#print axioms receipt29
#print axioms receipt65
#print axioms receipt112
#print axioms receipt1013
#print axioms buys
#print axioms buys_receipt
#print axioms buys_middle
end CollatzConjecture.Row314TwoHelperRow34
