import Collatz.Community.Ledger.PureSparseJointDonors
import Collatz.Community.Ledger.PureReadyQuarterLower

namespace CollatzConjecture.PurePreparedLowerAnyClock
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (M C)
open PureMersenneUpperDonor (adjacent even_fee even_shrink)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

abbrev W := EvenCoverActualParent.W

private theorem tower (e : ℕ) : shortcutStep^[e] (M e)=3^e-1 := by
  change shortcutStep^[e] (2^e-1)=3^e-1
  simpa only [Nat.mul_one] using run e 1 (by decide)

theorem lower_exit (t : ℕ) : shortcutStep^[a t] (B t)=3^(a t-4)-1 := by
  let g := a t-4
  have bp : shortcutStep^[5] (B t)=shortcutStep^[1] (M g) :=
    PureReadyMerger26.lower_prepared t
  calc
    _ = shortcutStep^[a t-5] (shortcutStep^[5] (B t)) := by
      rw [←iterate_add_apply,show a t-5+5=a t by unfold a;omega]
    _ = shortcutStep^[a t-5] (shortcutStep^[1] (M g)) :=
      congrArg (shortcutStep^[a t-5]) bp
    _ = shortcutStep^[g] (M g) := by
      rw [←iterate_add_apply,show a t-5+1=g by dsimp [g];unfold a;omega]
    _ = _ := tower g

/-- Short physical donor conversion for any actual prepared parent.
The common donor delay p_l is subtracted before the contact;
even h needs no extra adjacency ticks. -/
theorem any_clock_prepared (t X z h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (prepared : shortcutStep^[a t] X=z)
    (hit : shortcutStep^[H] z=shortcutStep^[J] (3^h-1)) :
    let e := h+h%2
    let δ := if h%2=0 then 0 else 2-J
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
      2^d*C e<B t ∧ cl+e+J+δ-pl≤a t+J+δ-4 ∧
      shortcutStep^[cl+e+J+δ-pl] (C e)=shortcutStep^[a t+H+δ] X := by
  let e := h+h%2
  let δ := if h%2=0 then 0 else 2-J
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  change 64≤e at he
  change e+18+d≤a t at room
  have even : e%2=0 := by dsimp [e];omega
  obtain ⟨pos,unit,fee⟩ := even_fee e he even
  have sh := even_shrink t e he even (by omega : e+18≤a t)
  have shrink : 2^d*C e<B t :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : d≤a t-e-18))).trans_lt sh
  have hpl : pl≤12 := by dsimp [pl];split_ifs <;> decide
  have overhead : cl≤pl+16 := by dsimp [cl,pl];split_ifs <;> decide
  have hit' : shortcutStep^[H+δ] z=shortcutStep^[J+δ] (3^h-1) := by
    rw [Nat.add_comm H δ,Nat.add_comm J δ]
    simp only [iterate_add_apply,hit]
  have prep : shortcutStep^[H+δ] z=shortcutStep^[J+δ] (3^e-1) := by
    by_cases eh : h%2=0
    · simpa only [e,eh,add_zero] using hit'
    · have oh : h%2=1 := by omega
      have ht : 2≤J+δ := by dsimp [δ];rw [if_neg eh];omega
      have es : e=h+1 := by dsimp [e];omega
      rw [es]
      exact hit'.trans (adjacent (J+δ) h ht oh)
  have bridge : shortcutStep^[e+J+δ] (M e)=shortcutStep^[a t+H+δ] X := by
    calc
      _ = shortcutStep^[J+δ] (shortcutStep^[e] (M e)) := by
        rw [←iterate_add_apply,show e+J+δ=J+δ+e by omega]
      _ = shortcutStep^[J+δ] (3^e-1) := congrArg (shortcutStep^[J+δ]) (tower e)
      _ = shortcutStep^[H+δ] z := prep.symm
      _ = shortcutStep^[H+δ] (shortcutStep^[a t] X) :=
        congrArg (shortcutStep^[H+δ]) prepared.symm
      _ = _ := by rw [←iterate_add_apply,show H+δ+a t=a t+H+δ by omega]
  have lc : shortcutStep^[cl] (C e)=shortcutStep^[pl] (M e) :=
    PreparedPureUpperDonor.even_clock e he even
  have contact : shortcutStep^[cl+e+J+δ-pl] (C e)=shortcutStep^[a t+H+δ] X := by
    calc
      _ = shortcutStep^[e+J+δ-pl] (shortcutStep^[cl] (C e)) := by
        rw [←iterate_add_apply,show cl+e+J+δ-pl=e+J+δ-pl+cl by omega]
      _ = shortcutStep^[e+J+δ-pl] (shortcutStep^[pl] (M e)) :=
        congrArg (shortcutStep^[e+J+δ-pl]) lc
      _ = shortcutStep^[e+J+δ] (M e) := by
        rw [←iterate_add_apply,show e+J+δ-pl+pl=e+J+δ by omega]
      _ = _ := bridge
  have clk : cl+e+J+δ-pl≤a t+J+δ-4 := by omega
  exact ⟨pos,unit,fee,shrink,clk,contact⟩

/-- An actual lower prepared merger at arbitrary independent clocks
buys a physical smaller exact-W1 donor. Odd target exponents are
rounded up using the two-tick adjacency; even targets need no extra
ticks at all. The donor preparation delay is subtracted, not added
to the parent's actual clock. -/
theorem any_clock_lower (t h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (hit : shortcutStep^[H] (3^(a t-4)-1)=shortcutStep^[J] (3^h-1)) :
    let e := h+h%2
    let δ := if h%2=0 then 0 else 2-J
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
      2^d*C e<B t ∧ cl+e+J+δ-pl≤a t+J+δ-4 ∧
      shortcutStep^[cl+e+J+δ-pl] (C e)=shortcutStep^[a t+H+δ] (B t) := 
  any_clock_prepared t (B t) (3^(a t-4)-1) h H J d hd he room (lower_exit t) hit

/-- Compared with the original prepared-upper construction, the actual
parent clock loses p_l redundant ticks and the donor loses p_l ticks.
When H=J≥2 this gives the parent clock exactly a+H. -/
theorem any_clock_upper_short (t h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (hit : shortcutStep^[H] (3^(PureUpperMersenneEntry.b t)-17)=shortcutStep^[J] (3^h-1)) :
    let e := h+h%2
    let δ := if h%2=0 then 0 else 2-J
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
      2^d*C e<B t ∧ cl+e+J+δ-pl≤a t+J+δ-4 ∧
      shortcutStep^[cl+e+J+δ-pl] (C e)=shortcutStep^[a t+H+δ] (9*B t-1) :=
  any_clock_prepared t (9*B t-1) (3^(PureUpperMersenneEntry.b t)-17)
    h H J d hd he room (PureUpperMersenneEntry.upper_exit t) hit

/-- Any physically converted donor supports the prepared parent label
under any strictly larger matching wallet. -/
theorem any_clock_prepared_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t U z h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (prepared : shortcutStep^[a t] U=z)
    (hit : shortcutStep^[H] z=shortcutStep^[J] (3^h-1))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X) (cash : W (C (h+h%2))<W X) :
    P U ↔ P 1 := by
  obtain ⟨_,_,_,_,_,contact⟩ := any_clock_prepared t U z h H J d hd he room prepared hit
  let e := h+h%2
  have even : e%2=0 := by dsimp [e];omega
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  have lc : shortcutStep^[cl] (C e)=shortcutStep^[pl] (M e) :=
    PreparedPureUpperDonor.even_clock e he even
  exact (invariantLabel_of_meet inv contact).symm.trans
    ((invariantLabel_of_meet inv lc).trans
      (UniversalIntegerRelay.tail inv below e (by dsimp [e];omega) (fun _ => cash)))

/-- This lower donor can be purchased under any matching wallet above
its own exact tariff, independently of the relation between H and J. -/
theorem any_clock_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (hit : shortcutStep^[H] (3^(a t-4)-1)=shortcutStep^[J] (3^h-1))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X) (cash : W (C (h+h%2))<W X) :
    P (B t) ↔ P 1 :=
  any_clock_prepared_label inv t (B t) (3^(a t-4)-1) h H J d hd he room
    (lower_exit t) hit below cash

open private donor_floor from Collatz.Community.Ledger.PureSparseJointDonors

/-- Arbitrary independent actual prepared mergers suffice for a nested
two-donor receipt when their rounded exponents have the indicated room.
This requires existence of the two contacts, not merely grade proximity. -/
theorem any_clock_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t hL hU HL JL HU JU : ℕ) (lowFloor : 64≤hL+hL%2) (upFloor : 64≤hU+hU%2)
    (gap : hU+hU%2+18≤hL+hL%2) (room : hL+hL%2+20≤a t)
    (lo : shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[JL] (3^hL-1))
    (hi : shortcutStep^[HU] (3^(PureUpperMersenneEntry.b t)-17)=shortcutStep^[JU] (3^hU-1))
    (below : TriplingAgreementBelowWith W P (B t)) :
    W (C (hU+hU%2))<W (C (hL+hL%2)) ∧ W (C (hL+hL%2))<W (B t) ∧
    (P (B t) ↔ P (9*B t-1)) := by
  let eL := hL+hL%2
  let eU := hU+hU%2
  let dU := a t-eL
  let l := C eL
  let u := C eU
  change 64≤eL at lowFloor
  change 64≤eU at upFloor
  change eU+18≤eL at gap
  change eL+20≤a t at room
  have hdu : 2≤dU := by dsimp [dU];omega
  have roomU : eU+18+dU≤a t := by dsimp [dU];omega
  obtain ⟨_,_,lf,ls,_,_⟩ := any_clock_lower t hL HL JL 2 (by decide) lowFloor (by omega) lo
  obtain ⟨_,_,uf,us,_,_⟩ := any_clock_upper_short t hU HU JU dU hdu upFloor roomU hi
  change W l=81000*l at lf
  change W u=81000*u at uf
  change 4*l<B t at ls
  change 2^dU*u<B t at us
  have ll : W l<W (B t) := by
    have feeB : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
    rw [lf,feeB]
    omega
  have floor : (2:ℕ)^eL≤l := donor_floor eL lowFloor
  have pw : (2:ℕ)^dU*2^eL=2^a t := by rw [←pow_add,show dU+eL=a t by dsimp [dU];omega]
  have big : (2:ℕ)^a t≤2^dU*l := by rw [←pw];exact Nat.mul_le_mul_left _ floor
  have bb : B t≤2^dU*l := by
    change 2^a t-12≤2^dU*l
    exact (Nat.sub_le _ _).trans big
  have less : 2^dU*u<2^dU*l := us.trans_le bb
  have ult : u<l := by
    by_contra! hbad
    exact (not_le_of_gt less) (Nat.mul_le_mul_left _ hbad)
  have ul : W u<W l := by rw [uf,lf];omega
  have ownL : TriplingAgreementBelowWith W P l := by
    intro x hx hu hw
    exact below x hx hu (hw.trans ll)
  have lowLabel := any_clock_label inv t hL HL JL 2 (by decide) lowFloor (by omega) lo below ll
  have upLabel := any_clock_prepared_label inv t (9*B t-1)
    (3^(PureUpperMersenneEntry.b t)-17) hU HU JU dU hdu upFloor roomU
    (PureUpperMersenneEntry.upper_exit t) hi ownL ul
  exact ⟨ul,ll,lowLabel.trans upLabel.symm⟩

open PureUpperMersenneEntry (b)
open PureReadyQuarterLower (helper helper_price LowerRoot lower_contact helper_ready)

/-- The tiny exact-W1 upper donor is already below the lower donor's
own wallet, independently of the two extra clocks. -/
theorem nested_cash (t h H J : ℕ)
    (he : 64≤h+h%2) (room : h+h%2+22≤a t)
    (hit : shortcutStep^[H] (3^(b t)-17)=shortcutStep^[J] (3^h-1)) :
    W (C (h+h%2))<W (helper t) ∧ W (helper t)<W (B t) := by
  obtain ⟨_,_,fee,shrink,_,_⟩ := any_clock_upper_short t h H J 4 (by decide) he (by omega) hit
  change W (C (h+h%2))=81000*C (h+h%2) at fee
  change 16*C (h+h%2)<B t at shrink
  obtain ⟨_,_,_,_,_,cap,lo⟩ := helper_price t
  have feeB : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
  change W (B t)<16*W (helper t) at lo
  rw [feeB] at lo
  constructor
  · rw [fee]
    omega
  · change 32*W (helper t)<3*W (B t) at cap
    omega

/-- The lower physical helper is a single top-level gate. Both upper
labels have already been paid at its strictly smaller own wallet. -/
theorem joint_nested {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t h H J : ℕ) (phase : LowerRoot t)
    (he : 64≤h+h%2) (room : h+h%2+22≤a t)
    (hit : shortcutStep^[H] (3^(b t)-17)=shortcutStep^[J] (3^h-1))
    (below : TriplingAgreementBelowWith W P (B t)) :
    P (B t) ↔ P (9*B t-1) := by
  obtain ⟨ucash,lcash⟩ := nested_cash t h H J he room hit
  obtain ⟨pos,unit,_,_,_,_,_⟩ := helper_price t
  have own : TriplingAgreementBelowWith W P (helper t) := by
    intro x hx hu hw
    exact below x hx hu (hw.trans lcash)
  have upperB := any_clock_prepared_label inv t (9*B t-1) (3^(b t)-17)
    h H J 4 (by decide) he (by omega) (PureUpperMersenneEntry.upper_exit t) hit own ucash
  have upperC := helper_ready inv t own
  exact (invariantLabel_of_meet inv (lower_contact t phase)).symm.trans
    ((below _ pos unit lcash).trans (upperC.trans upperB.symm))

#print axioms nested_cash
#print axioms joint_nested
#print axioms any_clock_prepared_label
#print axioms any_clock_joint
#print axioms any_clock_prepared
#print axioms any_clock_upper_short
#print axioms lower_exit
#print axioms any_clock_lower
#print axioms any_clock_label
end CollatzConjecture.PurePreparedLowerAnyClock
