import Collatz.Community.Ledger.Cell28FloorPaid
/-!
# Cell 28: the exchanged tower with clock 61 + 2j, for every j

The crossed (exchanged) cell-28 tower of @kelvinleung's finding n-558f11fe73, as requested in
@ryansandford's n-81649e50e6. For natural numbers j, t, m, w with

  x = 458780416876107908 + 3^40 t = 11 + 1024 * 4^j * m   and   27 * 3^j * m = 4065589829 + 2^31 w,

put B = TwoHelperCatalog.B 4 t = 19051242651603663922 + 2^45 3^15 t and H = 571723570 + 301989888 w.
Then T^(61+2j) B = 9H - 1 and T^(61+2j) (9B - 1) = H (`crossed`), proved here for every j:
T^45 B = 9x + 29 and T^45 (9B - 1) = x; T^10 (11 + 1024 q) = 1 + 81 q and
T^10 (128 + 9216 q) = 2 + 81 q; T^(2j) (a + 4^j c) = a + 3^j c for a = 1, 2 (`tower`);
and a fixed six-step exit.

H lies on the Interior gate b41472_37042[0], hence in LowDonors and on the Floor, so it is never
Promoted and costs 1; B is Called (Foot donor D 4 t, `Cell28InteriorPrice.reverse_edge`) and costs 1. Both
statements hold at `Row314MiddleRaise.weight U L` for EVERY U, hence at
`Row314MiddleFootprints.weight L` (and at `Row314BuyerFootprints.weight L`, which is
`Row314MiddleRaise.weight (Allowed L) L`, once that module is on the build runner). With H < B, one
below-comparison at H and the two exchanged contacts buy Q(B) (`pay`). No Paid or Checked
hypothesis is used.
-/
namespace CollatzConjecture.Row314Cell28CrossedTower
open Function
open ThreeLowPairRank (Q)
open Row314TariffBottom (parent Goal)
open Original54HeightOneBook (pair)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

private theorem lift' {i j b n bs ns : ℕ} (p : pair i j b n bs ns) (q : ℕ) :
    shortcutStep^[i] (b+bs*q)=shortcutStep^[j] (n+ns*q) := by
  obtain ⟨a,c,e,s⟩:=p
  have left : bs*q=2^i*((bs/2^i)*q) := by rw [←mul_assoc,a]
  have right : ns*q=2^j*((ns/2^j)*q) := by rw [←mul_assoc,c]
  rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow,e,←mul_assoc,←mul_assoc,s]

/-! ## The dynamics -/

theorem two_one (u : ℕ) : shortcutStep^[2] (1+4*u)=1+3*u := by
  have p : pair 2 0 1 1 4 3 := by decide +kernel
  exact lift' p u

theorem two_two (u : ℕ) : shortcutStep^[2] (2+4*u)=2+3*u := by
  have p : pair 2 0 2 2 4 3 := by decide +kernel
  exact lift' p u

/-- The input-dependent part of the clock: 2j steps turn 4^j into 3^j. -/
theorem tower (a : ℕ) (two : ∀ u, shortcutStep^[2] (a+4*u)=a+3*u) :
    ∀ j c, shortcutStep^[2*j] (a+4^j*c)=a+3^j*c := by
  intro j
  induction j with
  | zero => intro c; simp
  | succ j ih =>
    intro c
    rw [show 2*(j+1)=2*j+2 by ring, iterate_add_apply,
      show a+4^(j+1)*c=a+4*(4^j*c) by ring, two, show 3*(4^j*c)=4^j*(3*c) by ring, ih,
      show 3^(j+1)*c=3^j*(3*c) by ring]

def X (t : ℕ) := 458780416876107908+3^40*t
def H (w : ℕ) := 571723570+301989888*w

theorem head (t : ℕ) : shortcutStep^[45] (TwoHelperCatalog.B 4 t)=9*X t+29 ∧
    shortcutStep^[45] (9*TwoHelperCatalog.B 4 t-1)=X t := by
  have p : pair 45 0 19051242651603663922 4129023751884971201
      504857282956046106624 109418989131512359209 := by decide +kernel
  have q : pair 45 0 171461183864432975297 458780416876107908
      4543715546604414959616 12157665459056928801 := by decide +kernel
  have three : (3:ℕ)^40=12157665459056928801 := by norm_num
  constructor
  · change shortcutStep^[45] (19051242651603663922+504857282956046106624*t)=_
    rw [lift' p t, iterate_zero_apply]
    unfold X; rw [three]; ring
  · change shortcutStep^[45] (9*(19051242651603663922+504857282956046106624*t)-1)=_
    rw [show 9*(19051242651603663922+504857282956046106624*t)-1=
      171461183864432975297+4543715546604414959616*t by omega, lift' q t, iterate_zero_apply]
    unfold X; rw [three]

theorem ten_lower (q : ℕ) : shortcutStep^[10] (11+1024*q)=1+81*q := by
  have p : pair 10 0 11 1 1024 81 := by decide +kernel
  exact lift' p q

theorem ten_upper (q : ℕ) : shortcutStep^[10] (128+9216*q)=2+81*q := by
  have p : pair 10 0 128 2 9216 81 := by decide +kernel
  exact lift' p q

theorem six_lower (w : ℕ) : shortcutStep^[6] (12196769488+6442450944*w)=H w := by
  have p : pair 6 0 12196769488 571723570 6442450944 301989888 := by decide +kernel
  exact lift' p w

theorem six_upper (w : ℕ) : shortcutStep^[6] (12196769489+6442450944*w)=9*H w-1 := by
  have p : pair 6 0 12196769489 5145512129 6442450944 2717908992 := by decide +kernel
  rw [lift' p w, iterate_zero_apply]
  unfold H; omega

/-- The exchanged contacts, for every j: clock 61 + 2j on both arms. -/
theorem crossed {j t m w : ℕ} (hx : 458780416876107908+3^40*t=11+1024*4^j*m)
    (hw : 27*3^j*m=4065589829+2^31*w) :
    shortcutStep^[61+2*j] (TwoHelperCatalog.B 4 t)=9*H w-1 ∧
    shortcutStep^[61+2*j] (9*TwoHelperCatalog.B 4 t-1)=H w := by
  obtain ⟨hb,hu⟩ := head t
  have e : 61+2*j=6+(2*j+(10+45)) := by omega
  have x' : X t=11+1024*(4^j*m) := by unfold X; rw [hx, Nat.mul_assoc]
  have s : 3^j*(81*m)=3*(27*3^j*m) := by ring
  constructor
  · rw [e, iterate_add_apply shortcutStep 6, iterate_add_apply shortcutStep (2*j), iterate_add_apply shortcutStep 10, hb, x',
      show 9*(11+1024*(4^j*m))+29=128+9216*(4^j*m) by ring, ten_upper,
      show 2+81*(4^j*m)=2+4^j*(81*m) by ring, tower 2 two_two j, s, hw,
      show 2+3*(4065589829+2^31*w)=12196769489+6442450944*w by ring]
    exact six_upper w
  · rw [e, iterate_add_apply shortcutStep 6, iterate_add_apply shortcutStep (2*j), iterate_add_apply shortcutStep 10, hu, x', ten_lower,
      show 1+81*(4^j*m)=1+4^j*(81*m) by ring, tower 1 two_one j, s, hw,
      show 1+3*(4065589829+2^31*w)=12196769488+6442450944*w by ring]
    exact six_lower w

/-- The helper is physically below the caller (in fact far below). -/
theorem smaller {j t m w : ℕ} (hx : 458780416876107908+3^40*t=11+1024*4^j*m)
    (hw : 27*3^j*m=4065589829+2^31*w) : H w<TwoHelperCatalog.B 4 t := by
  have le : 3^j*m≤4^j*m := Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by norm_num) j)
  have three : (3:ℕ)^40=12157665459056928801 := by norm_num
  have two : (2:ℕ)^31=2147483648 := by norm_num
  have hx' : 458780416876107908+12157665459056928801*t=11+1024*(4^j*m) := by
    rw [show 1024*(4^j*m)=1024*4^j*m by ring, ←hx, three]
  have hw' : 27*(3^j*m)=4065589829+2147483648*w := by
    rw [←Nat.mul_assoc, hw, two]
  change 571723570+301989888*w<19051242651603663922+504857282956046106624*t
  generalize 3^j*m=N at le hw'
  generalize 4^j*m=M at le hx'
  omega

/-! ## Prices at every `Row314MiddleRaise.weight U L` -/

theorem interior (w : ℕ) : Row314JointInterior.Donors (H w) := by
  obtain ⟨rs,pd,k,hk,sl,cs⟩ := Cell28FloorPaid.ticket 1
  refine ⟨rs,pd,rs[k],List.getElem_mem hk,?_⟩
  have st : (Cell28FloorTable.row 1).stride=301989888 := by decide +kernel
  have gt : (Cell28FloorTable.row 1).gate=571723570 := by decide +kernel
  rw [sl,cs,st,gt]
  unfold H; omega

theorem helper_unit (U : ℕ → Prop) (L w : ℕ) : Row314MiddleRaise.weight U L (H w)=H w := by
  have five : H w%2304=2098 := by unfold H; omega
  have special : H w%9437184≠6010930 := by unfold H; omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (H w) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  exact (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inr (Or.inl (interior w))))) L).trans
    (Cell28InteriorPrice.unit_price _ _ _ L _ five ordinary (Or.inr (Or.inl (interior w))))

theorem caller_unit (U : ℕ → Prop) (L t : ℕ) :
    Row314MiddleRaise.weight U L (TwoHelperCatalog.B 4 t)=TwoHelperCatalog.B 4 t := by
  have called := Cell28InteriorPrice.to_called (Cell28InteriorPrice.reverse_edge t)
  have ⟨five,ordinary⟩ := Cell28FloorPaid.five_of t
  exact (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inl called))) L).trans
    (Cell28InteriorPrice.unit_price _ _ _ L _ five ordinary (Or.inl called))

theorem cheaper (U : ℕ → Prop) (L : ℕ) {j t m w : ℕ} (hx : 458780416876107908+3^40*t=11+1024*4^j*m)
    (hw : 27*3^j*m=4065589829+2^31*w) :
    Row314MiddleRaise.weight U L (H w)<Row314MiddleRaise.weight U L (TwoHelperCatalog.B 4 t) := by
  rw [helper_unit, caller_unit]
  exact smaller hx hw

/-! ## The purchase -/

/-- For every j and every member of the exchanged tower: one below-comparison at H buys Q(B),
at every `Row314MiddleRaise.weight U L`. -/
theorem pay {U P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L j t m w : ℕ}
    (hx : 458780416876107908+3^40*t=11+1024*4^j*m) (hw : 27*3^j*m=4065589829+2^31*w)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight U L) P (TwoHelperCatalog.B 4 t)) :
    Q P (TwoHelperCatalog.B 4 t) := by
  have bought : P (H w) ↔ P (9*H w-1) :=
    below _ (by unfold H; omega) (by unfold H; omega) (cheaper U L hx hw)
  obtain ⟨x,y⟩ := crossed hx hw
  have left := OriginalGate54Contacts.labels inv (61+2*j) (TwoHelperCatalog.B 4 t)
  have right := OriginalGate54Contacts.labels inv (61+2*j) (9*TwoHelperCatalog.B 4 t-1)
  rw [x] at left
  rw [y] at right
  exact left.trans (bought.symm.trans right.symm)

/-- The same purchase at the current MiddleFootprints rank. -/
theorem middle {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L j t m w : ℕ}
    (hx : 458780416876107908+3^40*t=11+1024*4^j*m) (hw : 27*3^j*m=4065589829+2^31*w)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (TwoHelperCatalog.B 4 t)) :
    Q P (TwoHelperCatalog.B 4 t) := pay inv hx hw below

/-! ## The callers removed -/

/-- The row-314 index of the cell-28 caller B 4 t (the fourth two-helper catalog row). -/
def index (t : ℕ) := 66150148095846055+1752976676930715648*t

theorem parent_index (t : ℕ) : parent (index t)=TwoHelperCatalog.B 4 t := by
  change 82+288*(66150148095846055+1752976676930715648*t) =
    19051242651603663922+504857282956046106624*t
  omega

/-- Row-314 indices h (parent h = 82 + 288 h) of the exchanged tower, all j. -/
def Cut (h : ℕ) : Prop := ∃ j t m w, 458780416876107908+3^40*t=11+1024*4^j*m ∧
    27*3^j*m=4065589829+2^31*w ∧ h=index t

theorem cut_pay {U P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (hit : Cut h) : Goal (Row314MiddleRaise.weight U L) P h := by
  obtain ⟨j,t,m,w,hx,hw,rfl⟩ := hit
  intro below
  rw [parent_index] at below ⊢
  exact pay inv hx hw below

/-! ## The tower lies on the explicit companion-five frontier -/

theorem caller_floor (t : ℕ) : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (TwoHelperCatalog.B 4 t) :=
  Or.inl (Or.inl (Cell28InteriorPrice.to_called (Cell28InteriorPrice.reverse_edge t)))

theorem kept (t : ℕ) : Row314MiddleFootprints.Kept (TwoHelperCatalog.B 4 t) :=
  ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl (caller_floor t)),
    fun raised => raised.2.2.2.1 (caller_floor t)⟩

theorem unchecked (t : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Checked (index t) := by
  have odd : index t%2=1 := by unfold index; omega
  rintro (cheap|splice|inside|⟨v,eq,direct|virt⟩)
  · have := cheap_even cheap; omega
  · have := splice_even splice; omega
  · have := interior_even inside; omega
  · unfold index at eq
    rcases direct with first|second
    · cases first <;> omega
    · cases second <;> omega
  · unfold index at eq
    cases virt <;> omega

/-- Every cell-28 caller (in particular every tower member) satisfies the explicit
companion-five guards of `Row314MiddleFootprints.Explicit`: the tower is removed by none of the
filters of `open_steps_iff_remaining` other than (possibly) Paid. -/
theorem explicit (t : ℕ) : Row314MiddleFootprints.Explicit (index t) := by
  refine ⟨Or.inr ⟨by unfold index; omega,(parent_index t) ▸ kept t⟩,?_,?_,unchecked t⟩
  · unfold index; omega
  · rintro ⟨u,e⟩
    unfold index at e
    rcases e with e|e|e|e|e|e <;> omega

theorem cut_explicit {h : ℕ} (hit : Cut h) : h%8=7 ∧ Row314MiddleFootprints.Explicit h := by
  obtain ⟨j,t,m,w,_,_,rfl⟩ := hit
  exact ⟨by unfold index; omega, explicit t⟩

/-- Nonempty at the first depths (explicit members for j = 0, 1, 2, 3). -/
theorem members : Cut (index 1852639213223) ∧
    Cut (index 2798171409063) ∧
    Cut (index 33379191077543) ∧
    Cut (index 27241387850407) := by
  refine ⟨⟨0,_,21995866963570439915886957855,276550840594061593397,by norm_num,by norm_num,rfl⟩,
    ⟨1,_,8305476535274987787754959285,313270650504750204647,by norm_num,by norm_num,rfl⟩,
    ⟨2,_,24768862207928846300906268135,2802737763396794745287,by norm_num,by norm_num,rfl⟩,
    ⟨3,_,5053583986292521992799827789,1715525391514994452124,by norm_num,by norm_num,rfl⟩⟩

/-! ## The current MiddleFootprints callback with the tower removed -/

def MiddleRemaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield Row314MiddleFootprints.Kept h →
    h%32768≠20871 → ¬Row314CompSixCuts.Six h →
    ¬Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h →
    ¬Row314TwoFamilyIndependentFootprints.Checked h → ¬Cut h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem middle_open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ MiddleRemaining L ReachesOne := by
  rw [Row314MiddleFootprints.open_steps_iff_remaining big]
  constructor
  · intro old h a b c d e _
    exact old h a b c d e
  intro next h a b c d e
  by_cases hit : Cut h
  · exact cut_pay invariant hit
  exact next h a b c d e hit

#print axioms crossed
#print axioms pay
#print axioms cut_pay
#print axioms cut_explicit
#print axioms members
#print axioms middle_open_steps_iff_remaining
#print axioms explicit
end CollatzConjecture.Row314Cell28CrossedTower
