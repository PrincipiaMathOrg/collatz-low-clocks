import Collatz.Community.Ledger.Row314Raw53Whole10277450Accounts
namespace CollatzConjecture.Row314Raw53Whole10277450
open Function
open Row314DirectAffineCoupons (Form val)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry source buyer)
open Row314SignedCarryBuyer (Sign Crest)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
open Row314Raw53NativePhases (raw)
open Row314RunOneSourceOriginalClient (Witness)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4500000

private theorem h24 (s : ℕ) :
    shortcutStep^[24] (val source s) = 107049617+387420489*s ∧
    shortcutStep^[24] (9*val source s-1) = 234117510857+847288609443*s := by
  constructor
  · exact Row314AffineWordReplay.sound 24 273737926450 990677827584 107049617 387420489 (by decide +kernel) s
  · have eq : 9*val source s-1=2463641338049+8916100448256*s := by dsimp [source,val]; omega
    rw [eq]
    exact Row314AffineWordReplay.sound 24 2463641338049 8916100448256 234117510857 847288609443 (by decide +kernel) s

private theorem odd_crest {x : ℕ} (h : (x+1)%4=3) : Crest x 3 :=
  ⟨0,x+1,by simp,by omega,by simpa using h⟩

/-- On an odd head an odd step preserves the full signed unit, even for unbounded valuations. -/
theorem either_upper {x y a : ℕ} (ha : 0<a) (hx : x+1=2*a) (hy : y+1=3*a) :
    Crest x 3 ∨ Crest y 1 := by
  obtain ⟨e,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  have o := Nat.odd_iff.mp odd
  have om : Odd (3^e*(3*m)) := (Odd.pow (by decide)).mul ((by decide : Odd 3).mul odd)
  have unit := Nat.odd_iff.mp om
  have same : 3^(e+1)*m=3^e*(3*m) := by rw [pow_succ]; ring
  by_cases pos : 3^e*(3*m)%4=3
  · left
    refine ⟨e+1,m,?_,o,by rw [same]; exact pos⟩
    rw [hx,fac,pow_succ]; ring
  · right
    refine ⟨e,3*m,?_,by omega,by omega⟩
    rw [hy,fac]; ring

private theorem early (k : ℕ)
    (crest : Crest (shortcutStep^[24] (9*val source (10277450+14348907*k)-1)) 3) :
    Witness (val source (10277450+14348907*k)) := by
  have addr : 10277450+14348907*k=2924+6561*(1566+2187*k) := by omega
  rw [addr] at crest ⊢
  exact Row314SignedFloorBuyer.witness 2924 6561 floorDonor 76 false .plus floor_wallet three_charts.1 _ crest

private theorem mod4_three (j : ℕ) : (4*j+3)%4=3 := by omega

private theorem odd_one (j : ℕ) : Witness (val source (10277450+14348907*(4*j+1))) := by
  have crest : Crest (shortcutStep^[24] (val source (10277450+14348907*(4*j+1)))) 3 := by
    rw [(h24 _).1]
    apply odd_crest
    rw [show 107049617+387420489*(10277450+14348907*(4*j+1))+1=4*(2385188844569547+5559060566555523*j)+3 by omega]
    exact mod4_three _
  exact Row314SignedCarryBuyer.witness leftPositive .plus .zero three_charts.2.1 (4*j+1) crest trivial

private theorem odd_three (j : ℕ) : Witness (val source (10277450+14348907*(4*j+3))) := by
  have crest : Crest (shortcutStep^[24] (9*val source (10277450+14348907*(4*j+3))-1)) 3 := by
    rw [(h24 _).2]
    apply odd_crest
    rw [show 234117510857+847288609443*(10277450+14348907*(4*j+3))+1=4*(11295240732602064402+12157665459056928801*j)+3 by omega]
    exact mod4_three _
  exact early (4*j+3) crest


private theorem clock25_even (t : ℕ) :
    shortcutStep^[25] (9*val source (2*t)-1)=351176266286+2541865828329*t := by
  have own : 9*val source (2*t)-1=2463641338049+17832200896512*t := by dsimp [val,source]; omega
  rw [own]
  exact Row314AffineWordReplay.sound 25 2463641338049 17832200896512 351176266286 2541865828329 (by decide +kernel) t

private theorem even_case (j : ℕ) : Witness (val source (10277450+28697814*j)) := by
  let t := 5138725+14348907*j
  let s := 10277450+28697814*j
  let a := 117058755429+847288609443*t
  have st : s=2*t := by dsimp [s,t]; omega
  have lo : shortcutStep^[24] (9*val source s-1)+1=2*a := by rw [(h24 s).2,st]; dsimp [a]; omega
  have hi : shortcutStep^[25] (9*val source s-1)+1=3*a := by rw [st,clock25_even]; dsimp [a]; omega
  rcases either_upper (by dsimp [a];omega) lo hi with paid | other
  · have eq : s=10277450+14348907*(2*j) := by dsimp [s]; omega
    change Witness (val source s)
    rw [eq] at paid ⊢
    exact early (2*j) paid
  · exact Row314Raw14TwoCrests.grant 25 evenNegative .zero .minus three_charts.2.2 j trivial other

private theorem at_index (k : ℕ) : Witness (val source (10277450+14348907*k)) := by
  obtain ⟨j,h|h|h|h⟩ : ∃ j, k=4*j ∨ k=4*j+1 ∨ k=4*j+2 ∨ k=4*j+3 := by
    exact ⟨k/4,by omega⟩
  · rw [h,show 10277450+14348907*(4*j)=10277450+28697814*(2*j) by omega]
    exact even_case (2*j)
  · rw [h]
    exact odd_one j
  · rw [h,show 10277450+14348907*(4*j+2)=10277450+28697814*(2*j+1) by omega]
    exact even_case (2*j+1)
  · rw [h]
    exact odd_three j

theorem whole_witness (s : ℕ) (trit : s%14348907=10277450) : Witness (val source s) := by
  have addr : s=10277450+14348907*(s/14348907) := by
    calc
      s=s%14348907+14348907*(s/14348907) := (Nat.mod_add_div s _).symm
      _=_ := by rw [trit]
  rw [addr]
  exact at_index _

theorem raw_original (s : ℕ) (trit : s%14348907=10277450)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) :
    ThreeLowPairRank.Q P (buyer s) := by
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*s) _ inv prior
  intro a t ha ht
  have eq : t=s := by omega
  subst t
  exact Row314RunOneSourceOriginalClient.funded_of_witness ha (Row314RunOneSourceOriginalClient.selected_stock _) (whole_witness s trit)

/-- Each of the 53 original guarded progressions, allowing every binary and ternary lift. -/
theorem original (g : Guard) (hg : g∈guards) (i : ℕ) (trit : raw g.nativeRow i%14348907=10277450)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ hg] at prior ⊢
  exact raw_original _ trit inv prior

#print axioms either_upper
#print axioms floor_wallet
#print axioms three_charts
#print axioms original
end CollatzConjecture.Row314Raw53Whole10277450
